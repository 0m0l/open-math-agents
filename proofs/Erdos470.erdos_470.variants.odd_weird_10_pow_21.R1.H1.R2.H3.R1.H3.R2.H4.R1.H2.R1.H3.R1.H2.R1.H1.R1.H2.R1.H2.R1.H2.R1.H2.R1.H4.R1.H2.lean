import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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


def small : List ℕ := [1, 3, 7, 9, 19, 21]
def middle : List ℕ := [23, 27, 29, 49, 57, 63, 69, 81, 87, 133, 147, 161, 171, 189, 203, 207, 261, 399, 437, 441, 483, 513, 551, 567, 609, 621, 667, 783, 931, 1127, 1197, 1311, 1323, 1421, 1449, 1539, 1653, 1827, 1863, 2001, 2349, 2793, 3059, 3381, 3591, 3857, 3933, 3969, 4263, 4347, 4669, 4959, 5481, 6003, 8379, 9177, 10143, 10773, 11571, 11799, 12673, 12789, 13041, 14007, 14877, 16443, 18009, 21413, 25137, 26999, 27531, 30429, 32683, 34713, 35397, 38019, 38367, 42021, 44631, 54027, 64239, 75411, 80997, 82593, 88711, 91287, 98049, 104139, 114057, 115101, 126063, 192717, 242991, 247779, 266133, 294147, 312417, 342171, 378189, 578151, 620977, 728973, 798399, 882441, 1026513, 1734453, 1862931, 2186919, 2395197, 2647323, 5588793, 7185591, 16766379]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 50299137 :=
  checked small middle 19 (50299137/2) 23 50299137 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 50299137 3 8 :=
  rep_checked 50299137 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res7 : Rep 50299137 7 13 :=
  rep_checked 50299137 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 50299137 19 37 :=
  rep_checked 50299137 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 50299137 23 41 :=
  rep_checked 50299137 23 41 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 50299137 29 47 :=
  rep_checked 50299137 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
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
def tile_row6 : Tile (screen (nextPrime 19 0 50299137 99316800) 83 66 = true) := ⟨by decide +kernel⟩
lemma row6 : screen (nextPrime 19 0 50299137 99316800) 83 66 = true := tile_row6.h

set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 50299137 99316800) 149 87 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 50299137 99316800) 149 87 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 83 1 [] 50299137 99316800 = true := by
  rw [slots]
  exact many_cert (L:=235) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=66) (n:=87) row6 row7)

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (nextPrime 19 0 1458674973 2883497760) 83 68 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (nextPrime 19 0 1458674973 2883497760) 83 68 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (screen (nextPrime 19 0 1458674973 2883497760) 151 108 = true) := ⟨by decide +kernel⟩
lemma row10 : screen (nextPrime 19 0 1458674973 2883497760) 151 108 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 83 1 [] 1458674973 2883497760 = true := by
  rw [slots]
  exact many_cert (L:=258) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=68) (n:=108) row9 row10)

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 83 1 [] 42301574217 83624745600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 83 1 [] 1226745652293 2425120932960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 83 1 [] 35575623916497 70328510366400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 83 1 [] 1031693093578413 2039526803936160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 83 1 [(29,1,false)] 1734453 3310560 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block8 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 19 0 1156880151 2288424600) 83 74 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 19 0 1156880151 2288424600) 83 74 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 19 0 1156880151 2288424600) 157 117 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 19 0 1156880151 2288424600) 157 117 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 83 1 [] 1156880151 2288424600 = true := by
  rw [slots]
  exact many_cert (L:=273) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=74) (n:=117) row17 row18)

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (screen (nextPrime 19 0 33549524379 66440594220) 83 26 = true) := ⟨by decide +kernel⟩
lemma row20 : screen (nextPrime 19 0 33549524379 66440594220) 83 26 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
def tile_row21 : Tile (screen (nextPrime 19 0 33549524379 66440594220) 109 197 = true) := ⟨by decide +kernel⟩
lemma row21 : screen (nextPrime 19 0 33549524379 66440594220) 109 197 = true := tile_row21.h

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 83 1 [] 33549524379 66440594220 = true := by
  rw [slots]
  exact many_cert (L:=305) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=26) (n:=197) row20 row21)

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 83 1 [] 972936206991 1926853513200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 83 1 [] 28215150002739 55878828163620 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 83 1 [] 818239350079431 1620486093025800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 83 1 [(29,1,false)] 39892419 76280820 = true := by
  rw [slots]
  refine next_exp block16 ?_
  refine next_exp block19 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 83 1 [] 26608243473 52637904000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 83 1 [] 771639060717 1528253812800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 83 1 [] 22377532760793 44321115168000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 83 1 [] 648948450062997 1285314094468800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 83 1 [(29,1,false)] 917525637 1754596800 = true := by
  rw [slots]
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 83 1 [(29,1,false)] 21103089651 40355864340 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 83 1 [(29,1,false)] 485371061973 928185017760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 83 1 [(29,1,false)] 11163534425379 21348255546420 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 83 1 [(29,1,false)] 256761291783717 491009877705600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 83 1 [(23,1,false),(29,1,false)] 75411 137940 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block15 ?_
  refine next_exp block25 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row37 : Tile (screen (nextPrime 19 0 955683603 1891985040) 83 26 = true) := ⟨by decide +kernel⟩
lemma row37 : screen (nextPrime 19 0 955683603 1891985040) 83 26 = true := tile_row37.h

set_option maxHeartbeats 6400000 in
def tile_row38 : Tile (screen (nextPrime 19 0 955683603 1891985040) 109 172 = true) := ⟨by decide +kernel⟩
lemma row38 : screen (nextPrime 19 0 955683603 1891985040) 109 172 = true := tile_row38.h

set_option maxHeartbeats 6400000 in
def tile_row39 : Tile (screen (nextPrime 19 0 955683603 1891985040) 281 15 = true) := ⟨by decide +kernel⟩
lemma row39 : screen (nextPrime 19 0 955683603 1891985040) 281 15 = true := tile_row39.h

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 83 1 [] 955683603 1891985040 = true := by
  rw [slots]
  exact many_cert (L:=295) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=26) (n:=187) row37 (window_cat (m:=172) (n:=15) row38 row39))

set_option maxHeartbeats 6400000 in
def tile_row41 : Tile (screen (nextPrime 19 0 27714824487 54930632328) 83 150 = true) := ⟨by decide +kernel⟩
lemma row41 : screen (nextPrime 19 0 27714824487 54930632328) 83 150 = true := tile_row41.h

set_option maxHeartbeats 6400000 in
def tile_row42 : Tile (screen (nextPrime 19 0 27714824487 54930632328) 233 101 = true) := ⟨by decide +kernel⟩
lemma row42 : screen (nextPrime 19 0 27714824487 54930632328) 233 101 = true := tile_row42.h

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 83 1 [] 27714824487 54930632328 = true := by
  rw [slots]
  exact many_cert (L:=333) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=150) (n:=101) row41 row42)

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 83 1 [] 803729910123 1593051403680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 83 1 [] 23308167393567 46198553772888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 83 1 [] 675936854413443 1339758122479920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 83 1 [(29,1,false)] 32954607 63066168 = true := by
  rw [slots]
  refine next_exp block36 ?_
  refine next_exp block40 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row48 : Tile (screen (nextPrime 19 0 21980722869 43594488630) 83 146 = true) := ⟨by decide +kernel⟩
lemma row48 : screen (nextPrime 19 0 21980722869 43594488630) 83 146 = true := tile_row48.h

set_option maxHeartbeats 6400000 in
def tile_row49 : Tile (screen (nextPrime 19 0 21980722869 43594488630) 229 131 = true) := ⟨by decide +kernel⟩
lemma row49 : screen (nextPrime 19 0 21980722869 43594488630) 229 131 = true := tile_row49.h

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 83 1 [] 21980722869 43594488630 = true := by
  rw [slots]
  exact many_cert (L:=359) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=146) (n:=131) row48 row49)

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 83 1 [] 637440963201 1265693319891 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 83 1 [] 18485787932829 36706559426460 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 83 1 [] 536087850052041 1064491676516961 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 83 1 [(29,1,false)] 757955961 1453149621 = true := by
  rw [slots]
  refine next_exp block47 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 83 1 [(29,1,false)] 17432987103 33425069040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 83 1 [(29,1,false)] 400958703369 768779215677 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 83 1 [(29,1,false)] 9222050177487 17681924588328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 83 1 [(29,1,false)] 212107154082201 406684268159301 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 83 1 [(23,1,false),(29,1,false)] 1432809 2627757 = true := by
  rw [slots]
  refine next_exp block35 ?_
  refine next_exp block46 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row60 : Tile (screen (nextPrime 19 0 18157988457 35952681600) 83 54 = true) := ⟨by decide +kernel⟩
lemma row60 : screen (nextPrime 19 0 18157988457 35952681600) 83 54 = true := tile_row60.h

set_option maxHeartbeats 6400000 in
def tile_row61 : Tile (screen (nextPrime 19 0 18157988457 35952681600) 137 163 = true) := ⟨by decide +kernel⟩
lemma row61 : screen (nextPrime 19 0 18157988457 35952681600) 137 163 = true := tile_row61.h

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 83 1 [] 18157988457 35952681600 = true := by
  rw [slots]
  exact many_cert (L:=299) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=54) (n:=163) row60 row61)

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 83 1 [] 526581665253 1043826189120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 83 1 [] 15270868292337 30272157907200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 83 1 [] 442855180477773 877893777731520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 83 1 [(29,1,false)] 626137533 1198422720 = true := by
  rw [slots]
  refine next_exp block59 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 83 1 [] 417633734511 828409705200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 83 1 [] 12111378300819 24051495107640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 83 1 [] 351229970723751 697520971778400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 83 1 [(29,1,false)] 14401163259 27613656840 = true := by
  rw [slots]
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 83 1 [(29,1,false)] 331226754957 635164041600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 83 1 [(29,1,false)] 7618215364011 14608822891080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 83 1 [(29,1,false)] 175218953372253 336002976429120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 83 1 [(23,1,false),(29,1,false)] 27223371 49934280 = true := by
  rw [slots]
  refine next_exp block58 ?_
  refine next_exp block65 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 83 1 [] 345001780683 683105916240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 83 1 [] 10005051639807 19832841768168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 83 1 [] 290146497554403 575175181474080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 83 1 [(29,1,false)] 11896613127 22770197208 = true := by
  rw [slots]
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 83 1 [(29,1,false)] 273622101921 524663294001 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 83 1 [(29,1,false)] 6293308344183 12068204520240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 83 1 [(29,1,false)] 144746091916209 277569652723737 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 83 1 [(23,1,false),(29,1,false)] 517244049 948758217 = true := by
  rw [slots]
  refine next_exp block73 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 83 1 [(23,1,false),(29,1,false)] 9827636931 18026413020 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 83 1 [(23,1,false),(29,1,false)] 186725101689 342501854277 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 83 1 [(23,1,false),(29,1,false)] 3547776932091 6507535238160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 83 1 [(23,1,false),(29,1,false)] 67407761709729 123643169531937 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 83 1 [(23,1,false),(29,1,false)] 1280747472484851 2349220221113700 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block34 ?_
  refine next_exp block57 ?_
  refine next_exp block72 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row89 : Tile (screen (nextPrime 19 0 352093959 696960000) 83 18 = true) := ⟨by decide +kernel⟩
lemma row89 : screen (nextPrime 19 0 352093959 696960000) 83 18 = true := tile_row89.h

set_option maxHeartbeats 6400000 in
def tile_row90 : Tile (screen (nextPrime 19 0 352093959 696960000) 101 12 = true) := ⟨by decide +kernel⟩
lemma row90 : screen (nextPrime 19 0 352093959 696960000) 101 12 = true := tile_row90.h

set_option maxHeartbeats 6400000 in
def tile_row91 : Tile (screen (nextPrime 19 0 352093959 696960000) 113 180 = true) := ⟨by decide +kernel⟩
lemma row91 : screen (nextPrime 19 0 352093959 696960000) 113 180 = true := tile_row91.h

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 83 1 [] 352093959 696960000 = true := by
  rw [slots]
  exact many_cert (L:=292) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=192) row89 (window_cat (m:=12) (n:=180) row90 row91))

set_option maxHeartbeats 6400000 in
def tile_row93 : Tile (screen (nextPrime 19 0 10210724811 20235072000) 83 30 = true) := ⟨by decide +kernel⟩
lemma row93 : screen (nextPrime 19 0 10210724811 20235072000) 83 30 = true := tile_row93.h

set_option maxHeartbeats 6400000 in
def tile_row94 : Tile (screen (nextPrime 19 0 10210724811 20235072000) 113 144 = true) := ⟨by decide +kernel⟩
lemma row94 : screen (nextPrime 19 0 10210724811 20235072000) 113 144 = true := tile_row94.h

set_option maxHeartbeats 6400000 in
def tile_row95 : Tile (screen (nextPrime 19 0 10210724811 20235072000) 257 72 = true) := ⟨by decide +kernel⟩
lemma row95 : screen (nextPrime 19 0 10210724811 20235072000) 257 72 = true := tile_row95.h

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 83 1 [] 10210724811 20235072000 = true := by
  rw [slots]
  exact many_cert (L:=328) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30) (n:=216) row93 (window_cat (m:=144) (n:=72) row94 row95))

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 83 1 [] 296111019519 586840320000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 83 1 [] 8587219566051 17018392512000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 83 1 [] 249029367415479 493533406080000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 83 1 [(29,1,false)] 12141171 23232000 = true := by
  rw [slots]
  refine next_exp block88 ?_
  refine next_exp block92 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row101 : Tile (screen (nextPrime 19 0 8098161057 16059120000) 83 140 = true) := ⟨by decide +kernel⟩
lemma row101 : screen (nextPrime 19 0 8098161057 16059120000) 83 140 = true := tile_row101.h

set_option maxHeartbeats 6400000 in
def tile_row102 : Tile (screen (nextPrime 19 0 8098161057 16059120000) 223 132 = true) := ⟨by decide +kernel⟩
lemma row102 : screen (nextPrime 19 0 8098161057 16059120000) 223 132 = true := tile_row102.h

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 83 1 [] 8098161057 16059120000 = true := by
  rw [slots]
  exact many_cert (L:=354) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=140) (n:=132) row101 row102)

set_option maxHeartbeats 6400000 in
def tile_row104 : Tile (screen (nextPrime 19 0 234846670653 466249784000) 83 234 = true) := ⟨by decide +kernel⟩
lemma row104 : screen (nextPrime 19 0 234846670653 466249784000) 83 234 = true := tile_row104.h

set_option maxHeartbeats 6400000 in
def tile_row105 : Tile (screen (nextPrime 19 0 234846670653 466249784000) 317 93 = true) := ⟨by decide +kernel⟩
lemma row105 : screen (nextPrime 19 0 234846670653 466249784000) 317 93 = true := tile_row105.h

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 83 1 [] 234846670653 466249784000 = true := by
  rw [slots]
  exact many_cert (L:=409) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=234) (n:=93) row104 row105)

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 83 1 [] 6810553448937 13521779040000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 83 1 [] 197506050019173 392132127464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 83 1 [(29,1,false)] 279246933 535304000 = true := by
  rw [slots]
  refine next_exp block100 ?_
  refine next_exp block103 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 83 1 [] 186257704311 369388800000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 83 1 [] 5401473425019 10724588160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 83 1 [] 156642729325551 311025369600000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 83 1 [(29,1,false)] 6422679459 12312960000 = true := by
  rw [slots]
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 83 1 [(29,1,false)] 147721627557 283199048000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 83 1 [(29,1,false)] 3397597433811 6513579072000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 83 1 [(29,1,false)] 78144740977653 149812319624000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 83 1 [(23,1,false),(29,1,false)] 527877 968000 = true := by
  rw [slots]
  refine next_exp block87 ?_
  refine next_exp block99 ?_
  refine next_exp block108 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row118 : Tile (screen (nextPrime 19 0 6689785221 13277088000) 83 56 = true) := ⟨by decide +kernel⟩
lemma row118 : screen (nextPrime 19 0 6689785221 13277088000) 83 56 = true := tile_row118.h

set_option maxHeartbeats 6400000 in
def tile_row119 : Tile (screen (nextPrime 19 0 6689785221 13277088000) 139 84 = true) := ⟨by decide +kernel⟩
lemma row119 : screen (nextPrime 19 0 6689785221 13277088000) 139 84 = true := tile_row119.h

set_option maxHeartbeats 6400000 in
def tile_row120 : Tile (screen (nextPrime 19 0 6689785221 13277088000) 223 169 = true) := ⟨by decide +kernel⟩
lemma row120 : screen (nextPrime 19 0 6689785221 13277088000) 223 169 = true := tile_row120.h

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 83 1 [] 6689785221 13277088000 = true := by
  rw [slots]
  exact many_cert (L:=391) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=56) (n:=253) row118 (window_cat (m:=84) (n:=169) row119 row120))

set_option maxHeartbeats 6400000 in
def tile_row122 : Tile (screen (nextPrime 19 0 194003771409 385478121600) 83 228 = true) := ⟨by decide +kernel⟩
lemma row122 : screen (nextPrime 19 0 194003771409 385478121600) 83 228 = true := tile_row122.h

set_option maxHeartbeats 6400000 in
def tile_row123 : Tile (screen (nextPrime 19 0 194003771409 385478121600) 311 150 = true) := ⟨by decide +kernel⟩
lemma row123 : screen (nextPrime 19 0 194003771409 385478121600) 311 150 = true := tile_row123.h

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 83 1 [] 194003771409 385478121600 = true := by
  rw [slots]
  exact many_cert (L:=460) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=228) (n:=150) row122 row123)

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 83 1 [] 5626109370861 11179308096000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 83 1 [] 163157171754969 324200377353600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 83 1 [(29,1,false)] 230682249 442569600 = true := by
  rw [slots]
  refine next_exp block117 ?_
  refine next_exp block121 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row128 : Tile (screen (nextPrime 19 0 153865060083 305926236000) 83 168 = true) := ⟨by decide +kernel⟩
lemma row128 : screen (nextPrime 19 0 153865060083 305926236000) 83 168 = true := tile_row128.h

set_option maxHeartbeats 6400000 in
def tile_row129 : Tile (screen (nextPrime 19 0 153865060083 305926236000) 251 261 = true) := ⟨by decide +kernel⟩
lemma row129 : screen (nextPrime 19 0 153865060083 305926236000) 251 261 = true := tile_row129.h

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 83 1 [] 153865060083 305926236000 = true := by
  rw [slots]
  exact many_cert (L:=511) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=168) (n:=261) row128 row129)

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 83 1 [] 4462086742407 8882058385200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 19 83 1 [] 129400515529803 257589890712000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 83 1 [(29,1,false)] 5305691727 10197541200 = true := by
  rw [slots]
  refine next_exp block127 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block132 : slots 19 83 1 [(29,1,false)] 122030909721 234561888000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block133 : slots 19 83 1 [(29,1,false)] 2806710923583 5394941864400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 83 1 [(29,1,false)] 64554351242409 124083681321600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 83 1 [(29,1,false)] 1484750078575407 2853924688837200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 83 1 [(23,1,false),(29,1,false)] 10029663 18440400 = true := by
  rw [slots]
  refine next_exp block116 ?_
  refine next_exp block126 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  refine next_exp block135 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row139 : Tile (screen (nextPrime 19 0 127105919199 252299520000) 83 186 = true) := ⟨by decide +kernel⟩
lemma row139 : screen (nextPrime 19 0 127105919199 252299520000) 83 186 = true := tile_row139.h

set_option maxHeartbeats 6400000 in
def tile_row140 : Tile (screen (nextPrime 19 0 127105919199 252299520000) 269 130 = true) := ⟨by decide +kernel⟩
lemma row140 : screen (nextPrime 19 0 127105919199 252299520000) 269 130 = true := tile_row140.h

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 83 1 [] 127105919199 252299520000 = true := by
  rw [slots]
  exact many_cert (L:=398) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=186) (n:=130) row139 row140)

set_option maxHeartbeats 6400000 in
lemma block141 : slots 19 83 1 [] 3686071656771 7325096064000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block142 : slots 19 83 1 [] 106896078046359 212436195840000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 83 1 [(29,1,false)] 4382962731 8409984000 = true := by
  rw [slots]
  refine next_exp block138 ?_
  refine next_exp block141 ?_
  refine next_exp block142 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block143 : slots 19 83 1 [(29,1,false)] 100808142813 193780048000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block144 : slots 19 83 1 [(29,1,false)] 2318587284699 4457291520000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 19 83 1 [(29,1,false)] 53327507548077 102518055376000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block146 : slots 19 83 1 [(29,1,false)] 1226532673605771 2357915624064000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 83 1 [(23,1,false),(29,1,false)] 190563597 350416000 = true := by
  rw [slots]
  refine next_exp block137 ?_
  refine next_exp block143 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block147 : slots 19 83 1 [(23,1,false),(29,1,false)] 3620708343 6657952400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block148 : slots 19 83 1 [(23,1,false),(29,1,false)] 68793458517 126501144000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block149 : slots 19 83 1 [(23,1,false),(29,1,false)] 1307075711823 2403521784400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block150 : slots 19 83 1 [(23,1,false),(29,1,false)] 24834438524637 45666913952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block151 : slots 19 83 1 [(23,1,false),(29,1,false)] 471854331968103 867671365136400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block86 ?_
  refine next_exp block115 ?_
  refine next_exp block136 ?_
  refine next_exp block147 ?_
  refine next_exp block148 ?_
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  refine next_exp block151 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row156 : Tile (screen (nextPrime 19 0 2464657713 4880462400) 83 20 = true) := ⟨by decide +kernel⟩
lemma row156 : screen (nextPrime 19 0 2464657713 4880462400) 83 20 = true := tile_row156.h

set_option maxHeartbeats 6400000 in
def tile_row157 : Tile (screen (nextPrime 19 0 2464657713 4880462400) 103 34 = true) := ⟨by decide +kernel⟩
lemma row157 : screen (nextPrime 19 0 2464657713 4880462400) 103 34 = true := tile_row157.h

set_option maxHeartbeats 6400000 in
def tile_row158 : Tile (screen (nextPrime 19 0 2464657713 4880462400) 137 166 = true) := ⟨by decide +kernel⟩
lemma row158 : screen (nextPrime 19 0 2464657713 4880462400) 137 166 = true := tile_row158.h

set_option maxHeartbeats 6400000 in
lemma block155 : slots 19 83 1 [] 2464657713 4880462400 = true := by
  rw [slots]
  exact many_cert (L:=302) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=20) (n:=200) row156 (window_cat (m:=34) (n:=166) row157 row158))

set_option maxHeartbeats 6400000 in
def tile_row160 : Tile (screen (nextPrime 19 0 71475073677 141696091680) 83 156 = true) := ⟨by decide +kernel⟩
lemma row160 : screen (nextPrime 19 0 71475073677 141696091680) 83 156 = true := tile_row160.h

set_option maxHeartbeats 6400000 in
def tile_row161 : Tile (screen (nextPrime 19 0 71475073677 141696091680) 239 103 = true) := ⟨by decide +kernel⟩
lemma row161 : screen (nextPrime 19 0 71475073677 141696091680) 239 103 = true := tile_row161.h

set_option maxHeartbeats 6400000 in
lemma block159 : slots 19 83 1 [] 71475073677 141696091680 = true := by
  rw [slots]
  exact many_cert (L:=341) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=156) (n:=103) row160 row161)

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 83 1 [] 2072777136633 4109349340800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 19 83 1 [] 60110536962357 119171293565280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 19 83 1 [] 1743205571908353 3455967676075200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block154 : slots 19 83 1 [(29,1,false)] 84988197 162682080 = true := by
  rw [slots]
  refine next_exp block155 ?_
  refine next_exp block159 ?_
  refine next_exp block162 ?_
  refine next_exp block163 ?_
  refine next_exp block164 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row167 : Tile (screen (nextPrime 19 0 56687127399 112453987800) 83 144 = true) := ⟨by decide +kernel⟩
lemma row167 : screen (nextPrime 19 0 56687127399 112453987800) 83 144 = true := tile_row167.h

set_option maxHeartbeats 6400000 in
def tile_row168 : Tile (screen (nextPrime 19 0 56687127399 112453987800) 227 143 = true) := ⟨by decide +kernel⟩
lemma row168 : screen (nextPrime 19 0 56687127399 112453987800) 227 143 = true := tile_row168.h

set_option maxHeartbeats 6400000 in
lemma block166 : slots 19 83 1 [] 56687127399 112453987800 = true := by
  rw [slots]
  exact many_cert (L:=369) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=144) (n:=143) row167 row168)

set_option maxHeartbeats 6400000 in
lemma block169 : slots 19 83 1 [] 1643926694571 3264914112460 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block170 : slots 19 83 1 [] 47673874142559 94686257727600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block171 : slots 19 83 1 [] 1382542350134211 2745905222566660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block165 : slots 19 83 1 [(29,1,false)] 1954728531 3748466260 = true := by
  rw [slots]
  refine next_exp block166 ?_
  refine next_exp block169 ?_
  refine next_exp block170 ?_
  refine next_exp block171 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block172 : slots 19 83 1 [(29,1,false)] 44958756213 86221502400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block173 : slots 19 83 1 [(29,1,false)] 1034051392899 1983101333620 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block174 : slots 19 83 1 [(29,1,false)] 23783182036677 45611337451680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block175 : slots 19 83 1 [(29,1,false)] 547013186843571 1049060768167060 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block153 : slots 19 83 1 [(23,1,false),(29,1,false)] 3695139 6778420 = true := by
  rw [slots]
  refine next_exp block154 ?_
  refine next_exp block165 ?_
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  refine next_exp block174 ?_
  refine next_exp block175 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row179 : Tile (screen (nextPrime 19 0 46828496547 92972808720) 83 80 = true) := ⟨by decide +kernel⟩
lemma row179 : screen (nextPrime 19 0 46828496547 92972808720) 83 80 = true := tile_row179.h

set_option maxHeartbeats 6400000 in
def tile_row180 : Tile (screen (nextPrime 19 0 46828496547 92972808720) 163 248 = true) := ⟨by decide +kernel⟩
lemma row180 : screen (nextPrime 19 0 46828496547 92972808720) 163 248 = true := tile_row180.h

set_option maxHeartbeats 6400000 in
lemma block178 : slots 19 83 1 [] 46828496547 92972808720 = true := by
  rw [slots]
  exact many_cert (L:=410) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=80) (n:=248) row179 row180)

set_option maxHeartbeats 6400000 in
lemma block181 : slots 19 83 1 [] 1358026399863 2699310546504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block182 : slots 19 83 1 [] 39382765596027 78283104942240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block183 : slots 19 83 1 [] 1142100202284783 2270213142418584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block177 : slots 19 83 1 [(29,1,false)] 1614775743 3099093624 = true := by
  rw [slots]
  refine next_exp block178 ?_
  refine next_exp block181 ?_
  refine next_exp block182 ?_
  refine next_exp block183 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row186 : Tile (screen (nextPrime 19 0 1077055420581 2142248467590) 83 426 = true) := ⟨by decide +kernel⟩
lemma row186 : screen (nextPrime 19 0 1077055420581 2142248467590) 83 426 = true := tile_row186.h

set_option maxHeartbeats 6400000 in
def tile_row187 : Tile (screen (nextPrime 19 0 1077055420581 2142248467590) 509 36 = true) := ⟨by decide +kernel⟩
lemma row187 : screen (nextPrime 19 0 1077055420581 2142248467590) 509 36 = true := tile_row187.h

set_option maxHeartbeats 6400000 in
lemma block185 : slots 19 83 1 [] 1077055420581 2142248467590 = true := by
  rw [slots]
  exact many_cert (L:=544) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=426) (n:=36) row186 row187)

set_option maxHeartbeats 6400000 in
lemma block188 : slots 19 83 1 [] 31234607196849 62196613842363 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block189 : slots 19 83 1 [] 905803608708621 1803773209710780 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block184 : slots 19 83 1 [(29,1,false)] 37139842089 71408282253 = true := by
  rw [slots]
  refine next_exp block185 ?_
  refine next_exp block188 ?_
  refine next_exp block189 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block190 : slots 19 83 1 [(29,1,false)] 854216368047 1642519620720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block191 : slots 19 83 1 [(29,1,false)] 19646976465081 37778080405461 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block192 : slots 19 83 1 [(29,1,false)] 451880458696863 868895978454504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block176 : slots 19 83 1 [(23,1,false),(29,1,false)] 70207641 129128901 = true := by
  rw [slots]
  refine next_exp block177 ?_
  refine next_exp block184 ?_
  refine next_exp block190 ?_
  refine next_exp block191 ?_
  refine next_exp block192 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block194 : slots 19 83 1 [(29,1,false)] 30680739117 58890912960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block195 : slots 19 83 1 [(29,1,false)] 705656999691 1356944786120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block196 : slots 19 83 1 [(29,1,false)] 16230110992893 31212183868800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block197 : slots 19 83 1 [(29,1,false)] 373292552836539 717882682770440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block193 : slots 19 83 1 [(23,1,false),(29,1,false)] 1333945179 2453788040 = true := by
  rw [slots]
  refine next_exp block194 ?_
  refine next_exp block195 ?_
  refine next_exp block196 ?_
  refine next_exp block197 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block198 : slots 19 83 1 [(23,1,false),(29,1,false)] 25344958401 46622311681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block199 : slots 19 83 1 [(23,1,false),(29,1,false)] 481554209619 885824260860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block200 : slots 19 83 1 [(23,1,false),(29,1,false)] 9149529982761 16830661295261 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block201 : slots 19 83 1 [(23,1,false),(29,1,false)] 173841069672459 319782564948880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block152 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block153 ?_
  refine next_exp block176 ?_
  refine next_exp block193 ?_
  refine next_exp block198 ?_
  refine next_exp block199 ?_
  refine next_exp block200 ?_
  refine next_exp block201 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row206 : Tile (screen (nextPrime 19 0 17252603991 34164979200) 83 24 = true) := ⟨by decide +kernel⟩
lemma row206 : screen (nextPrime 19 0 17252603991 34164979200) 83 24 = true := tile_row206.h

set_option maxHeartbeats 6400000 in
def tile_row207 : Tile (screen (nextPrime 19 0 17252603991 34164979200) 107 198 = true) := ⟨by decide +kernel⟩
lemma row207 : screen (nextPrime 19 0 17252603991 34164979200) 107 198 = true := tile_row207.h

set_option maxHeartbeats 6400000 in
lemma block205 : slots 19 83 1 [] 17252603991 34164979200 = true := by
  rw [slots]
  exact many_cert (L:=304) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=198) row206 row207)

set_option maxHeartbeats 6400000 in
lemma block208 : slots 19 83 1 [] 500325515739 991923229440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block209 : slots 19 83 1 [] 14509439956431 28766912486400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block210 : slots 19 83 1 [] 420773758736499 834241600938240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block204 : slots 19 83 1 [(29,1,false)] 594917379 1138832640 = true := by
  rw [slots]
  refine next_exp block205 ?_
  refine next_exp block208 ?_
  refine next_exp block209 ?_
  refine next_exp block210 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block212 : slots 19 83 1 [] 396809891793 787218062400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block213 : slots 19 83 1 [] 11507486861997 22855564411680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block214 : slots 19 83 1 [] 333717118997913 662837608540800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block211 : slots 19 83 1 [(29,1,false)] 13683099717 26240602080 = true := by
  rw [slots]
  refine next_exp block212 ?_
  refine next_exp block213 ?_
  refine next_exp block214 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block215 : slots 19 83 1 [(29,1,false)] 314711293491 603581299200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block216 : slots 19 83 1 [(29,1,false)] 7238359750293 13882417332960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block217 : slots 19 83 1 [(29,1,false)] 166482274256739 319295646109440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block203 : slots 19 83 1 [(23,1,false),(29,1,false)] 25865973 47451360 = true := by
  rw [slots]
  refine next_exp block204 ?_
  refine next_exp block211 ?_
  refine next_exp block215 ?_
  refine next_exp block216 ?_
  refine next_exp block217 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block220 : slots 19 83 1 [] 327799475829 650842853760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block221 : slots 19 83 1 [] 9506184799041 18896137520832 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block222 : slots 19 83 1 [] 275679359172189 548009682865920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block219 : slots 19 83 1 [(29,1,false)] 11303430201 21694761792 = true := by
  rw [slots]
  refine next_exp block220 ?_
  refine next_exp block221 ?_
  refine next_exp block222 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block223 : slots 19 83 1 [(29,1,false)] 259978894623 499883469624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block224 : slots 19 83 1 [(29,1,false)] 5979514576329 11498223749760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block225 : slots 19 83 1 [(29,1,false)] 137528835255567 264460050192888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block218 : slots 19 83 1 [(23,1,false),(29,1,false)] 491453487 903948408 = true := by
  rw [slots]
  refine next_exp block219 ?_
  refine next_exp block223 ?_
  refine next_exp block224 ?_
  refine next_exp block225 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block226 : slots 19 83 1 [(23,1,false),(29,1,false)] 9337616253 17177392320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block227 : slots 19 83 1 [(23,1,false),(29,1,false)] 177414708807 326372826648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block228 : slots 19 83 1 [(23,1,false),(29,1,false)] 3370879467333 6201086078880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block229 : slots 19 83 1 [(23,1,false),(29,1,false)] 64046709879327 117820637871288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block230 : slots 19 83 1 [(23,1,false),(29,1,false)] 1216887487707213 2238592121927040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block202 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block203 ?_
  refine next_exp block218 ?_
  refine next_exp block226 ?_
  refine next_exp block227 ?_
  refine next_exp block228 ?_
  refine next_exp block229 ?_
  refine next_exp block230 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row235 : Tile (screen (nextPrime 19 0 120768227937 239156596800) 83 84 = true) := ⟨by decide +kernel⟩
lemma row235 : screen (nextPrime 19 0 120768227937 239156596800) 83 84 = true := tile_row235.h

set_option maxHeartbeats 6400000 in
def tile_row236 : Tile (screen (nextPrime 19 0 120768227937 239156596800) 167 138 = true) := ⟨by decide +kernel⟩
lemma row236 : screen (nextPrime 19 0 120768227937 239156596800) 167 138 = true := tile_row236.h

set_option maxHeartbeats 6400000 in
lemma block234 : slots 19 83 1 [] 120768227937 239156596800 = true := by
  rw [slots]
  exact many_cert (L:=304) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=84) (n:=138) row235 row236)

set_option maxHeartbeats 6400000 in
lemma block237 : slots 19 83 1 [] 3502278610173 6943513193760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block238 : slots 19 83 1 [] 101566079695017 201369854505600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block233 : slots 19 83 1 [(29,1,false)] 4164421653 7971886560 = true := by
  rw [slots]
  refine next_exp block234 ?_
  refine next_exp block237 ?_
  refine next_exp block238 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block239 : slots 19 83 1 [(29,1,false)] 95781698019 183685552820 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block240 : slots 19 83 1 [(29,1,false)] 2202979054437 4225099876800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block241 : slots 19 83 1 [(29,1,false)] 50668518252051 97177629328340 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block242 : slots 19 83 1 [(29,1,false)] 1165375919797173 2235085806713760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block232 : slots 19 83 1 [(23,1,false),(29,1,false)] 181061811 332161940 = true := by
  rw [slots]
  refine next_exp block233 ?_
  refine next_exp block239 ?_
  refine next_exp block240 ?_
  refine next_exp block241 ?_
  refine next_exp block242 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block243 : slots 19 83 1 [(23,1,false),(29,1,false)] 3440174409 6327684957 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block244 : slots 19 83 1 [(23,1,false),(29,1,false)] 65363313771 120242622280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block245 : slots 19 83 1 [(23,1,false),(29,1,false)] 1241902961649 2284626431417 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block246 : slots 19 83 1 [(23,1,false),(29,1,false)] 23596156271331 43407918805020 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block247 : slots 19 83 1 [(23,1,false),(29,1,false)] 448326969155289 824750473903477 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block231 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 9529569 16608097 = true := by
  rw [slots]
  refine next_exp block232 ?_
  refine next_exp block243 ?_
  refine next_exp block244 ?_
  refine next_exp block245 ?_
  refine next_exp block246 ?_
  refine next_exp block247 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block250 : slots 19 83 1 [(29,1,false)] 29150951571 55803264000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block251 : slots 19 83 1 [(29,1,false)] 670471886133 1285800208000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block252 : slots 19 83 1 [(29,1,false)] 15420853381059 29575729920000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block253 : slots 19 83 1 [(29,1,false)] 354679627764357 680244113296000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block249 : slots 19 83 1 [(23,1,false),(29,1,false)] 1267432677 2325136000 = true := by
  rw [slots]
  refine next_exp block250 ?_
  refine next_exp block251 ?_
  refine next_exp block252 ?_
  refine next_exp block253 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block254 : slots 19 83 1 [(23,1,false),(29,1,false)] 24081220863 44293840800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block255 : slots 19 83 1 [(23,1,false),(29,1,false)] 457543196397 841699232000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block256 : slots 19 83 1 [(23,1,false),(29,1,false)] 8693320731543 15992401664800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block257 : slots 19 83 1 [(23,1,false),(29,1,false)] 165173093899317 303855747888000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block248 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 66706983 116256800 = true := by
  rw [slots]
  refine next_exp block249 ?_
  refine next_exp block254 ?_
  refine next_exp block255 ?_
  refine next_exp block256 ?_
  refine next_exp block257 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block258 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block259 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block260 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block261 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block262 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block263 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block264 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block265 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block85 ?_
  refine next_exp block152 ?_
  refine next_exp block202 ?_
  refine next_exp block231 ?_
  refine next_exp block248 ?_
  refine next_exp block258 ?_
  refine next_exp block259 ?_
  refine next_exp block260 ?_
  refine next_exp block261 ?_
  refine next_exp block262 ?_
  refine next_exp block263 ?_
  refine next_exp block264 ?_
  refine next_exp block265 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row271 : Tile (screen (nextPrime 19 0 150897411 298771200) 83 20 = true) := ⟨by decide +kernel⟩
lemma row271 : screen (nextPrime 19 0 150897411 298771200) 83 20 = true := tile_row271.h

set_option maxHeartbeats 6400000 in
def tile_row272 : Tile (screen (nextPrime 19 0 150897411 298771200) 103 10 = true) := ⟨by decide +kernel⟩
lemma row272 : screen (nextPrime 19 0 150897411 298771200) 103 10 = true := tile_row272.h

set_option maxHeartbeats 6400000 in
def tile_row273 : Tile (screen (nextPrime 19 0 150897411 298771200) 113 150 = true) := ⟨by decide +kernel⟩
lemma row273 : screen (nextPrime 19 0 150897411 298771200) 113 150 = true := tile_row273.h

set_option maxHeartbeats 6400000 in
def tile_row274 : Tile (screen (nextPrime 19 0 150897411 298771200) 263 37 = true) := ⟨by decide +kernel⟩
lemma row274 : screen (nextPrime 19 0 150897411 298771200) 263 37 = true := tile_row274.h

set_option maxHeartbeats 6400000 in
lemma block270 : slots 19 83 1 [] 150897411 298771200 = true := by
  rw [slots]
  exact many_cert (L:=299) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30) (n:=187) (window_cat (m:=20) (n:=10) row271 row272) (window_cat (m:=150) (n:=37) row273 row274))

set_option maxHeartbeats 6400000 in
def tile_row276 : Tile (screen (nextPrime 19 0 4376024919 8674323840) 83 66 = true) := ⟨by decide +kernel⟩
lemma row276 : screen (nextPrime 19 0 4376024919 8674323840) 83 66 = true := tile_row276.h

set_option maxHeartbeats 6400000 in
def tile_row277 : Tile (screen (nextPrime 19 0 4376024919 8674323840) 149 189 = true) := ⟨by decide +kernel⟩
lemma row277 : screen (nextPrime 19 0 4376024919 8674323840) 149 189 = true := tile_row277.h

set_option maxHeartbeats 6400000 in
lemma block275 : slots 19 83 1 [] 4376024919 8674323840 = true := by
  rw [slots]
  exact many_cert (L:=337) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=66) (n:=189) row276 row277)

set_option maxHeartbeats 6400000 in
lemma block278 : slots 19 83 1 [] 126904722651 251565350400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block279 : slots 19 83 1 [] 3680236956879 7295405120640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block280 : slots 19 83 1 [] 106726871749491 211566758457600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block269 : slots 19 83 1 [(29,1,false)] 5203359 9959040 = true := by
  rw [slots]
  refine next_exp block270 ?_
  refine next_exp block275 ?_
  refine next_exp block278 ?_
  refine next_exp block279 ?_
  refine next_exp block280 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row283 : Tile (screen (nextPrime 19 0 3470640453 6884186400) 83 84 = true) := ⟨by decide +kernel⟩
lemma row283 : screen (nextPrime 19 0 3470640453 6884186400) 83 84 = true := tile_row283.h

set_option maxHeartbeats 6400000 in
def tile_row284 : Tile (screen (nextPrime 19 0 3470640453 6884186400) 167 198 = true) := ⟨by decide +kernel⟩
lemma row284 : screen (nextPrime 19 0 3470640453 6884186400) 167 198 = true := tile_row284.h

set_option maxHeartbeats 6400000 in
lemma block282 : slots 19 83 1 [] 3470640453 6884186400 = true := by
  rw [slots]
  exact many_cert (L:=364) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=84) (n:=198) row283 row284)

set_option maxHeartbeats 6400000 in
def tile_row286 : Tile (screen (nextPrime 19 0 100648573137 199870878480) 83 228 = true) := ⟨by decide +kernel⟩
lemma row286 : screen (nextPrime 19 0 100648573137 199870878480) 83 228 = true := tile_row286.h

set_option maxHeartbeats 6400000 in
def tile_row287 : Tile (screen (nextPrime 19 0 100648573137 199870878480) 311 113 = true) := ⟨by decide +kernel⟩
lemma row287 : screen (nextPrime 19 0 100648573137 199870878480) 311 113 = true := tile_row287.h

set_option maxHeartbeats 6400000 in
lemma block285 : slots 19 83 1 [] 100648573137 199870878480 = true := by
  rw [slots]
  exact many_cert (L:=423) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=228) (n:=113) row286 row287)

set_option maxHeartbeats 6400000 in
lemma block288 : slots 19 83 1 [] 2918808620973 5796484948800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block289 : slots 19 83 1 [] 84645450008217 168098292988080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block281 : slots 19 83 1 [(29,1,false)] 119677257 229472880 = true := by
  rw [slots]
  refine next_exp block282 ?_
  refine next_exp block285 ?_
  refine next_exp block288 ?_
  refine next_exp block289 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row292 : Tile (screen (nextPrime 19 0 79824730419 158348736000) 83 174 = true) := ⟨by decide +kernel⟩
lemma row292 : screen (nextPrime 19 0 79824730419 158348736000) 83 174 = true := tile_row292.h

set_option maxHeartbeats 6400000 in
def tile_row293 : Tile (screen (nextPrime 19 0 79824730419 158348736000) 257 112 = true) := ⟨by decide +kernel⟩
lemma row293 : screen (nextPrime 19 0 79824730419 158348736000) 257 112 = true := tile_row293.h

set_option maxHeartbeats 6400000 in
lemma block291 : slots 19 83 1 [] 79824730419 158348736000 = true := by
  rw [slots]
  exact many_cert (L:=368) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=174) (n:=112) row292 row293)

set_option maxHeartbeats 6400000 in
lemma block294 : slots 19 83 1 [] 2314917182151 4597391635200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block295 : slots 19 83 1 [] 67132598282379 133329635712000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block290 : slots 19 83 1 [(29,1,false)] 2752576911 5278291200 = true := by
  rw [slots]
  refine next_exp block291 ?_
  refine next_exp block294 ?_
  refine next_exp block295 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block296 : slots 19 83 1 [(29,1,false)] 63309268953 121401112560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block297 : slots 19 83 1 [(29,1,false)] 1456113185919 2792226003840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block298 : slots 19 83 1 [(29,1,false)] 33490603276137 64221198503280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block299 : slots 19 83 1 [(29,1,false)] 770283875351151 1477087565990400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block268 : slots 19 83 1 [(23,1,false),(29,1,false)] 226233 414960 = true := by
  rw [slots]
  refine next_exp block269 ?_
  refine next_exp block281 ?_
  refine next_exp block290 ?_
  refine next_exp block296 ?_
  refine next_exp block297 ?_
  refine next_exp block298 ?_
  refine next_exp block299 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row303 : Tile (screen (nextPrime 19 0 2867050809 5691591360) 83 68 = true) := ⟨by decide +kernel⟩
lemma row303 : screen (nextPrime 19 0 2867050809 5691591360) 83 68 = true := tile_row303.h

set_option maxHeartbeats 6400000 in
def tile_row304 : Tile (screen (nextPrime 19 0 2867050809 5691591360) 151 88 = true) := ⟨by decide +kernel⟩
lemma row304 : screen (nextPrime 19 0 2867050809 5691591360) 151 88 = true := tile_row304.h

set_option maxHeartbeats 6400000 in
def tile_row305 : Tile (screen (nextPrime 19 0 2867050809 5691591360) 239 166 = true) := ⟨by decide +kernel⟩
lemma row305 : screen (nextPrime 19 0 2867050809 5691591360) 239 166 = true := tile_row305.h

set_option maxHeartbeats 6400000 in
lemma block302 : slots 19 83 1 [] 2867050809 5691591360 = true := by
  rw [slots]
  exact many_cert (L:=404) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=68) (n:=254) row303 (window_cat (m:=88) (n:=166) row304 row305))

set_option maxHeartbeats 6400000 in
def tile_row307 : Tile (screen (nextPrime 19 0 83144473461 165245869152) 83 146 = true) := ⟨by decide +kernel⟩
lemma row307 : screen (nextPrime 19 0 83144473461 165245869152) 83 146 = true := tile_row307.h

set_option maxHeartbeats 6400000 in
def tile_row308 : Tile (screen (nextPrime 19 0 83144473461 165245869152) 229 250 = true) := ⟨by decide +kernel⟩
lemma row308 : screen (nextPrime 19 0 83144473461 165245869152) 229 250 = true := tile_row308.h

set_option maxHeartbeats 6400000 in
lemma block306 : slots 19 83 1 [] 83144473461 165245869152 = true := by
  rw [slots]
  exact many_cert (L:=478) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=146) (n:=250) row307 row308)

set_option maxHeartbeats 6400000 in
lemma block309 : slots 19 83 1 [] 2411189730369 4792319925120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block310 : slots 19 83 1 [] 69924502180701 138977467548192 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block301 : slots 19 83 1 [(29,1,false)] 98863821 189719712 = true := by
  rw [slots]
  refine next_exp block302 ?_
  refine next_exp block306 ?_
  refine next_exp block309 ?_
  refine next_exp block310 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row313 : Tile (screen (nextPrime 19 0 65942168607 131143750920) 83 128 = true) := ⟨by decide +kernel⟩
lemma row313 : screen (nextPrime 19 0 65942168607 131143750920) 83 128 = true := tile_row313.h

set_option maxHeartbeats 6400000 in
def tile_row314 : Tile (screen (nextPrime 19 0 65942168607 131143750920) 211 324 = true) := ⟨by decide +kernel⟩
lemma row314 : screen (nextPrime 19 0 65942168607 131143750920) 211 324 = true := tile_row314.h

set_option maxHeartbeats 6400000 in
lemma block312 : slots 19 83 1 [] 65942168607 131143750920 = true := by
  rw [slots]
  exact many_cert (L:=534) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=128) (n:=324) row313 row314)

set_option maxHeartbeats 6400000 in
def tile_row316 : Tile (screen (nextPrime 19 0 1912322889603 3807540235044) 83 404 = true) := ⟨by decide +kernel⟩
lemma row316 : screen (nextPrime 19 0 1912322889603 3807540235044) 83 404 = true := tile_row316.h

set_option maxHeartbeats 6400000 in
def tile_row317 : Tile (screen (nextPrime 19 0 1912322889603 3807540235044) 487 184 = true) := ⟨by decide +kernel⟩
lemma row317 : screen (nextPrime 19 0 1912322889603 3807540235044) 487 184 = true := tile_row317.h

set_option maxHeartbeats 6400000 in
lemma block315 : slots 19 83 1 [] 1912322889603 3807540235044 = true := by
  rw [slots]
  exact many_cert (L:=670) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=404) (n:=184) row316 row317)

set_option maxHeartbeats 6400000 in
lemma block318 : slots 19 83 1 [] 55457363798487 110423038274640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block319 : slots 19 83 1 [] 1608263550156123 3202272481422924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block311 : slots 19 83 1 [(29,1,false)] 2273867883 4371458364 = true := by
  rw [slots]
  refine next_exp block312 ?_
  refine next_exp block315 ?_
  refine next_exp block318 ?_
  refine next_exp block319 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block320 : slots 19 83 1 [(29,1,false)] 52298961309 100551447360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block321 : slots 19 83 1 [(29,1,false)] 1202876110107 2312691194268 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block322 : slots 19 83 1 [(29,1,false)] 27666150532461 53191905373152 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block323 : slots 19 83 1 [(29,1,false)] 636321462246603 1223413831487484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block300 : slots 19 83 1 [(23,1,false),(29,1,false)] 4298427 7904988 = true := by
  rw [slots]
  refine next_exp block301 ?_
  refine next_exp block311 ?_
  refine next_exp block320 ?_
  refine next_exp block321 ?_
  refine next_exp block322 ?_
  refine next_exp block323 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row327 : Tile (screen (nextPrime 19 0 54473965371 108155174400) 83 84 = true) := ⟨by decide +kernel⟩
lemma row327 : screen (nextPrime 19 0 54473965371 108155174400) 83 84 = true := tile_row327.h

set_option maxHeartbeats 6400000 in
def tile_row328 : Tile (screen (nextPrime 19 0 54473965371 108155174400) 167 246 = true) := ⟨by decide +kernel⟩
lemma row328 : screen (nextPrime 19 0 54473965371 108155174400) 167 246 = true := tile_row328.h

set_option maxHeartbeats 6400000 in
lemma block326 : slots 19 83 1 [] 54473965371 108155174400 = true := by
  rw [slots]
  exact many_cert (L:=412) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=84) (n:=246) row327 row328)

set_option maxHeartbeats 6400000 in
lemma block329 : slots 19 83 1 [] 1579744995759 3140105230080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block330 : slots 19 83 1 [] 45812604877011 91066656844800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block331 : slots 19 83 1 [] 1328565541433319 2640936653671680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block325 : slots 19 83 1 [(29,1,false)] 1878412599 3605172480 = true := by
  rw [slots]
  refine next_exp block326 ?_
  refine next_exp block329 ?_
  refine next_exp block330 ?_
  refine next_exp block331 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block332 : slots 19 83 1 [(29,1,false)] 43203489777 83069182560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block333 : slots 19 83 1 [(29,1,false)] 993680264871 1910741414400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block334 : slots 19 83 1 [(29,1,false)] 22854646092033 43947202746720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block335 : slots 19 83 1 [(29,1,false)] 525656860116759 1010785813390080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block324 : slots 19 83 1 [(23,1,false),(29,1,false)] 81670113 150215520 = true := by
  rw [slots]
  refine next_exp block325 ?_
  refine next_exp block332 ?_
  refine next_exp block333 ?_
  refine next_exp block334 ?_
  refine next_exp block335 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block337 : slots 19 83 1 [(29,1,false)] 35689839381 68498775072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block338 : slots 19 83 1 [(29,1,false)] 820866305763 1578325942284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block339 : slots 19 83 1 [(29,1,false)] 18879925032549 36304350788160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block340 : slots 19 83 1 [(29,1,false)] 434238275748627 835002922243308 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block336 : slots 19 83 1 [(23,1,false),(29,1,false)] 1551732147 2854115628 = true := by
  rw [slots]
  refine next_exp block337 ?_
  refine next_exp block338 ?_
  refine next_exp block339 ?_
  refine next_exp block340 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block341 : slots 19 83 1 [(23,1,false),(29,1,false)] 29482910793 54228217680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block342 : slots 19 83 1 [(23,1,false),(29,1,false)] 560175305067 1030336156668 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block343 : slots 19 83 1 [(23,1,false),(29,1,false)] 10643330796273 19576386997440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block344 : slots 19 83 1 [(23,1,false),(29,1,false)] 202223285129187 371951352972108 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block267 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 11907 20748 = true := by
  rw [slots]
  refine next_exp block268 ?_
  refine next_exp block300 ?_
  refine next_exp block324 ?_
  refine next_exp block336 ?_
  refine next_exp block341 ?_
  refine next_exp block342 ?_
  refine next_exp block343 ?_
  refine next_exp block344 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row349 : Tile (screen (nextPrime 19 0 1056281877 2096640000) 83 68 = true) := ⟨by decide +kernel⟩
lemma row349 : screen (nextPrime 19 0 1056281877 2096640000) 83 68 = true := tile_row349.h

set_option maxHeartbeats 6400000 in
def tile_row350 : Tile (screen (nextPrime 19 0 1056281877 2096640000) 151 82 = true) := ⟨by decide +kernel⟩
lemma row350 : screen (nextPrime 19 0 1056281877 2096640000) 151 82 = true := tile_row350.h

set_option maxHeartbeats 6400000 in
def tile_row351 : Tile (screen (nextPrime 19 0 1056281877 2096640000) 233 166 = true) := ⟨by decide +kernel⟩
lemma row351 : screen (nextPrime 19 0 1056281877 2096640000) 233 166 = true := tile_row351.h

set_option maxHeartbeats 6400000 in
lemma block348 : slots 19 83 1 [] 1056281877 2096640000 = true := by
  rw [slots]
  exact many_cert (L:=398) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=68) (n:=248) row349 (window_cat (m:=82) (n:=166) row350 row351))

set_option maxHeartbeats 6400000 in
def tile_row353 : Tile (screen (nextPrime 19 0 30632174433 60872448000) 83 98 = true) := ⟨by decide +kernel⟩
lemma row353 : screen (nextPrime 19 0 30632174433 60872448000) 83 98 = true := tile_row353.h

set_option maxHeartbeats 6400000 in
def tile_row354 : Tile (screen (nextPrime 19 0 30632174433 60872448000) 181 186 = true) := ⟨by decide +kernel⟩
lemma row354 : screen (nextPrime 19 0 30632174433 60872448000) 181 186 = true := tile_row354.h

set_option maxHeartbeats 6400000 in
def tile_row355 : Tile (screen (nextPrime 19 0 30632174433 60872448000) 367 102 = true) := ⟨by decide +kernel⟩
lemma row355 : screen (nextPrime 19 0 30632174433 60872448000) 367 102 = true := tile_row355.h

set_option maxHeartbeats 6400000 in
lemma block352 : slots 19 83 1 [] 30632174433 60872448000 = true := by
  rw [slots]
  exact many_cert (L:=468) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=98) (n:=288) row353 (window_cat (m:=186) (n:=102) row354 row355))

set_option maxHeartbeats 6400000 in
lemma block356 : slots 19 83 1 [] 888333058557 1765370880000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block357 : slots 19 83 1 [] 25761658698153 51195825408000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block358 : slots 19 83 1 [] 747088102246437 1484679006720000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block347 : slots 19 83 1 [(29,1,false)] 36423513 69888000 = true := by
  rw [slots]
  refine next_exp block348 ?_
  refine next_exp block352 ?_
  refine next_exp block356 ?_
  refine next_exp block357 ?_
  refine next_exp block358 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row361 : Tile (screen (nextPrime 19 0 24294483171 48310080000) 83 128 = true) := ⟨by decide +kernel⟩
lemma row361 : screen (nextPrime 19 0 24294483171 48310080000) 83 128 = true := tile_row361.h

set_option maxHeartbeats 6400000 in
def tile_row362 : Tile (screen (nextPrime 19 0 24294483171 48310080000) 211 186 = true) := ⟨by decide +kernel⟩
lemma row362 : screen (nextPrime 19 0 24294483171 48310080000) 211 186 = true := tile_row362.h

set_option maxHeartbeats 6400000 in
def tile_row363 : Tile (screen (nextPrime 19 0 24294483171 48310080000) 397 126 = true) := ⟨by decide +kernel⟩
lemma row363 : screen (nextPrime 19 0 24294483171 48310080000) 397 126 = true := tile_row363.h

set_option maxHeartbeats 6400000 in
lemma block360 : slots 19 83 1 [] 24294483171 48310080000 = true := by
  rw [slots]
  exact many_cert (L:=522) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=128) (n:=312) row361 (window_cat (m:=186) (n:=126) row362 row363))

set_option maxHeartbeats 6400000 in
def tile_row365 : Tile (screen (nextPrime 19 0 704540011959 1402602656000) 83 270 = true) := ⟨by decide +kernel⟩
lemma row365 : screen (nextPrime 19 0 704540011959 1402602656000) 83 270 = true := tile_row365.h

set_option maxHeartbeats 6400000 in
def tile_row366 : Tile (screen (nextPrime 19 0 704540011959 1402602656000) 353 300 = true) := ⟨by decide +kernel⟩
lemma row366 : screen (nextPrime 19 0 704540011959 1402602656000) 353 300 = true := tile_row366.h

set_option maxHeartbeats 6400000 in
lemma block364 : slots 19 83 1 [] 704540011959 1402602656000 = true := by
  rw [slots]
  exact many_cert (L:=652) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=270) (n:=300) row365 row366)

set_option maxHeartbeats 6400000 in
lemma block367 : slots 19 83 1 [] 20431660346811 40677087360000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block368 : slots 19 83 1 [] 592518150057519 1179637143776000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block359 : slots 19 83 1 [(29,1,false)] 837740799 1610336000 = true := by
  rw [slots]
  refine next_exp block360 ?_
  refine next_exp block364 ?_
  refine next_exp block367 ?_
  refine next_exp block368 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row371 : Tile (screen (nextPrime 19 0 558773112933 1111219200000) 83 284 = true) := ⟨by decide +kernel⟩
lemma row371 : screen (nextPrime 19 0 558773112933 1111219200000) 83 284 = true := tile_row371.h

set_option maxHeartbeats 6400000 in
def tile_row372 : Tile (screen (nextPrime 19 0 558773112933 1111219200000) 367 163 = true) := ⟨by decide +kernel⟩
lemma row372 : screen (nextPrime 19 0 558773112933 1111219200000) 367 163 = true := tile_row372.h

set_option maxHeartbeats 6400000 in
lemma block370 : slots 19 83 1 [] 558773112933 1111219200000 = true := by
  rw [slots]
  exact many_cert (L:=529) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=284) (n:=163) row371 row372)

set_option maxHeartbeats 6400000 in
lemma block373 : slots 19 83 1 [] 16204420275057 32262397440000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block374 : slots 19 83 1 [] 469928187976653 935646566400000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block369 : slots 19 83 1 [(29,1,false)] 19268038377 37040640000 = true := by
  rw [slots]
  refine next_exp block370 ?_
  refine next_exp block373 ?_
  refine next_exp block374 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block375 : slots 19 83 1 [(29,1,false)] 443164882671 851937632000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block376 : slots 19 83 1 [(29,1,false)] 10192792301433 19594568448000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block377 : slots 19 83 1 [(29,1,false)] 234434222932959 450675077216000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block346 : slots 19 83 1 [(23,1,false),(29,1,false)] 1583631 2912000 = true := by
  rw [slots]
  refine next_exp block347 ?_
  refine next_exp block359 ?_
  refine next_exp block369 ?_
  refine next_exp block375 ?_
  refine next_exp block376 ?_
  refine next_exp block377 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row381 : Tile (screen (nextPrime 19 0 20069355663 39940992000) 83 174 = true) := ⟨by decide +kernel⟩
lemma row381 : screen (nextPrime 19 0 20069355663 39940992000) 83 174 = true := tile_row381.h

set_option maxHeartbeats 6400000 in
def tile_row382 : Tile (screen (nextPrime 19 0 20069355663 39940992000) 257 200 = true) := ⟨by decide +kernel⟩
lemma row382 : screen (nextPrime 19 0 20069355663 39940992000) 257 200 = true := tile_row382.h

set_option maxHeartbeats 6400000 in
def tile_row383 : Tile (screen (nextPrime 19 0 20069355663 39940992000) 457 153 = true) := ⟨by decide +kernel⟩
lemma row383 : screen (nextPrime 19 0 20069355663 39940992000) 457 153 = true := tile_row383.h

set_option maxHeartbeats 6400000 in
lemma block380 : slots 19 83 1 [] 20069355663 39940992000 = true := by
  rw [slots]
  exact many_cert (L:=609) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=174) (n:=353) row381 (window_cat (m:=200) (n:=153) row382 row383))

set_option maxHeartbeats 6400000 in
def tile_row385 : Tile (screen (nextPrime 19 0 582011314227 1159620134400) 83 306 = true) := ⟨by decide +kernel⟩
lemma row385 : screen (nextPrime 19 0 582011314227 1159620134400) 83 306 = true := tile_row385.h

set_option maxHeartbeats 6400000 in
def tile_row386 : Tile (screen (nextPrime 19 0 582011314227 1159620134400) 389 405 = true) := ⟨by decide +kernel⟩
lemma row386 : screen (nextPrime 19 0 582011314227 1159620134400) 389 405 = true := tile_row386.h

set_option maxHeartbeats 6400000 in
lemma block384 : slots 19 83 1 [] 582011314227 1159620134400 = true := by
  rw [slots]
  exact many_cert (L:=793) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=306) (n:=405) row385 row386)

set_option maxHeartbeats 6400000 in
lemma block387 : slots 19 83 1 [] 16878328112583 33630315264000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block388 : slots 19 83 1 [] 489471515264907 975280474022400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block379 : slots 19 83 1 [(29,1,false)] 692046747 1331366400 = true := by
  rw [slots]
  refine next_exp block380 ?_
  refine next_exp block384 ?_
  refine next_exp block387 ?_
  refine next_exp block388 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row391 : Tile (screen (nextPrime 19 0 461595180249 920307024000) 83 360 = true) := ⟨by decide +kernel⟩
lemma row391 : screen (nextPrime 19 0 461595180249 920307024000) 83 360 = true := tile_row391.h

set_option maxHeartbeats 6400000 in
def tile_row392 : Tile (screen (nextPrime 19 0 461595180249 920307024000) 443 224 = true) := ⟨by decide +kernel⟩
lemma row392 : screen (nextPrime 19 0 461595180249 920307024000) 443 224 = true := tile_row392.h

set_option maxHeartbeats 6400000 in
def tile_row393 : Tile (screen (nextPrime 19 0 461595180249 920307024000) 667 294 = true) := ⟨by decide +kernel⟩
lemma row393 : screen (nextPrime 19 0 461595180249 920307024000) 667 294 = true := tile_row393.h

set_option maxHeartbeats 6400000 in
lemma block390 : slots 19 83 1 [] 461595180249 920307024000 = true := by
  rw [slots]
  exact many_cert (L:=960) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=360) (n:=518) row391 (window_cat (m:=224) (n:=294) row392 row393))

set_option maxHeartbeats 6400000 in
lemma block394 : slots 19 83 1 [] 13386260227221 26719580596800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block395 : slots 19 83 1 [] 388201546589409 774898514208000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block389 : slots 19 83 1 [(29,1,false)] 15917075181 30676900800 = true := by
  rw [slots]
  refine next_exp block390 ?_
  refine next_exp block394 ?_
  refine next_exp block395 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block396 : slots 19 83 1 [(29,1,false)] 366092729163 705624192000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block397 : slots 19 83 1 [(29,1,false)] 8420132770749 16229411889600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block398 : slots 19 83 1 [(29,1,false)] 193663053727227 373276528934400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block378 : slots 19 83 1 [(23,1,false),(29,1,false)] 30088989 55473600 = true := by
  rw [slots]
  refine next_exp block379 ?_
  refine next_exp block389 ?_
  refine next_exp block396 ?_
  refine next_exp block397 ?_
  refine next_exp block398 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row402 : Tile (screen (nextPrime 19 0 381317757597 758983680000) 83 230 = true) := ⟨by decide +kernel⟩
lemma row402 : screen (nextPrime 19 0 381317757597 758983680000) 83 230 = true := tile_row402.h

set_option maxHeartbeats 6400000 in
def tile_row403 : Tile (screen (nextPrime 19 0 381317757597 758983680000) 313 314 = true) := ⟨by decide +kernel⟩
lemma row403 : screen (nextPrime 19 0 381317757597 758983680000) 313 314 = true := tile_row403.h

set_option maxHeartbeats 6400000 in
lemma block401 : slots 19 83 1 [] 381317757597 758983680000 = true := by
  rw [slots]
  exact many_cert (L:=626) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=230) (n:=314) row402 row403)

set_option maxHeartbeats 6400000 in
lemma block404 : slots 19 83 1 [] 11058214970313 22035826176000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block405 : slots 19 83 1 [] 320688234139077 639064258560000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block400 : slots 19 83 1 [(29,1,false)] 13148888193 25299456000 = true := by
  rw [slots]
  refine next_exp block401 ?_
  refine next_exp block404 ?_
  refine next_exp block405 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block406 : slots 19 83 1 [(29,1,false)] 302424428439 582941632000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block407 : slots 19 83 1 [(29,1,false)] 6955761854097 13408711680000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block408 : slots 19 83 1 [(29,1,false)] 159982522644231 308401422784000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block399 : slots 19 83 1 [(23,1,false),(29,1,false)] 571690791 1054144000 = true := by
  rw [slots]
  refine next_exp block400 ?_
  refine next_exp block406 ?_
  refine next_exp block407 ?_
  refine next_exp block408 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block409 : slots 19 83 1 [(23,1,false),(29,1,false)] 10862125029 20028881600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block410 : slots 19 83 1 [(23,1,false),(29,1,false)] 206380375551 380548896000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block411 : slots 19 83 1 [(23,1,false),(29,1,false)] 3921227135469 7230429169600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block412 : slots 19 83 1 [(23,1,false),(29,1,false)] 74503315573911 137378154368000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block413 : slots 19 83 1 [(23,1,false),(29,1,false)] 1415562995904309 2610184933137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block345 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 83349 145600 = true := by
  rw [slots]
  refine next_exp block346 ?_
  refine next_exp block378 ?_
  refine next_exp block399 ?_
  refine next_exp block409 ?_
  refine next_exp block410 ?_
  refine next_exp block411 ?_
  refine next_exp block412 ?_
  refine next_exp block413 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row418 : Tile (screen (nextPrime 19 0 7393973139 14681721600) 83 68 = true) := ⟨by decide +kernel⟩
lemma row418 : screen (nextPrime 19 0 7393973139 14681721600) 83 68 = true := tile_row418.h

set_option maxHeartbeats 6400000 in
def tile_row419 : Tile (screen (nextPrime 19 0 7393973139 14681721600) 151 78 = true) := ⟨by decide +kernel⟩
lemma row419 : screen (nextPrime 19 0 7393973139 14681721600) 151 78 = true := tile_row419.h

set_option maxHeartbeats 6400000 in
def tile_row420 : Tile (screen (nextPrime 19 0 7393973139 14681721600) 229 189 = true) := ⟨by decide +kernel⟩
lemma row420 : screen (nextPrime 19 0 7393973139 14681721600) 229 189 = true := tile_row420.h

set_option maxHeartbeats 6400000 in
lemma block417 : slots 19 83 1 [] 7393973139 14681721600 = true := by
  rw [slots]
  exact many_cert (L:=417) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=68) (n:=267) row418 (window_cat (m:=78) (n:=189) row419 row420))

set_option maxHeartbeats 6400000 in
def tile_row422 : Tile (screen (nextPrime 19 0 214425221031 426259317120) 83 194 = true) := ⟨by decide +kernel⟩
lemma row422 : screen (nextPrime 19 0 214425221031 426259317120) 83 194 = true := tile_row422.h

set_option maxHeartbeats 6400000 in
def tile_row423 : Tile (screen (nextPrime 19 0 214425221031 426259317120) 277 220 = true) := ⟨by decide +kernel⟩
lemma row423 : screen (nextPrime 19 0 214425221031 426259317120) 277 220 = true := tile_row423.h

set_option maxHeartbeats 6400000 in
lemma block421 : slots 19 83 1 [] 214425221031 426259317120 = true := by
  rw [slots]
  exact many_cert (L:=496) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=194) (n:=220) row422 row423)

set_option maxHeartbeats 6400000 in
lemma block424 : slots 19 83 1 [] 6218331409899 12362009587200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block425 : slots 19 83 1 [] 180331610887071 358498767419520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block416 : slots 19 83 1 [(29,1,false)] 254964591 489390720 = true := by
  rw [slots]
  refine next_exp block417 ?_
  refine next_exp block421 ?_
  refine next_exp block424 ?_
  refine next_exp block425 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row428 : Tile (screen (nextPrime 19 0 170061382197 338291335200) 83 180 = true) := ⟨by decide +kernel⟩
lemma row428 : screen (nextPrime 19 0 170061382197 338291335200) 83 180 = true := tile_row428.h

set_option maxHeartbeats 6400000 in
def tile_row429 : Tile (screen (nextPrime 19 0 170061382197 338291335200) 263 295 = true) := ⟨by decide +kernel⟩
lemma row429 : screen (nextPrime 19 0 170061382197 338291335200) 263 295 = true := tile_row429.h

set_option maxHeartbeats 6400000 in
lemma block427 : slots 19 83 1 [] 170061382197 338291335200 = true := by
  rw [slots]
  exact many_cert (L:=557) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=180) (n:=295) row428 row429)

set_option maxHeartbeats 6400000 in
lemma block430 : slots 19 83 1 [] 4931780083713 9821725098640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block431 : slots 19 83 1 [] 143021622427677 284841304238400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block426 : slots 19 83 1 [(29,1,false)] 5864185593 11276377840 = true := by
  rw [slots]
  refine next_exp block427 ?_
  refine next_exp block430 ?_
  refine next_exp block431 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block432 : slots 19 83 1 [(29,1,false)] 134876268639 259377081600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block433 : slots 19 83 1 [(29,1,false)] 3102154178697 5965693268080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block434 : slots 19 83 1 [(29,1,false)] 71349546110031 137210965557120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block435 : slots 19 83 1 [(29,1,false)] 1641039560530713 3155852228205040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block415 : slots 19 83 1 [(23,1,false),(29,1,false)] 11085417 20391280 = true := by
  rw [slots]
  refine next_exp block416 ?_
  refine next_exp block426 ?_
  refine next_exp block432 ?_
  refine next_exp block433 ?_
  refine next_exp block434 ?_
  refine next_exp block435 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row439 : Tile (screen (nextPrime 19 0 140485489641 279686796480) 83 180 = true) := ⟨by decide +kernel⟩
lemma row439 : screen (nextPrime 19 0 140485489641 279686796480) 83 180 = true := tile_row439.h

set_option maxHeartbeats 6400000 in
def tile_row440 : Tile (screen (nextPrime 19 0 140485489641 279686796480) 263 394 = true) := ⟨by decide +kernel⟩
lemma row440 : screen (nextPrime 19 0 140485489641 279686796480) 263 394 = true := tile_row440.h

set_option maxHeartbeats 6400000 in
lemma block438 : slots 19 83 1 [] 140485489641 279686796480 = true := by
  rw [slots]
  exact many_cert (L:=656) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=180) (n:=394) row439 row440)

set_option maxHeartbeats 6400000 in
lemma block441 : slots 19 83 1 [] 4074079199589 8120239991136 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block442 : slots 19 83 1 [] 118148296788081 235496282636160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block437 : slots 19 83 1 [(29,1,false)] 4844327229 9322893216 = true := by
  rw [slots]
  refine next_exp block438 ?_
  refine next_exp block441 ?_
  refine next_exp block442 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block443 : slots 19 83 1 [(29,1,false)] 111419526267 214814997852 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block444 : slots 19 83 1 [(29,1,false)] 2562649104141 4941133404480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block445 : slots 19 83 1 [(29,1,false)] 58940929395243 113646456756924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block446 : slots 19 83 1 [(29,1,false)] 1355641376090589 2613868893863136 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block436 : slots 19 83 1 [(23,1,false),(29,1,false)] 210622923 388453884 = true := by
  rw [slots]
  refine next_exp block437 ?_
  refine next_exp block443 ?_
  refine next_exp block444 ?_
  refine next_exp block445 ?_
  refine next_exp block446 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block447 : slots 19 83 1 [(23,1,false),(29,1,false)] 4001835537 7381643360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block448 : slots 19 83 1 [(23,1,false),(29,1,false)] 76034875203 140252243404 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block449 : slots 19 83 1 [(23,1,false),(29,1,false)] 1444662628857 2664793644240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block450 : slots 19 83 1 [(23,1,false),(29,1,false)] 27448589948283 50631080260124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block451 : slots 19 83 1 [(23,1,false),(29,1,false)] 521523209017377 961990525961920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block414 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 583443 1019564 = true := by
  rw [slots]
  refine next_exp block415 ?_
  refine next_exp block436 ?_
  refine next_exp block447 ?_
  refine next_exp block448 ?_
  refine next_exp block449 ?_
  refine next_exp block450 ?_
  refine next_exp block451 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row456 : Tile (screen (nextPrime 19 0 51757811973 102777292800) 83 174 = true) := ⟨by decide +kernel⟩
lemma row456 : screen (nextPrime 19 0 51757811973 102777292800) 83 174 = true := tile_row456.h

set_option maxHeartbeats 6400000 in
def tile_row457 : Tile (screen (nextPrime 19 0 51757811973 102777292800) 257 164 = true) := ⟨by decide +kernel⟩
lemma row457 : screen (nextPrime 19 0 51757811973 102777292800) 257 164 = true := tile_row457.h

set_option maxHeartbeats 6400000 in
lemma block455 : slots 19 83 1 [] 51757811973 102777292800 = true := by
  rw [slots]
  exact many_cert (L:=420) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=174) (n:=164) row456 row457)

set_option maxHeartbeats 6400000 in
lemma block458 : slots 19 83 1 [] 1500976547217 2983967400960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block459 : slots 19 83 1 [] 43528319869293 86538480537600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block460 : slots 19 83 1 [] 1262321276209497 2509619361500160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block454 : slots 19 83 1 [(29,1,false)] 1784752137 3425909760 = true := by
  rw [slots]
  refine next_exp block455 ?_
  refine next_exp block458 ?_
  refine next_exp block459 ?_
  refine next_exp block460 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row463 : Tile (screen (nextPrime 19 0 1190429675379 2368160121600) 83 384 = true) := ⟨by decide +kernel⟩
lemma row463 : screen (nextPrime 19 0 1190429675379 2368160121600) 83 384 = true := tile_row463.h

set_option maxHeartbeats 6400000 in
def tile_row464 : Tile (screen (nextPrime 19 0 1190429675379 2368160121600) 467 96 = true) := ⟨by decide +kernel⟩
lemma row464 : screen (nextPrime 19 0 1190429675379 2368160121600) 467 96 = true := tile_row464.h

set_option maxHeartbeats 6400000 in
lemma block462 : slots 19 83 1 [] 1190429675379 2368160121600 = true := by
  rw [slots]
  exact many_cert (L:=562) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=384) (n:=96) row463 row464)

set_option maxHeartbeats 6400000 in
lemma block465 : slots 19 83 1 [] 34522460585991 68755582197120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block466 : slots 19 83 1 [] 1001151356993739 1993990822387200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block461 : slots 19 83 1 [(29,1,false)] 41049299151 78938670720 = true := by
  rw [slots]
  refine next_exp block462 ?_
  refine next_exp block465 ?_
  refine next_exp block466 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block467 : slots 19 83 1 [(29,1,false)] 944133880473 1815732172800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block468 : slots 19 83 1 [(29,1,false)] 21715079250879 41761982720640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block469 : slots 19 83 1 [(29,1,false)] 499446822770217 960525745320960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block453 : slots 19 83 1 [(23,1,false),(29,1,false)] 77597919 142746240 = true := by
  rw [slots]
  refine next_exp block454 ?_
  refine next_exp block461 ?_
  refine next_exp block467 ?_
  refine next_exp block468 ?_
  refine next_exp block469 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row473 : Tile (screen (nextPrime 19 0 983398427487 1957907427840) 83 296 = true) := ⟨by decide +kernel⟩
lemma row473 : screen (nextPrime 19 0 983398427487 1957907427840) 83 296 = true := tile_row473.h

set_option maxHeartbeats 6400000 in
def tile_row474 : Tile (screen (nextPrime 19 0 983398427487 1957907427840) 379 285 = true) := ⟨by decide +kernel⟩
lemma row474 : screen (nextPrime 19 0 983398427487 1957907427840) 379 285 = true := tile_row474.h

set_option maxHeartbeats 6400000 in
lemma block472 : slots 19 83 1 [] 983398427487 1957907427840 = true := by
  rw [slots]
  exact many_cert (L:=663) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=296) (n:=285) row473 row474)

set_option maxHeartbeats 6400000 in
lemma block475 : slots 19 83 1 [] 28518554397123 56844578988288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block476 : slots 19 83 1 [] 827038077516567 1648558054241280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block471 : slots 19 83 1 [(29,1,false)] 33910290603 65263580928 = true := by
  rw [slots]
  refine next_exp block472 ?_
  refine next_exp block475 ?_
  refine next_exp block476 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block477 : slots 19 83 1 [(29,1,false)] 779936683869 1503781677216 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block478 : slots 19 83 1 [(29,1,false)] 17938543728987 34589697891840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block479 : slots 19 83 1 [(29,1,false)] 412586505766701 795565770828192 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block470 : slots 19 83 1 [(23,1,false),(29,1,false)] 1474360461 2719315872 = true := by
  rw [slots]
  refine next_exp block471 ?_
  refine next_exp block477 ?_
  refine next_exp block478 ?_
  refine next_exp block479 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block480 : slots 19 83 1 [(23,1,false),(29,1,false)] 28012848759 51674138880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block481 : slots 19 83 1 [(23,1,false),(29,1,false)] 532244126421 981815776032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block482 : slots 19 83 1 [(23,1,false),(29,1,false)] 10112638401999 18654506881920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block483 : slots 19 83 1 [(23,1,false),(29,1,false)] 192140129637981 354435637893792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block452 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 4084101 7137312 = true := by
  rw [slots]
  refine next_exp block453 ?_
  refine next_exp block470 ?_
  refine next_exp block480 ?_
  refine next_exp block481 ?_
  refine next_exp block482 ?_
  refine next_exp block483 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block487 : slots 19 83 1 [] 362304683811 719446291200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block488 : slots 19 83 1 [] 10506835830519 20887923987840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block489 : slots 19 83 1 [] 304698239085051 605773777190400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block486 : slots 19 83 1 [(29,1,false)] 12493264959 23981543040 = true := by
  rw [slots]
  refine next_exp block487 ?_
  refine next_exp block488 ?_
  refine next_exp block489 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block490 : slots 19 83 1 [(29,1,false)] 287345094057 552574720880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block491 : slots 19 83 1 [(29,1,false)] 6608937163311 12710217811200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block492 : slots 19 83 1 [(29,1,false)] 152005554756153 292336008888560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block485 : slots 19 83 1 [(23,1,false),(29,1,false)] 543185433 999230960 = true := by
  rw [slots]
  refine next_exp block486 ?_
  refine next_exp block490 ?_
  refine next_exp block491 ?_
  refine next_exp block492 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block493 : slots 19 83 1 [(23,1,false),(29,1,false)] 10320523227 19035349788 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block494 : slots 19 83 1 [(23,1,false),(29,1,false)] 196089941313 361721607520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block495 : slots 19 83 1 [(23,1,false),(29,1,false)] 3725708884947 6872760504428 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block496 : slots 19 83 1 [(23,1,false),(29,1,false)] 70788468813993 130582499545680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block497 : slots 19 83 1 [(23,1,false),(29,1,false)] 1344980907465867 2481067541329468 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block484 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 28588707 49961548 = true := by
  rw [slots]
  refine next_exp block485 ?_
  refine next_exp block493 ?_
  refine next_exp block494 ?_
  refine next_exp block495 ?_
  refine next_exp block496 ?_
  refine next_exp block497 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block498 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 200120949 349731200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block499 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1400846643 2448118764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block500 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 9805926501 17136831712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block501 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 68641485507 119957822348 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block502 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 480490398549 839704756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block503 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 3363432789843 5877933297964 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block504 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 23544029528901 41145533086112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block505 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 164808206702307 288018731603148 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block506 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1153657446916149 2016131121222400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block266 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block267 ?_
  refine next_exp block345 ?_
  refine next_exp block414 ?_
  refine next_exp block452 ?_
  refine next_exp block484 ?_
  refine next_exp block498 ?_
  refine next_exp block499 ?_
  refine next_exp block500 ?_
  refine next_exp block501 ?_
  refine next_exp block502 ?_
  refine next_exp block503 ?_
  refine next_exp block504 ?_
  refine next_exp block505 ?_
  refine next_exp block506 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row512 : Tile (screen (nextPrime 19 0 452692233 897134400) 83 26 = true) := ⟨by decide +kernel⟩
lemma row512 : screen (nextPrime 19 0 452692233 897134400) 83 26 = true := tile_row512.h

set_option maxHeartbeats 6400000 in
def tile_row513 : Tile (screen (checkP 19 49343453397 98684784000) 111 30600 = true) := ⟨by decide +kernel⟩
lemma row513 : screen (checkP 19 49343453397 98684784000) 111 30600 = true := tile_row513.h

set_option maxHeartbeats 6400000 in
def tile_row514 : Tile (screen (checkP 19 49343453397 98684784000) 30711 30600 = true) := ⟨by decide +kernel⟩
lemma row514 : screen (checkP 19 49343453397 98684784000) 30711 30600 = true := tile_row514.h

set_option maxHeartbeats 6400000 in
def tile_row515 : Tile (screen (checkP 19 49343453397 98684784000) 61311 30600 = true) := ⟨by decide +kernel⟩
lemma row515 : screen (checkP 19 49343453397 98684784000) 61311 30600 = true := tile_row515.h

set_option maxHeartbeats 6400000 in
def tile_row516 : Tile (screen (checkP 19 49343453397 98684784000) 91911 1067 = true) := ⟨by decide +kernel⟩
lemma row516 : screen (checkP 19 49343453397 98684784000) 91911 1067 = true := tile_row516.h

set_option maxHeartbeats 6400000 in
lemma row517 : scan 19 0 111 49343453397 98684784000 = true := by
  exact pair_cert (L:=92977) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=61200) (n:=31667) (window_cat (m:=30600) (n:=30600) row513 row514) (window_cat (m:=30600) (n:=1067) row515 row516))

set_option maxHeartbeats 6400000 in
def tile_row518 : Tile (scan 19 0 111 5378436420273 10757538590400 = true) := ⟨by decide +kernel⟩
lemma row518 : scan 19 0 111 5378436420273 10757538590400 = true := tile_row518.h

set_option maxHeartbeats 6400000 in
def tile_row519 : Tile (scan 19 0 111 586249569809757 1172572603488000 = true) := ⟨by decide +kernel⟩
lemma row519 : scan 19 0 111 586249569809757 1172572603488000 = true := tile_row519.h

set_option maxHeartbeats 6400000 in
def tile_row520 : Tile (scan 19 0 111 63901203109263513 127810414677326400 = true) := ⟨by decide +kernel⟩
lemma row520 : scan 19 0 111 63901203109263513 127810414677326400 = true := tile_row520.h

set_option maxHeartbeats 6400000 in
lemma row521 : nextPrime 19 0 452692233 897134400 109 = true := by
  unfold nextPrime
  refine next_exp row517 ?_
  refine next_exp row518 ?_
  refine next_exp row519 ?_
  refine next_exp row520 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row522 : screen (nextPrime 19 0 452692233 897134400) 109 1 = true := by
  exact window_one row521

set_option maxHeartbeats 6400000 in
def tile_row523 : Tile (screen (nextPrime 19 0 452692233 897134400) 110 47 = true) := ⟨by decide +kernel⟩
lemma row523 : screen (nextPrime 19 0 452692233 897134400) 110 47 = true := tile_row523.h

set_option maxHeartbeats 6400000 in
def tile_row524 : Tile (screen (nextPrime 19 0 452692233 897134400) 157 173 = true) := ⟨by decide +kernel⟩
lemma row524 : screen (nextPrime 19 0 452692233 897134400) 157 173 = true := tile_row524.h

set_option maxHeartbeats 6400000 in
lemma block511 : slots 19 83 1 [] 452692233 897134400 = true := by
  rw [slots]
  exact many_cert (L:=329) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=27) (n:=220) (window_cat (m:=26) (n:=1) row512 row522) (window_cat (m:=47) (n:=173) row523 row524))

set_option maxHeartbeats 6400000 in
def tile_row526 : Tile (screen (nextPrime 19 0 13128074757 26046802080) 83 74 = true) := ⟨by decide +kernel⟩
lemma row526 : screen (nextPrime 19 0 13128074757 26046802080) 83 74 = true := tile_row526.h

set_option maxHeartbeats 6400000 in
def tile_row527 : Tile (screen (nextPrime 19 0 13128074757 26046802080) 157 220 = true) := ⟨by decide +kernel⟩
lemma row527 : screen (nextPrime 19 0 13128074757 26046802080) 157 220 = true := tile_row527.h

set_option maxHeartbeats 6400000 in
lemma block525 : slots 19 83 1 [] 13128074757 26046802080 = true := by
  rw [slots]
  exact many_cert (L:=376) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=74) (n:=220) row526 row527)

set_option maxHeartbeats 6400000 in
lemma block528 : slots 19 83 1 [] 380714167953 755387164800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block529 : slots 19 83 1 [] 11040710870637 21906257683680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block530 : slots 19 83 1 [] 320180615248473 635281502731200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block510 : slots 19 83 1 [(29,1,false)] 15610077 29904480 = true := by
  rw [slots]
  refine next_exp block511 ?_
  refine next_exp block525 ?_
  refine next_exp block528 ?_
  refine next_exp block529 ?_
  refine next_exp block530 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row533 : Tile (screen (nextPrime 19 0 10411921359 20671471800) 83 56 = true) := ⟨by decide +kernel⟩
lemma row533 : screen (nextPrime 19 0 10411921359 20671471800) 83 56 = true := tile_row533.h

set_option maxHeartbeats 6400000 in
def tile_row534 : Tile (screen (nextPrime 19 0 10411921359 20671471800) 139 40 = true) := ⟨by decide +kernel⟩
lemma row534 : screen (nextPrime 19 0 10411921359 20671471800) 139 40 = true := tile_row534.h

set_option maxHeartbeats 6400000 in
def tile_row535 : Tile (screen (nextPrime 19 0 10411921359 20671471800) 179 231 = true) := ⟨by decide +kernel⟩
lemma row535 : screen (nextPrime 19 0 10411921359 20671471800) 179 231 = true := tile_row535.h

set_option maxHeartbeats 6400000 in
lemma block532 : slots 19 83 1 [] 10411921359 20671471800 = true := by
  rw [slots]
  exact many_cert (L:=409) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=56) (n:=271) row533 (window_cat (m:=40) (n:=231) row534 row535))

set_option maxHeartbeats 6400000 in
def tile_row537 : Tile (screen (nextPrime 19 0 301945719411 600161731260) 83 210 = true) := ⟨by decide +kernel⟩
lemma row537 : screen (nextPrime 19 0 301945719411 600161731260) 83 210 = true := tile_row537.h

set_option maxHeartbeats 6400000 in
def tile_row538 : Tile (screen (nextPrime 19 0 301945719411 600161731260) 293 193 = true) := ⟨by decide +kernel⟩
lemma row538 : screen (nextPrime 19 0 301945719411 600161731260) 293 193 = true := tile_row538.h

set_option maxHeartbeats 6400000 in
lemma block536 : slots 19 83 1 [] 301945719411 600161731260 = true := by
  rw [slots]
  exact many_cert (L:=485) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=210) (n:=193) row537 row538)

set_option maxHeartbeats 6400000 in
lemma block539 : slots 19 83 1 [] 8756425862919 17405379255600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block540 : slots 19 83 1 [] 253936350024651 504756687461460 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block531 : slots 19 83 1 [(29,1,false)] 359031771 689049060 = true := by
  rw [slots]
  refine next_exp block532 ?_
  refine next_exp block536 ?_
  refine next_exp block539 ?_
  refine next_exp block540 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block542 : slots 19 83 1 [] 239474191257 475481232000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block543 : slots 19 83 1 [] 6944751546453 13804805102400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block544 : slots 19 83 1 [] 201397794847137 400355197344000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block541 : slots 19 83 1 [(29,1,false)] 8257730733 15849374400 = true := by
  rw [slots]
  refine next_exp block542 ?_
  refine next_exp block543 ?_
  refine next_exp block544 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block545 : slots 19 83 1 [(29,1,false)] 189927806859 364536857220 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block546 : slots 19 83 1 [(29,1,false)] 4368339557757 8384348962080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block547 : slots 19 83 1 [(29,1,false)] 100471809828411 192840027373860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block509 : slots 19 83 1 [(23,1,false),(29,1,false)] 678699 1246020 = true := by
  rw [slots]
  refine next_exp block510 ?_
  refine next_exp block531 ?_
  refine next_exp block541 ?_
  refine next_exp block545 ?_
  refine next_exp block546 ?_
  refine next_exp block547 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row551 : Tile (screen (nextPrime 19 0 8601152427 17090410320) 83 98 = true) := ⟨by decide +kernel⟩
lemma row551 : screen (nextPrime 19 0 8601152427 17090410320) 83 98 = true := tile_row551.h

set_option maxHeartbeats 6400000 in
def tile_row552 : Tile (screen (nextPrime 19 0 8601152427 17090410320) 181 112 = true) := ⟨by decide +kernel⟩
lemma row552 : screen (nextPrime 19 0 8601152427 17090410320) 181 112 = true := tile_row552.h

set_option maxHeartbeats 6400000 in
def tile_row553 : Tile (screen (nextPrime 19 0 8601152427 17090410320) 293 169 = true) := ⟨by decide +kernel⟩
lemma row553 : screen (nextPrime 19 0 8601152427 17090410320) 293 169 = true := tile_row553.h

set_option maxHeartbeats 6400000 in
lemma block550 : slots 19 83 1 [] 8601152427 17090410320 = true := by
  rw [slots]
  exact many_cert (L:=461) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=98) (n:=281) row551 (window_cat (m:=112) (n:=169) row552 row553))

set_option maxHeartbeats 6400000 in
def tile_row555 : Tile (screen (nextPrime 19 0 249433420383 496191579624) 83 200 = true) := ⟨by decide +kernel⟩
lemma row555 : screen (nextPrime 19 0 249433420383 496191579624) 83 200 = true := tile_row555.h

set_option maxHeartbeats 6400000 in
def tile_row556 : Tile (screen (nextPrime 19 0 249433420383 496191579624) 283 277 = true) := ⟨by decide +kernel⟩
lemma row556 : screen (nextPrime 19 0 249433420383 496191579624) 283 277 = true := tile_row556.h

set_option maxHeartbeats 6400000 in
lemma block554 : slots 19 83 1 [] 249433420383 496191579624 = true := by
  rw [slots]
  exact many_cert (L:=559) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=200) (n:=277) row555 row556)

set_option maxHeartbeats 6400000 in
lemma block557 : slots 19 83 1 [] 7233569191107 14390125489440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block558 : slots 19 83 1 [] 209773506542103 417314208874104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block549 : slots 19 83 1 [(29,1,false)] 296591463 569680344 = true := by
  rw [slots]
  refine next_exp block550 ?_
  refine next_exp block554 ?_
  refine next_exp block557 ?_
  refine next_exp block558 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row561 : Tile (screen (nextPrime 19 0 197826505821 393791537790) 83 200 = true) := ⟨by decide +kernel⟩
lemma row561 : screen (nextPrime 19 0 197826505821 393791537790) 83 200 = true := tile_row561.h

set_option maxHeartbeats 6400000 in
def tile_row562 : Tile (screen (nextPrime 19 0 197826505821 393791537790) 283 355 = true) := ⟨by decide +kernel⟩
lemma row562 : screen (nextPrime 19 0 197826505821 393791537790) 283 355 = true := tile_row562.h

set_option maxHeartbeats 6400000 in
lemma block560 : slots 19 83 1 [] 197826505821 393791537790 = true := by
  rw [slots]
  exact many_cert (L:=637) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=200) (n:=355) row561 row562)

set_option maxHeartbeats 6400000 in
lemma block563 : slots 19 83 1 [] 5736968668809 11433080980503 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block564 : slots 19 83 1 [] 166372091395461 331572474819180 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block559 : slots 19 83 1 [(29,1,false)] 6821603649 13126384593 = true := by
  rw [slots]
  refine next_exp block560 ?_
  refine next_exp block563 ?_
  refine next_exp block564 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block565 : slots 19 83 1 [(29,1,false)] 156896883927 301930582320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block566 : slots 19 83 1 [(29,1,false)] 3608628330321 6944427130041 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block567 : slots 19 83 1 [(29,1,false)] 82998451597383 159721847727624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block548 : slots 19 83 1 [(23,1,false),(29,1,false)] 12895281 23736681 = true := by
  rw [slots]
  refine next_exp block549 ?_
  refine next_exp block559 ?_
  refine next_exp block565 ?_
  refine next_exp block566 ?_
  refine next_exp block567 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row571 : Tile (screen (nextPrime 19 0 163421896113 324762652800) 83 156 = true) := ⟨by decide +kernel⟩
lemma row571 : screen (nextPrime 19 0 163421896113 324762652800) 83 156 = true := tile_row571.h

set_option maxHeartbeats 6400000 in
def tile_row572 : Tile (screen (nextPrime 19 0 163421896113 324762652800) 239 233 = true) := ⟨by decide +kernel⟩
lemma row572 : screen (nextPrime 19 0 163421896113 324762652800) 239 233 = true := tile_row572.h

set_option maxHeartbeats 6400000 in
lemma block570 : slots 19 83 1 [] 163421896113 324762652800 = true := by
  rw [slots]
  exact many_cert (L:=471) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=156) (n:=233) row571 row572)

set_option maxHeartbeats 6400000 in
lemma block573 : slots 19 83 1 [] 4739234987277 9428942352960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block574 : slots 19 83 1 [] 137437814631033 273450153657600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block569 : slots 19 83 1 [(29,1,false)] 5635237797 10825421760 = true := by
  rw [slots]
  refine next_exp block570 ?_
  refine next_exp block573 ?_
  refine next_exp block574 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block575 : slots 19 83 1 [(29,1,false)] 129610469331 249435759720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block576 : slots 19 83 1 [(29,1,false)] 2981040794613 5737473532800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block577 : slots 19 83 1 [(29,1,false)] 68563938276099 131962342313640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block578 : slots 19 83 1 [(29,1,false)] 1576970580350277 3035134324272960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block568 : slots 19 83 1 [(23,1,false),(29,1,false)] 245010339 451059240 = true := by
  rw [slots]
  refine next_exp block569 ?_
  refine next_exp block575 ?_
  refine next_exp block576 ?_
  refine next_exp block577 ?_
  refine next_exp block578 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block579 : slots 19 83 1 [(23,1,false),(29,1,false)] 4655196441 8570187861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block580 : slots 19 83 1 [(23,1,false),(29,1,false)] 88448732379 162833631660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block581 : slots 19 83 1 [(23,1,false),(29,1,false)] 1680525915201 3093839063841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block582 : slots 19 83 1 [(23,1,false),(29,1,false)] 31929992388819 58782942275280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block583 : slots 19 83 1 [(23,1,false),(29,1,false)] 606669855387561 1116875903292621 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block508 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 35721 62301 = true := by
  rw [slots]
  refine next_exp block509 ?_
  refine next_exp block548 ?_
  refine next_exp block568 ?_
  refine next_exp block579 ?_
  refine next_exp block580 ?_
  refine next_exp block581 ?_
  refine next_exp block582 ?_
  refine next_exp block583 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row588 : Tile (screen (nextPrime 19 0 3168845631 6295680000) 83 68 = true) := ⟨by decide +kernel⟩
lemma row588 : screen (nextPrime 19 0 3168845631 6295680000) 83 68 = true := tile_row588.h

set_option maxHeartbeats 6400000 in
def tile_row589 : Tile (screen (checkP 19 478495690281 956943360000) 153 30600 = true) := ⟨by decide +kernel⟩
lemma row589 : screen (checkP 19 478495690281 956943360000) 153 30600 = true := tile_row589.h

set_option maxHeartbeats 6400000 in
def tile_row590 : Tile (screen (checkP 19 478495690281 956943360000) 30753 9104 = true) := ⟨by decide +kernel⟩
lemma row590 : screen (checkP 19 478495690281 956943360000) 30753 9104 = true := tile_row590.h

set_option maxHeartbeats 6400000 in
lemma row591 : scan 19 0 153 478495690281 956943360000 = true := by
  exact pair_cert (L:=39856) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=9104) row589 row590)

set_option maxHeartbeats 6400000 in
def tile_row592 : Tile (scan 19 0 153 72252849232431 144504743040000 = true) := ⟨by decide +kernel⟩
lemma row592 : scan 19 0 153 72252849232431 144504743040000 = true := tile_row592.h

set_option maxHeartbeats 6400000 in
def tile_row593 : Tile (scan 19 0 153 10910180234097081 21820222494720000 = true) := ⟨by decide +kernel⟩
lemma row593 : scan 19 0 153 10910180234097081 21820222494720000 = true := tile_row593.h

set_option maxHeartbeats 6400000 in
lemma row594 : nextPrime 19 0 3168845631 6295680000 151 = true := by
  unfold nextPrime
  refine next_exp row591 ?_
  refine next_exp row592 ?_
  refine next_exp row593 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row595 : screen (nextPrime 19 0 3168845631 6295680000) 151 1 = true := by
  exact window_one row594

set_option maxHeartbeats 6400000 in
def tile_row596 : Tile (screen (nextPrime 19 0 3168845631 6295680000) 152 39 = true) := ⟨by decide +kernel⟩
lemma row596 : screen (nextPrime 19 0 3168845631 6295680000) 152 39 = true := tile_row596.h

set_option maxHeartbeats 6400000 in
def tile_row597 : Tile (screen (nextPrime 19 0 3168845631 6295680000) 191 158 = true) := ⟨by decide +kernel⟩
lemma row597 : screen (nextPrime 19 0 3168845631 6295680000) 191 158 = true := tile_row597.h

set_option maxHeartbeats 6400000 in
def tile_row598 : Tile (screen (nextPrime 19 0 3168845631 6295680000) 349 104 = true) := ⟨by decide +kernel⟩
lemma row598 : screen (nextPrime 19 0 3168845631 6295680000) 349 104 = true := tile_row598.h

set_option maxHeartbeats 6400000 in
lemma block587 : slots 19 83 1 [] 3168845631 6295680000 = true := by
  rw [slots]
  exact many_cert (L:=452) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=69) (n:=301) (window_cat (m:=68) (n:=1) row588 row595) (window_cat (m:=39) (n:=262) row596 (window_cat (m:=158) (n:=104) row597 row598)))

set_option maxHeartbeats 6400000 in
def tile_row600 : Tile (screen (nextPrime 19 0 91896523299 182784576000) 83 174 = true) := ⟨by decide +kernel⟩
lemma row600 : screen (nextPrime 19 0 91896523299 182784576000) 83 174 = true := tile_row600.h

set_option maxHeartbeats 6400000 in
def tile_row601 : Tile (screen (nextPrime 19 0 91896523299 182784576000) 257 290 = true) := ⟨by decide +kernel⟩
lemma row601 : screen (nextPrime 19 0 91896523299 182784576000) 257 290 = true := tile_row601.h

set_option maxHeartbeats 6400000 in
lemma block599 : slots 19 83 1 [] 91896523299 182784576000 = true := by
  rw [slots]
  exact many_cert (L:=546) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=174) (n:=290) row600 row601)

set_option maxHeartbeats 6400000 in
lemma block602 : slots 19 83 1 [] 2664999175671 5300962560000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block603 : slots 19 83 1 [] 77284976094459 153728124096000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block586 : slots 19 83 1 [(29,1,false)] 109270539 209856000 = true := by
  rw [slots]
  refine next_exp block587 ?_
  refine next_exp block599 ?_
  refine next_exp block602 ?_
  refine next_exp block603 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row606 : Tile (screen (nextPrime 19 0 72883449513 145062960000) 83 180 = true) := ⟨by decide +kernel⟩
lemma row606 : screen (nextPrime 19 0 72883449513 145062960000) 83 180 = true := tile_row606.h

set_option maxHeartbeats 6400000 in
def tile_row607 : Tile (screen (nextPrime 19 0 72883449513 145062960000) 263 359 = true) := ⟨by decide +kernel⟩
lemma row607 : screen (nextPrime 19 0 72883449513 145062960000) 263 359 = true := tile_row607.h

set_option maxHeartbeats 6400000 in
lemma block605 : slots 19 83 1 [] 72883449513 145062960000 = true := by
  rw [slots]
  exact many_cert (L:=621) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=180) (n:=359) row606 row607)

set_option maxHeartbeats 6400000 in
def tile_row609 : Tile (screen (nextPrime 19 0 2113620035877 4211661272000) 83 594 = true) := ⟨by decide +kernel⟩
lemma row609 : screen (nextPrime 19 0 2113620035877 4211661272000) 83 594 = true := tile_row609.h

set_option maxHeartbeats 6400000 in
def tile_row610 : Tile (screen (nextPrime 19 0 2113620035877 4211661272000) 677 138 = true) := ⟨by decide +kernel⟩
lemma row610 : screen (nextPrime 19 0 2113620035877 4211661272000) 677 138 = true := tile_row610.h

set_option maxHeartbeats 6400000 in
lemma block608 : slots 19 83 1 [] 2113620035877 4211661272000 = true := by
  rw [slots]
  exact many_cert (L:=814) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=594) (n:=138) row609 row610)

set_option maxHeartbeats 6400000 in
lemma block611 : slots 19 83 1 [] 61294981040433 122143012320000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block604 : slots 19 83 1 [(29,1,false)] 2513222397 4835432000 = true := by
  rw [slots]
  refine next_exp block605 ?_
  refine next_exp block608 ?_
  refine next_exp block611 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row614 : Tile (screen (nextPrime 19 0 1676319338799 3336710400000) 83 408 = true) := ⟨by decide +kernel⟩
lemma row614 : screen (nextPrime 19 0 1676319338799 3336710400000) 83 408 = true := tile_row614.h

set_option maxHeartbeats 6400000 in
def tile_row615 : Tile (screen (nextPrime 19 0 1676319338799 3336710400000) 491 141 = true) := ⟨by decide +kernel⟩
lemma row615 : screen (nextPrime 19 0 1676319338799 3336710400000) 491 141 = true := tile_row615.h

set_option maxHeartbeats 6400000 in
lemma block613 : slots 19 83 1 [] 1676319338799 3336710400000 = true := by
  rw [slots]
  exact many_cert (L:=631) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=408) (n:=141) row614 row615)

set_option maxHeartbeats 6400000 in
lemma block616 : slots 19 83 1 [] 48613260825171 96875825280000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block617 : slots 19 83 1 [] 1409784563929959 2809510156800000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block612 : slots 19 83 1 [(29,1,false)] 57804115131 111223680000 = true := by
  rw [slots]
  refine next_exp block613 ?_
  refine next_exp block616 ?_
  refine next_exp block617 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block618 : slots 19 83 1 [(29,1,false)] 1329494648013 2558153384000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block619 : slots 19 83 1 [(29,1,false)] 30578376904299 58837536576000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block620 : slots 19 83 1 [(29,1,false)] 703302668798877 1353263349992000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block585 : slots 19 83 1 [(23,1,false),(29,1,false)] 4750893 8744000 = true := by
  rw [slots]
  refine next_exp block586 ?_
  refine next_exp block604 ?_
  refine next_exp block612 ?_
  refine next_exp block618 ?_
  refine next_exp block619 ?_
  refine next_exp block620 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row624 : Tile (screen (nextPrime 19 0 60208066989 119932704000) 83 194 = true) := ⟨by decide +kernel⟩
lemma row624 : screen (nextPrime 19 0 60208066989 119932704000) 83 194 = true := tile_row624.h

set_option maxHeartbeats 6400000 in
def tile_row625 : Tile (screen (nextPrime 19 0 60208066989 119932704000) 277 106 = true) := ⟨by decide +kernel⟩
lemma row625 : screen (nextPrime 19 0 60208066989 119932704000) 277 106 = true := tile_row625.h

set_option maxHeartbeats 6400000 in
def tile_row626 : Tile (screen (nextPrime 19 0 60208066989 119932704000) 383 365 = true) := ⟨by decide +kernel⟩
lemma row626 : screen (nextPrime 19 0 60208066989 119932704000) 383 365 = true := tile_row626.h

set_option maxHeartbeats 6400000 in
lemma block623 : slots 19 83 1 [] 60208066989 119932704000 = true := by
  rw [slots]
  exact many_cert (L:=747) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=194) (n:=471) row624 (window_cat (m:=106) (n:=365) row625 row626))

set_option maxHeartbeats 6400000 in
lemma block627 : slots 19 83 1 [] 1746033942681 3482046172800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block628 : slots 19 83 1 [] 50634984337749 100983336768000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block629 : slots 19 83 1 [] 1468414545794721 2928520764028800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block622 : slots 19 83 1 [(29,1,false)] 2076140241 3997756800 = true := by
  rw [slots]
  refine next_exp block623 ?_
  refine next_exp block627 ?_
  refine next_exp block628 ?_
  refine next_exp block629 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block630 : slots 19 83 1 [(29,1,false)] 47751225543 92114979600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block631 : slots 19 83 1 [(29,1,false)] 1098278187489 2118811104000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block632 : slots 19 83 1 [(29,1,false)] 25260398312247 48732821965200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block633 : slots 19 83 1 [(29,1,false)] 580989161181681 1120855071772800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block621 : slots 19 83 1 [(23,1,false),(29,1,false)] 90266967 166573200 = true := by
  rw [slots]
  refine next_exp block622 ?_
  refine next_exp block630 ?_
  refine next_exp block631 ?_
  refine next_exp block632 ?_
  refine next_exp block633 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row637 : Tile (screen (nextPrime 19 0 1143953272791 2279036160000) 83 356 = true) := ⟨by decide +kernel⟩
lemma row637 : screen (nextPrime 19 0 1143953272791 2279036160000) 83 356 = true := tile_row637.h

set_option maxHeartbeats 6400000 in
def tile_row638 : Tile (screen (nextPrime 19 0 1143953272791 2279036160000) 439 335 = true) := ⟨by decide +kernel⟩
lemma row638 : screen (nextPrime 19 0 1143953272791 2279036160000) 439 335 = true := tile_row638.h

set_option maxHeartbeats 6400000 in
lemma block636 : slots 19 83 1 [] 1143953272791 2279036160000 = true := by
  rw [slots]
  exact many_cert (L:=773) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=356) (n:=335) row637 row638)

set_option maxHeartbeats 6400000 in
lemma block639 : slots 19 83 1 [] 33174644910939 66168016512000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block640 : slots 19 83 1 [] 962064702417231 1918948446720000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block635 : slots 19 83 1 [(29,1,false)] 39446664579 75967872000 = true := by
  rw [slots]
  refine next_exp block636 ?_
  refine next_exp block639 ?_
  refine next_exp block640 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block641 : slots 19 83 1 [(29,1,false)] 907273285317 1750426384000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block642 : slots 19 83 1 [(29,1,false)] 20867285562291 40262972160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block643 : slots 19 83 1 [(29,1,false)] 479947567932693 926051525008000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block634 : slots 19 83 1 [(23,1,false),(29,1,false)] 1715072373 3165328000 = true := by
  rw [slots]
  refine next_exp block635 ?_
  refine next_exp block641 ?_
  refine next_exp block642 ?_
  refine next_exp block643 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block644 : slots 19 83 1 [(23,1,false),(29,1,false)] 32586375087 60141669200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block645 : slots 19 83 1 [(23,1,false),(29,1,false)] 619141126653 1142692152000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block646 : slots 19 83 1 [(23,1,false),(29,1,false)] 11763681406407 21711151325200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block647 : slots 19 83 1 [(23,1,false),(29,1,false)] 223509946721733 412511875616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block584 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 250047 437200 = true := by
  rw [slots]
  refine next_exp block585 ?_
  refine next_exp block621 ?_
  refine next_exp block634 ?_
  refine next_exp block644 ?_
  refine next_exp block645 ?_
  refine next_exp block646 ?_
  refine next_exp block647 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row652 : Tile (screen (nextPrime 19 0 22181919417 44085499200) 83 114 = true) := ⟨by decide +kernel⟩
lemma row652 : screen (nextPrime 19 0 22181919417 44085499200) 83 114 = true := tile_row652.h

set_option maxHeartbeats 6400000 in
def tile_row653 : Tile (screen (nextPrime 19 0 22181919417 44085499200) 197 204 = true) := ⟨by decide +kernel⟩
lemma row653 : screen (nextPrime 19 0 22181919417 44085499200) 197 204 = true := tile_row653.h

set_option maxHeartbeats 6400000 in
def tile_row654 : Tile (screen (nextPrime 19 0 22181919417 44085499200) 401 78 = true) := ⟨by decide +kernel⟩
lemma row654 : screen (nextPrime 19 0 22181919417 44085499200) 401 78 = true := tile_row654.h

set_option maxHeartbeats 6400000 in
lemma block651 : slots 19 83 1 [] 22181919417 44085499200 = true := by
  rw [slots]
  exact many_cert (L:=478) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=114) (n:=282) row652 (window_cat (m:=204) (n:=78) row653 row654))

set_option maxHeartbeats 6400000 in
def tile_row656 : Tile (screen (nextPrime 19 0 643275663093 1279948993440) 83 300 = true) := ⟨by decide +kernel⟩
lemma row656 : screen (nextPrime 19 0 643275663093 1279948993440) 83 300 = true := tile_row656.h

set_option maxHeartbeats 6400000 in
def tile_row657 : Tile (screen (nextPrime 19 0 643275663093 1279948993440) 383 202 = true) := ⟨by decide +kernel⟩
lemma row657 : screen (nextPrime 19 0 643275663093 1279948993440) 383 202 = true := tile_row657.h

set_option maxHeartbeats 6400000 in
lemma block655 : slots 19 83 1 [] 643275663093 1279948993440 = true := by
  rw [slots]
  exact many_cert (L:=584) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=300) (n:=202) row656 row657)

set_option maxHeartbeats 6400000 in
lemma block658 : slots 19 83 1 [] 18654994229697 37119990326400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block659 : slots 19 83 1 [] 540994832661213 1076481188982240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block650 : slots 19 83 1 [(29,1,false)] 764893773 1469516640 = true := by
  rw [slots]
  refine next_exp block651 ?_
  refine next_exp block655 ?_
  refine next_exp block658 ?_
  refine next_exp block659 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row662 : Tile (screen (nextPrime 19 0 510184146591 1015803377400) 83 230 = true) := ⟨by decide +kernel⟩
lemma row662 : screen (nextPrime 19 0 510184146591 1015803377400) 83 230 = true := tile_row662.h

set_option maxHeartbeats 6400000 in
def tile_row663 : Tile (screen (nextPrime 19 0 510184146591 1015803377400) 313 358 = true) := ⟨by decide +kernel⟩
lemma row663 : screen (nextPrime 19 0 510184146591 1015803377400) 313 358 = true := tile_row663.h

set_option maxHeartbeats 6400000 in
lemma block661 : slots 19 83 1 [] 510184146591 1015803377400 = true := by
  rw [slots]
  exact many_cert (L:=670) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=230) (n:=358) row662 row663)

set_option maxHeartbeats 6400000 in
lemma block664 : slots 19 83 1 [] 14795340251139 29492158057180 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block665 : slots 19 83 1 [] 429064867283031 855306443770800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block660 : slots 19 83 1 [(29,1,false)] 17592556779 33860112580 = true := by
  rw [slots]
  refine next_exp block661 ?_
  refine next_exp block664 ?_
  refine next_exp block665 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block666 : slots 19 83 1 [(29,1,false)] 404628805917 778843819200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block667 : slots 19 83 1 [(29,1,false)] 9306462536091 17913469071460 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block668 : slots 19 83 1 [(29,1,false)] 214048638330093 412009849873440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block649 : slots 19 83 1 [(23,1,false),(29,1,false)] 33256251 61229860 = true := by
  rw [slots]
  refine next_exp block650 ?_
  refine next_exp block660 ?_
  refine next_exp block666 ?_
  refine next_exp block667 ?_
  refine next_exp block668 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row672 : Tile (screen (nextPrime 19 0 421456468923 839828759760) 83 300 = true) := ⟨by decide +kernel⟩
lemma row672 : screen (nextPrime 19 0 421456468923 839828759760) 83 300 = true := tile_row672.h

set_option maxHeartbeats 6400000 in
def tile_row673 : Tile (screen (nextPrime 19 0 421456468923 839828759760) 383 437 = true) := ⟨by decide +kernel⟩
lemma row673 : screen (nextPrime 19 0 421456468923 839828759760) 383 437 = true := tile_row673.h

set_option maxHeartbeats 6400000 in
lemma block671 : slots 19 83 1 [] 421456468923 839828759760 = true := by
  rw [slots]
  exact many_cert (L:=819) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=300) (n:=437) row672 row673)

set_option maxHeartbeats 6400000 in
lemma block674 : slots 19 83 1 [] 12222237598767 24383028325032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block675 : slots 19 83 1 [] 354444890364243 707135815717920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block670 : slots 19 83 1 [(29,1,false)] 14532981687 27994291992 = true := by
  rw [slots]
  refine next_exp block671 ?_
  refine next_exp block674 ?_
  refine next_exp block675 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block676 : slots 19 83 1 [(29,1,false)] 334258578801 645035144649 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block677 : slots 19 83 1 [(29,1,false)] 7687947312423 14836974755760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block678 : slots 19 83 1 [(29,1,false)] 176822788185729 341251585811313 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block669 : slots 19 83 1 [(23,1,false),(29,1,false)] 631868769 1166428833 = true := by
  rw [slots]
  refine next_exp block670 ?_
  refine next_exp block676 ?_
  refine next_exp block677 ?_
  refine next_exp block678 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block679 : slots 19 83 1 [(23,1,false),(29,1,false)] 12005506611 22165209320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block680 : slots 19 83 1 [(23,1,false),(29,1,false)] 228104625609 421142038573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block681 : slots 19 83 1 [(23,1,false),(29,1,false)] 4333987886571 8001701794380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block682 : slots 19 83 1 [(23,1,false),(29,1,false)] 82345769844849 152032337154713 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block683 : slots 19 83 1 [(23,1,false),(29,1,false)] 1564569627052131 2888614409001040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block648 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1750329 3061493 = true := by
  rw [slots]
  refine next_exp block649 ?_
  refine next_exp block669 ?_
  refine next_exp block679 ?_
  refine next_exp block680 ?_
  refine next_exp block681 ?_
  refine next_exp block682 ?_
  refine next_exp block683 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row688 : Tile (screen (nextPrime 19 0 155273435919 308614233600) 83 158 = true) := ⟨by decide +kernel⟩
lemma row688 : screen (nextPrime 19 0 155273435919 308614233600) 83 158 = true := tile_row688.h

set_option maxHeartbeats 6400000 in
def tile_row689 : Tile (screen (nextPrime 19 0 155273435919 308614233600) 241 242 = true) := ⟨by decide +kernel⟩
lemma row689 : screen (nextPrime 19 0 155273435919 308614233600) 241 242 = true := tile_row689.h

set_option maxHeartbeats 6400000 in
lemma block687 : slots 19 83 1 [] 155273435919 308614233600 = true := by
  rw [slots]
  exact many_cert (L:=482) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=158) (n:=242) row688 row689)

set_option maxHeartbeats 6400000 in
lemma block690 : slots 19 83 1 [] 4502929641651 8960099915520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block691 : slots 19 83 1 [] 130584959607879 259853184691200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block686 : slots 19 83 1 [(29,1,false)] 5354256411 10287141120 = true := by
  rw [slots]
  refine next_exp block687 ?_
  refine next_exp block690 ?_
  refine next_exp block691 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block692 : slots 19 83 1 [(29,1,false)] 123147897453 237032876640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block693 : slots 19 83 1 [(29,1,false)] 2832401641419 5452184793600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block694 : slots 19 83 1 [(29,1,false)] 65145237752637 125400678883680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block695 : slots 19 83 1 [(29,1,false)] 1498340468310651 2884216042955520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block685 : slots 19 83 1 [(23,1,false),(29,1,false)] 232793757 428630880 = true := by
  rw [slots]
  refine next_exp block686 ?_
  refine next_exp block692 ?_
  refine next_exp block693 ?_
  refine next_exp block694 ?_
  refine next_exp block695 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block696 : slots 19 83 1 [(23,1,false),(29,1,false)] 4423081383 8165418264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block697 : slots 19 83 1 [(23,1,false),(29,1,false)] 84038546277 155164378560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block698 : slots 19 83 1 [(23,1,false),(29,1,false)] 1596732379263 2948144624184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block699 : slots 19 83 1 [(23,1,false),(29,1,false)] 30337915205997 56014769291040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block700 : slots 19 83 1 [(23,1,false),(29,1,false)] 576420388913943 1064280637961304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block684 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 12252303 21431544 = true := by
  rw [slots]
  refine next_exp block685 ?_
  refine next_exp block696 ?_
  refine next_exp block697 ?_
  refine next_exp block698 ?_
  refine next_exp block699 ?_
  refine next_exp block700 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block703 : slots 19 83 1 [(29,1,false)] 37479794877 72010512480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block704 : slots 19 83 1 [(29,1,false)] 862035282171 1659242225060 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block705 : slots 19 83 1 [(29,1,false)] 19826811489933 38165571614400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block706 : slots 19 83 1 [(29,1,false)] 456016664268459 877811147569220 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block702 : slots 19 83 1 [(23,1,false),(29,1,false)] 1629556299 3000438020 = true := by
  rw [slots]
  refine next_exp block703 ?_
  refine next_exp block704 ?_
  refine next_exp block705 ?_
  refine next_exp block706 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block707 : slots 19 83 1 [(23,1,false),(29,1,false)] 30961569681 57158344281 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block708 : slots 19 83 1 [(23,1,false),(29,1,false)] 588269823939 1086158563240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block709 : slots 19 83 1 [(23,1,false),(29,1,false)] 11177126654841 20637162723461 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block710 : slots 19 83 1 [(23,1,false),(29,1,false)] 212365406441979 392106241767660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block701 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 85766121 150021901 = true := by
  rw [slots]
  refine next_exp block702 ?_
  refine next_exp block707 ?_
  refine next_exp block708 ?_
  refine next_exp block709 ?_
  refine next_exp block710 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block711 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block712 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block713 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block714 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block715 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block716 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 10090298369529 17649948062293 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block717 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 70632088586703 123549636437144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block718 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 494424620106921 864847455061101 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block507 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block508 ?_
  refine next_exp block584 ?_
  refine next_exp block648 ?_
  refine next_exp block684 ?_
  refine next_exp block701 ?_
  refine next_exp block711 ?_
  refine next_exp block712 ?_
  refine next_exp block713 ?_
  refine next_exp block714 ?_
  refine next_exp block715 ?_
  refine next_exp block716 ?_
  refine next_exp block717 ?_
  refine next_exp block718 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row724 : Tile (screen (nextPrime 19 0 1358076699 2692224000) 83 30 = true) := ⟨by decide +kernel⟩
lemma row724 : screen (nextPrime 19 0 1358076699 2692224000) 83 30 = true := tile_row724.h

set_option maxHeartbeats 6400000 in
def tile_row725 : Tile (screen (checkP 19 153462666987 306913536000) 115 30600 = true) := ⟨by decide +kernel⟩
lemma row725 : screen (checkP 19 153462666987 306913536000) 115 30600 = true := tile_row725.h

set_option maxHeartbeats 6400000 in
def tile_row726 : Tile (screen (checkP 19 153462666987 306913536000) 30715 21315 = true) := ⟨by decide +kernel⟩
lemma row726 : screen (checkP 19 153462666987 306913536000) 30715 21315 = true := tile_row726.h

set_option maxHeartbeats 6400000 in
lemma row727 : scan 19 0 115 153462666987 306913536000 = true := by
  exact pair_cert (L:=52029) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=21315) row725 row726)

set_option maxHeartbeats 6400000 in
def tile_row728 : Tile (scan 19 0 115 17341281369531 34683921792000 = true) := ⟨by decide +kernel⟩
lemma row728 : scan 19 0 115 17341281369531 34683921792000 = true := tile_row728.h

set_option maxHeartbeats 6400000 in
def tile_row729 : Tile (scan 19 0 115 1959564794757003 3919285854720000 = true) := ⟨by decide +kernel⟩
lemma row729 : scan 19 0 115 1959564794757003 3919285854720000 = true := tile_row729.h

set_option maxHeartbeats 6400000 in
lemma row730 : nextPrime 19 0 1358076699 2692224000 113 = true := by
  unfold nextPrime
  refine next_exp row727 ?_
  refine next_exp row728 ?_
  refine next_exp row729 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row731 : screen (nextPrime 19 0 1358076699 2692224000) 113 1 = true := by
  exact window_one row730

set_option maxHeartbeats 6400000 in
def tile_row732 : Tile (screen (nextPrime 19 0 1358076699 2692224000) 114 113 = true) := ⟨by decide +kernel⟩
lemma row732 : screen (nextPrime 19 0 1358076699 2692224000) 114 113 = true := tile_row732.h

set_option maxHeartbeats 6400000 in
def tile_row733 : Tile (screen (nextPrime 19 0 1358076699 2692224000) 227 114 = true) := ⟨by decide +kernel⟩
lemma row733 : screen (nextPrime 19 0 1358076699 2692224000) 227 114 = true := tile_row733.h

set_option maxHeartbeats 6400000 in
lemma block723 : slots 19 83 1 [] 1358076699 2692224000 = true := by
  rw [slots]
  exact many_cert (L:=340) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=31) (n:=227) (window_cat (m:=30) (n:=1) row724 row731) (window_cat (m:=113) (n:=114) row732 row733))

set_option maxHeartbeats 6400000 in
def tile_row735 : Tile (screen (nextPrime 19 0 39384224271 78164236800) 83 90 = true) := ⟨by decide +kernel⟩
lemma row735 : screen (nextPrime 19 0 39384224271 78164236800) 83 90 = true := tile_row735.h

set_option maxHeartbeats 6400000 in
def tile_row736 : Tile (screen (nextPrime 19 0 39384224271 78164236800) 173 219 = true) := ⟨by decide +kernel⟩
lemma row736 : screen (nextPrime 19 0 39384224271 78164236800) 173 219 = true := tile_row736.h

set_option maxHeartbeats 6400000 in
lemma block734 : slots 19 83 1 [] 39384224271 78164236800 = true := by
  rw [slots]
  exact many_cert (L:=391) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=90) (n:=219) row735 row736)

set_option maxHeartbeats 6400000 in
lemma block737 : slots 19 83 1 [] 1142142503859 2266852608000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block738 : slots 19 83 1 [] 33122132611911 65738815372800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block739 : slots 19 83 1 [] 960541845745419 1906425735552000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block722 : slots 19 83 1 [(29,1,false)] 46830231 89740800 = true := by
  rw [slots]
  refine next_exp block723 ?_
  refine next_exp block734 ?_
  refine next_exp block737 ?_
  refine next_exp block738 ?_
  refine next_exp block739 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row742 : Tile (screen (nextPrime 19 0 31235764077 62033328000) 83 140 = true) := ⟨by decide +kernel⟩
lemma row742 : screen (nextPrime 19 0 31235764077 62033328000) 83 140 = true := tile_row742.h

set_option maxHeartbeats 6400000 in
def tile_row743 : Tile (screen (nextPrime 19 0 31235764077 62033328000) 223 205 = true) := ⟨by decide +kernel⟩
lemma row743 : screen (nextPrime 19 0 31235764077 62033328000) 223 205 = true := tile_row743.h

set_option maxHeartbeats 6400000 in
lemma block741 : slots 19 83 1 [] 31235764077 62033328000 = true := by
  rw [slots]
  exact many_cert (L:=427) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=140) (n:=205) row742 row743)

set_option maxHeartbeats 6400000 in
lemma block744 : slots 19 83 1 [] 905837158233 1801034289600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block745 : slots 19 83 1 [] 26269277588757 52232062176000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block746 : slots 19 83 1 [] 761809050073953 1514731870881600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block740 : slots 19 83 1 [(29,1,false)] 1077095313 2067777600 = true := by
  rw [slots]
  refine next_exp block741 ?_
  refine next_exp block744 ?_
  refine next_exp block745 ?_
  refine next_exp block746 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block747 : slots 19 83 1 [(29,1,false)] 24773192199 47562624000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block748 : slots 19 83 1 [(29,1,false)] 569783420577 1093944091200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block749 : slots 19 83 1 [(29,1,false)] 13105018673271 25160717836800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block750 : slots 19 83 1 [(29,1,false)] 301415429485233 578696513985600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block721 : slots 19 83 1 [(23,1,false),(29,1,false)] 2036097 3739200 = true := by
  rw [slots]
  refine next_exp block722 ?_
  refine next_exp block740 ?_
  refine next_exp block747 ?_
  refine next_exp block748 ?_
  refine next_exp block749 ?_
  refine next_exp block750 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row754 : Tile (screen (nextPrime 19 0 25803457281 51286867200) 83 98 = true) := ⟨by decide +kernel⟩
lemma row754 : screen (nextPrime 19 0 25803457281 51286867200) 83 98 = true := tile_row754.h

set_option maxHeartbeats 6400000 in
def tile_row755 : Tile (screen (nextPrime 19 0 25803457281 51286867200) 181 130 = true) := ⟨by decide +kernel⟩
lemma row755 : screen (nextPrime 19 0 25803457281 51286867200) 181 130 = true := tile_row755.h

set_option maxHeartbeats 6400000 in
def tile_row756 : Tile (screen (nextPrime 19 0 25803457281 51286867200) 311 173 = true) := ⟨by decide +kernel⟩
lemma row756 : screen (nextPrime 19 0 25803457281 51286867200) 311 173 = true := tile_row756.h

set_option maxHeartbeats 6400000 in
lemma block753 : slots 19 83 1 [] 25803457281 51286867200 = true := by
  rw [slots]
  exact many_cert (L:=483) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=98) (n:=303) row754 (window_cat (m:=130) (n:=173) row755 row756))

set_option maxHeartbeats 6400000 in
def tile_row758 : Tile (screen (nextPrime 19 0 748300261149 1489028711040) 83 296 = true) := ⟨by decide +kernel⟩
lemma row758 : screen (nextPrime 19 0 748300261149 1489028711040) 83 296 = true := tile_row758.h

set_option maxHeartbeats 6400000 in
def tile_row759 : Tile (screen (nextPrime 19 0 748300261149 1489028711040) 379 214 = true) := ⟨by decide +kernel⟩
lemma row759 : screen (nextPrime 19 0 748300261149 1489028711040) 379 214 = true := tile_row759.h

set_option maxHeartbeats 6400000 in
lemma block757 : slots 19 83 1 [] 748300261149 1489028711040 = true := by
  rw [slots]
  exact many_cert (L:=592) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=296) (n:=214) row758 row759)

set_option maxHeartbeats 6400000 in
lemma block760 : slots 19 83 1 [] 21700707573321 43183542182400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block761 : slots 19 83 1 [] 629320519626309 1252324432851840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block752 : slots 19 83 1 [(29,1,false)] 889774389 1709562240 = true := by
  rw [slots]
  refine next_exp block753 ?_
  refine next_exp block757 ?_
  refine next_exp block760 ?_
  refine next_exp block761 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row764 : Tile (screen (nextPrime 19 0 593479517463 1181734898400) 83 254 = true) := ⟨by decide +kernel⟩
lemma row764 : screen (nextPrime 19 0 593479517463 1181734898400) 83 254 = true := tile_row764.h

set_option maxHeartbeats 6400000 in
def tile_row765 : Tile (screen (nextPrime 19 0 593479517463 1181734898400) 337 345 = true) := ⟨by decide +kernel⟩
lemma row765 : screen (nextPrime 19 0 593479517463 1181734898400) 337 345 = true := tile_row765.h

set_option maxHeartbeats 6400000 in
lemma block763 : slots 19 83 1 [] 593479517463 1181734898400 = true := by
  rw [slots]
  exact many_cert (L:=681) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=254) (n:=345) row764 row765)

set_option maxHeartbeats 6400000 in
lemma block766 : slots 19 83 1 [] 17210906006427 34309703216880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block767 : slots 19 83 1 [] 499116274186383 995020784452800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block762 : slots 19 83 1 [(29,1,false)] 20464810947 39391163280 = true := by
  rw [slots]
  refine next_exp block763 ?_
  refine next_exp block766 ?_
  refine next_exp block767 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block768 : slots 19 83 1 [(29,1,false)] 470690651781 906067987200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block769 : slots 19 83 1 [(29,1,false)] 10825884990963 20839634937360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block770 : slots 19 83 1 [(29,1,false)] 248995354792149 479311674791040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block751 : slots 19 83 1 [(23,1,false),(29,1,false)] 38685843 71231760 = true := by
  rw [slots]
  refine next_exp block752 ?_
  refine next_exp block762 ?_
  refine next_exp block768 ?_
  refine next_exp block769 ?_
  refine next_exp block770 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row774 : Tile (screen (nextPrime 19 0 490265688339 974585088000) 83 318 = true) := ⟨by decide +kernel⟩
lemma row774 : screen (nextPrime 19 0 490265688339 974585088000) 83 318 = true := tile_row774.h

set_option maxHeartbeats 6400000 in
def tile_row775 : Tile (screen (nextPrime 19 0 490265688339 974585088000) 401 94 = true) := ⟨by decide +kernel⟩
lemma row775 : screen (nextPrime 19 0 490265688339 974585088000) 401 94 = true := tile_row775.h

set_option maxHeartbeats 6400000 in
lemma block773 : slots 19 83 1 [] 490265688339 974585088000 = true := by
  rw [slots]
  exact many_cert (L:=494) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=318) (n:=94) row774 row775)

set_option maxHeartbeats 6400000 in
lemma block776 : slots 19 83 1 [] 14217704961831 28295453721600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block777 : slots 19 83 1 [] 412313443893099 820600644096000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block772 : slots 19 83 1 [(29,1,false)] 16905713391 32486169600 = true := by
  rw [slots]
  refine next_exp block773 ?_
  refine next_exp block776 ?_
  refine next_exp block777 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block778 : slots 19 83 1 [(29,1,false)] 388831407993 748535491200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block779 : slots 19 83 1 [(29,1,false)] 8943122383839 17217669888000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block780 : slots 19 83 1 [(29,1,false)] 205691814828297 396007761014400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block771 : slots 19 83 1 [(23,1,false),(29,1,false)] 735031017 1353590400 = true := by
  rw [slots]
  refine next_exp block772 ?_
  refine next_exp block778 ?_
  refine next_exp block779 ?_
  refine next_exp block780 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block781 : slots 19 83 1 [(23,1,false),(29,1,false)] 13965589323 25718404560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block782 : slots 19 83 1 [(23,1,false),(29,1,false)] 265346197137 488649873600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block783 : slots 19 83 1 [(23,1,false),(29,1,false)] 5041577745603 9284347785360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block784 : slots 19 83 1 [(23,1,false),(29,1,false)] 95789977166457 176402608108800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block720 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 107163 186960 = true := by
  rw [slots]
  refine next_exp block721 ?_
  refine next_exp block751 ?_
  refine next_exp block771 ?_
  refine next_exp block781 ?_
  refine next_exp block782 ?_
  refine next_exp block783 ?_
  refine next_exp block784 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row789 : Tile (screen (nextPrime 19 0 9506536893 18892800000) 83 110 = true) := ⟨by decide +kernel⟩
lemma row789 : screen (nextPrime 19 0 9506536893 18892800000) 83 110 = true := tile_row789.h

set_option maxHeartbeats 6400000 in
def tile_row790 : Tile (screen (nextPrime 19 0 9506536893 18892800000) 193 138 = true) := ⟨by decide +kernel⟩
lemma row790 : screen (nextPrime 19 0 9506536893 18892800000) 193 138 = true := tile_row790.h

set_option maxHeartbeats 6400000 in
def tile_row791 : Tile (screen (nextPrime 19 0 9506536893 18892800000) 331 144 = true) := ⟨by decide +kernel⟩
lemma row791 : screen (nextPrime 19 0 9506536893 18892800000) 331 144 = true := tile_row791.h

set_option maxHeartbeats 6400000 in
lemma block788 : slots 19 83 1 [] 9506536893 18892800000 = true := by
  rw [slots]
  exact many_cert (L:=474) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=110) (n:=282) row789 (window_cat (m:=138) (n:=144) row790 row791))

set_option maxHeartbeats 6400000 in
def tile_row793 : Tile (screen (nextPrime 19 0 275689569897 548520960000) 83 210 = true) := ⟨by decide +kernel⟩
lemma row793 : screen (nextPrime 19 0 275689569897 548520960000) 83 210 = true := tile_row793.h

set_option maxHeartbeats 6400000 in
def tile_row794 : Tile (screen (nextPrime 19 0 275689569897 548520960000) 293 286 = true) := ⟨by decide +kernel⟩
lemma row794 : screen (nextPrime 19 0 275689569897 548520960000) 293 286 = true := tile_row794.h

set_option maxHeartbeats 6400000 in
lemma block792 : slots 19 83 1 [] 275689569897 548520960000 = true := by
  rw [slots]
  exact many_cert (L:=578) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=210) (n:=286) row793 row794)

set_option maxHeartbeats 6400000 in
lemma block795 : slots 19 83 1 [] 7994997527013 15907737600000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block796 : slots 19 83 1 [] 231854928283377 461325020160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block787 : slots 19 83 1 [(29,1,false)] 327811617 629760000 = true := by
  rw [slots]
  refine next_exp block788 ?_
  refine next_exp block792 ?_
  refine next_exp block795 ?_
  refine next_exp block796 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row799 : Tile (screen (nextPrime 19 0 218650348539 435321600000) 83 188 = true) := ⟨by decide +kernel⟩
lemma row799 : screen (nextPrime 19 0 218650348539 435321600000) 83 188 = true := tile_row799.h

set_option maxHeartbeats 6400000 in
def tile_row800 : Tile (screen (nextPrime 19 0 218650348539 435321600000) 271 392 = true) := ⟨by decide +kernel⟩
lemma row800 : screen (nextPrime 19 0 218650348539 435321600000) 271 392 = true := tile_row800.h

set_option maxHeartbeats 6400000 in
lemma block798 : slots 19 83 1 [] 218650348539 435321600000 = true := by
  rw [slots]
  exact many_cert (L:=662) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=188) (n:=392) row799 row800)

set_option maxHeartbeats 6400000 in
lemma block801 : slots 19 83 1 [] 6340860107631 12638837120000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block802 : slots 19 83 1 [] 183884943121299 366540787200000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block797 : slots 19 83 1 [(29,1,false)] 7539667191 14510720000 = true := by
  rw [slots]
  refine next_exp block798 ?_
  refine next_exp block801 ?_
  refine next_exp block802 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block803 : slots 19 83 1 [(29,1,false)] 173412345393 333772800000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block804 : slots 19 83 1 [(29,1,false)] 3988483944039 7676800640000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block805 : slots 19 83 1 [(29,1,false)] 91735130712897 176566440960000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block786 : slots 19 83 1 [(23,1,false),(29,1,false)] 14252679 26240000 = true := by
  rw [slots]
  refine next_exp block787 ?_
  refine next_exp block797 ?_
  refine next_exp block803 ?_
  refine next_exp block804 ?_
  refine next_exp block805 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row809 : Tile (screen (nextPrime 19 0 180624200967 359907840000) 83 234 = true) := ⟨by decide +kernel⟩
lemma row809 : screen (nextPrime 19 0 180624200967 359907840000) 83 234 = true := tile_row809.h

set_option maxHeartbeats 6400000 in
def tile_row810 : Tile (screen (nextPrime 19 0 180624200967 359907840000) 317 170 = true) := ⟨by decide +kernel⟩
lemma row810 : screen (nextPrime 19 0 180624200967 359907840000) 317 170 = true := tile_row810.h

set_option maxHeartbeats 6400000 in
def tile_row811 : Tile (screen (nextPrime 19 0 180624200967 359907840000) 487 322 = true) := ⟨by decide +kernel⟩
lemma row811 : screen (nextPrime 19 0 180624200967 359907840000) 487 322 = true := tile_row811.h

set_option maxHeartbeats 6400000 in
lemma block808 : slots 19 83 1 [] 180624200967 359907840000 = true := by
  rw [slots]
  exact many_cert (L:=808) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=234) (n:=492) row809 (window_cat (m:=170) (n:=322) row810 row811))

set_option maxHeartbeats 6400000 in
lemma block812 : slots 19 83 1 [] 5238101828043 10449324288000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block813 : slots 19 83 1 [] 151904953013247 303042401280000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block807 : slots 19 83 1 [(29,1,false)] 6228420723 11996928000 = true := by
  rw [slots]
  refine next_exp block808 ?_
  refine next_exp block812 ?_
  refine next_exp block813 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block814 : slots 19 83 1 [(29,1,false)] 143253676629 276429216000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block815 : slots 19 83 1 [(29,1,false)] 3294834562467 6358371840000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block816 : slots 19 83 1 [(29,1,false)] 75781194936741 146243052192000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block817 : slots 19 83 1 [(29,1,false)] 1742967483545043 3363590700288000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block806 : slots 19 83 1 [(23,1,false),(29,1,false)] 270800901 499872000 = true := by
  rw [slots]
  refine next_exp block807 ?_
  refine next_exp block814 ?_
  refine next_exp block815 ?_
  refine next_exp block816 ?_
  refine next_exp block817 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block818 : slots 19 83 1 [(23,1,false),(29,1,false)] 5145217119 9498880000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block819 : slots 19 83 1 [(23,1,false),(29,1,false)] 97759125261 180480032000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block820 : slots 19 83 1 [(23,1,false),(29,1,false)] 1857423379959 3429121920000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block821 : slots 19 83 1 [(23,1,false),(29,1,false)] 35291044219221 65153317792000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block822 : slots 19 83 1 [(23,1,false),(29,1,false)] 670529840165199 1237913039360000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block785 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 750141 1312000 = true := by
  rw [slots]
  refine next_exp block786 ?_
  refine next_exp block806 ?_
  refine next_exp block818 ?_
  refine next_exp block819 ?_
  refine next_exp block820 ?_
  refine next_exp block821 ?_
  refine next_exp block822 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row827 : Tile (screen (nextPrime 19 0 66545758251 132296832000) 83 116 = true) := ⟨by decide +kernel⟩
lemma row827 : screen (nextPrime 19 0 66545758251 132296832000) 83 116 = true := tile_row827.h

set_option maxHeartbeats 6400000 in
def tile_row828 : Tile (screen (nextPrime 19 0 66545758251 132296832000) 199 304 = true) := ⟨by decide +kernel⟩
lemma row828 : screen (nextPrime 19 0 66545758251 132296832000) 199 304 = true := tile_row828.h

set_option maxHeartbeats 6400000 in
lemma block826 : slots 19 83 1 [] 66545758251 132296832000 = true := by
  rw [slots]
  exact many_cert (L:=502) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=116) (n:=304) row827 row828)

set_option maxHeartbeats 6400000 in
def tile_row830 : Tile (screen (nextPrime 19 0 1929826989279 3841018022400) 83 530 = true) := ⟨by decide +kernel⟩
lemma row830 : screen (nextPrime 19 0 1929826989279 3841018022400) 83 530 = true := tile_row830.h

set_option maxHeartbeats 6400000 in
def tile_row831 : Tile (screen (nextPrime 19 0 1929826989279 3841018022400) 613 9 = true) := ⟨by decide +kernel⟩
lemma row831 : screen (nextPrime 19 0 1929826989279 3841018022400) 613 9 = true := tile_row831.h

set_option maxHeartbeats 6400000 in
lemma block829 : slots 19 83 1 [] 1929826989279 3841018022400 = true := by
  rw [slots]
  exact many_cert (L:=621) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=530) (n:=9) row830 row831)

set_option maxHeartbeats 6400000 in
lemma block832 : slots 19 83 1 [] 55964982689091 111393932544000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block833 : slots 19 83 1 [] 1622984497983639 3230428453670400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block825 : slots 19 83 1 [(29,1,false)] 2294681319 4409894400 = true := by
  rw [slots]
  refine next_exp block826 ?_
  refine next_exp block829 ?_
  refine next_exp block832 ?_
  refine next_exp block833 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row836 : Tile (screen (nextPrime 19 0 1530552439773 3048339504000) 83 380 = true) := ⟨by decide +kernel⟩
lemma row836 : screen (nextPrime 19 0 1530552439773 3048339504000) 83 380 = true := tile_row836.h

set_option maxHeartbeats 6400000 in
def tile_row837 : Tile (screen (nextPrime 19 0 1530552439773 3048339504000) 463 257 = true) := ⟨by decide +kernel⟩
lemma row837 : screen (nextPrime 19 0 1530552439773 3048339504000) 463 257 = true := tile_row837.h

set_option maxHeartbeats 6400000 in
lemma block835 : slots 19 83 1 [] 1530552439773 3048339504000 = true := by
  rw [slots]
  exact many_cert (L:=719) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=380) (n:=257) row836 row837)

set_option maxHeartbeats 6400000 in
lemma block838 : slots 19 83 1 [] 44386020753417 88503456932800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block839 : slots 19 83 1 [] 1287194601849093 2566701862368000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block834 : slots 19 83 1 [(29,1,false)] 52777670337 101611316800 = true := by
  rw [slots]
  refine next_exp block835 ?_
  refine next_exp block838 ?_
  refine next_exp block839 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block840 : slots 19 83 1 [(29,1,false)] 1213886417751 2337244032000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block841 : slots 19 83 1 [(29,1,false)] 27919387608273 53756796481600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block842 : slots 19 83 1 [(29,1,false)] 642145914990279 1236406502822400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block824 : slots 19 83 1 [(23,1,false),(29,1,false)] 99768753 183745600 = true := by
  rw [slots]
  refine next_exp block825 ?_
  refine next_exp block834 ?_
  refine next_exp block840 ?_
  refine next_exp block841 ?_
  refine next_exp block842 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row846 : Tile (screen (nextPrime 19 0 1264369406769 2520254649600) 83 464 = true) := ⟨by decide +kernel⟩
lemma row846 : screen (nextPrime 19 0 1264369406769 2520254649600) 83 464 = true := tile_row846.h

set_option maxHeartbeats 6400000 in
def tile_row847 : Tile (screen (nextPrime 19 0 1264369406769 2520254649600) 547 348 = true) := ⟨by decide +kernel⟩
lemma row847 : screen (nextPrime 19 0 1264369406769 2520254649600) 547 348 = true := tile_row847.h

set_option maxHeartbeats 6400000 in
lemma block845 : slots 19 83 1 [] 1264369406769 2520254649600 = true := by
  rw [slots]
  exact many_cert (L:=894) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=464) (n:=348) row846 row847)

set_option maxHeartbeats 6400000 in
lemma block848 : slots 19 83 1 [] 36666712796301 73171393326720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block849 : slots 19 83 1 [] 1063334671092729 2122054414963200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block844 : slots 19 83 1 [(29,1,false)] 43598945061 84008488320 = true := by
  rw [slots]
  refine next_exp block845 ?_
  refine next_exp block848 ?_
  refine next_exp block849 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block850 : slots 19 83 1 [(29,1,false)] 1002775736403 1935695585040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block851 : slots 19 83 1 [(29,1,false)] 23063841937269 44524498809600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block852 : slots 19 83 1 [(29,1,false)] 530468364557187 1024066972974480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block843 : slots 19 83 1 [(23,1,false),(29,1,false)] 1895606307 3500353680 = true := by
  rw [slots]
  refine next_exp block844 ?_
  refine next_exp block850 ?_
  refine next_exp block851 ?_
  refine next_exp block852 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block853 : slots 19 83 1 [(23,1,false),(29,1,false)] 36016519833 66515907200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block854 : slots 19 83 1 [(23,1,false),(29,1,false)] 684313876827 1263811424080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block855 : slots 19 83 1 [(23,1,false),(29,1,false)] 13001963659713 24012426244800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block856 : slots 19 83 1 [(23,1,false),(29,1,false)] 247037309534547 456236107838480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block823 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 5250987 9187280 = true := by
  rw [slots]
  refine next_exp block824 ?_
  refine next_exp block843 ?_
  refine next_exp block853 ?_
  refine next_exp block854 ?_
  refine next_exp block855 ?_
  refine next_exp block856 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row861 : Tile (screen (nextPrime 19 0 465820307757 926125056000) 83 318 = true) := ⟨by decide +kernel⟩
lemma row861 : screen (nextPrime 19 0 465820307757 926125056000) 83 318 = true := tile_row861.h

set_option maxHeartbeats 6400000 in
def tile_row862 : Tile (screen (nextPrime 19 0 465820307757 926125056000) 401 106 = true) := ⟨by decide +kernel⟩
lemma row862 : screen (nextPrime 19 0 465820307757 926125056000) 401 106 = true := tile_row862.h

set_option maxHeartbeats 6400000 in
lemma block860 : slots 19 83 1 [] 465820307757 926125056000 = true := by
  rw [slots]
  exact many_cert (L:=506) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=318) (n:=106) row861 row862)

set_option maxHeartbeats 6400000 in
lemma block863 : slots 19 83 1 [] 13508788924953 26888497459200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block864 : slots 19 83 1 [] 391754878823637 779797297152000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block859 : slots 19 83 1 [(29,1,false)] 16062769233 30870835200 = true := by
  rw [slots]
  refine next_exp block860 ?_
  refine next_exp block863 ?_
  refine next_exp block864 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block865 : slots 19 83 1 [(29,1,false)] 369443692359 711315494400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block866 : slots 19 83 1 [(29,1,false)] 8497204924257 16361542656000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block867 : slots 19 83 1 [(29,1,false)] 195435713257911 376316767372800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block858 : slots 19 83 1 [(23,1,false),(29,1,false)] 698381271 1286284800 = true := by
  rw [slots]
  refine next_exp block859 ?_
  refine next_exp block865 ?_
  refine next_exp block866 ?_
  refine next_exp block867 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block868 : slots 19 83 1 [(23,1,false),(29,1,false)] 13269244149 24503725440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block869 : slots 19 83 1 [(23,1,false),(29,1,false)] 252115638831 465635097600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block870 : slots 19 83 1 [(23,1,false),(29,1,false)] 4790197137789 8847131168640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block871 : slots 19 83 1 [(23,1,false),(29,1,false)] 91013745617991 168095556518400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block872 : slots 19 83 1 [(23,1,false),(29,1,false)] 1729261166741829 3193815638163840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block857 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 36756909 64314240 = true := by
  rw [slots]
  refine next_exp block858 ?_
  refine next_exp block868 ?_
  refine next_exp block869 ?_
  refine next_exp block870 ?_
  refine next_exp block871 ?_
  refine next_exp block872 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block873 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 257298363 450202960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block874 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1801088541 3151424000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block875 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 12607619787 22059971280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block876 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 88253338509 154419802240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block877 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 617773369563 1080938618960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block878 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 4324413586941 7566570336000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block879 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 30270895108587 52965992355280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block880 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 211896265760109 370761946490240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block881 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1483273860320763 2595333625434960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block719 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 2187 3280 = true := by
  rw [slots]
  refine next_exp block720 ?_
  refine next_exp block785 ?_
  refine next_exp block823 ?_
  refine next_exp block857 ?_
  refine next_exp block873 ?_
  refine next_exp block874 ?_
  refine next_exp block875 ?_
  refine next_exp block876 ?_
  refine next_exp block877 ?_
  refine next_exp block878 ?_
  refine next_exp block879 ?_
  refine next_exp block880 ?_
  refine next_exp block881 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row887 : Tile (screen (nextPrime 19 0 4074230097 8077492800) 83 158 = true) := ⟨by decide +kernel⟩
lemma row887 : screen (nextPrime 19 0 4074230097 8077492800) 83 158 = true := tile_row887.h

set_option maxHeartbeats 6400000 in
def tile_row888 : Tile (screen (nextPrime 19 0 4074230097 8077492800) 241 104 = true) := ⟨by decide +kernel⟩
lemma row888 : screen (nextPrime 19 0 4074230097 8077492800) 241 104 = true := tile_row888.h

set_option maxHeartbeats 6400000 in
lemma block886 : slots 19 83 1 [] 4074230097 8077492800 = true := by
  rw [slots]
  exact many_cert (L:=344) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=158) (n:=104) row887 row888)

set_option maxHeartbeats 6400000 in
def tile_row890 : Tile (screen (nextPrime 19 0 118152672813 234516540960) 83 210 = true) := ⟨by decide +kernel⟩
lemma row890 : screen (nextPrime 19 0 118152672813 234516540960) 83 210 = true := tile_row890.h

set_option maxHeartbeats 6400000 in
def tile_row891 : Tile (screen (nextPrime 19 0 118152672813 234516540960) 293 104 = true) := ⟨by decide +kernel⟩
lemma row891 : screen (nextPrime 19 0 118152672813 234516540960) 293 104 = true := tile_row891.h

set_option maxHeartbeats 6400000 in
lemma block889 : slots 19 83 1 [] 118152672813 234516540960 = true := by
  rw [slots]
  exact many_cert (L:=396) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=210) (n:=104) row890 row891)

set_option maxHeartbeats 6400000 in
lemma block892 : slots 19 83 1 [] 3426427511577 6801248937600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block893 : slots 19 83 1 [] 99366397835733 197236488440160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block885 : slots 19 83 1 [(29,1,false)] 140490693 269249760 = true := by
  rw [slots]
  refine next_exp block886 ?_
  refine next_exp block889 ?_
  refine next_exp block892 ?_
  refine next_exp block893 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row896 : Tile (screen (nextPrime 19 0 93707292231 186118896600) 83 144 = true) := ⟨by decide +kernel⟩
lemma row896 : screen (nextPrime 19 0 93707292231 186118896600) 83 144 = true := tile_row896.h

set_option maxHeartbeats 6400000 in
def tile_row897 : Tile (screen (nextPrime 19 0 93707292231 186118896600) 227 207 = true) := ⟨by decide +kernel⟩
lemma row897 : screen (nextPrime 19 0 93707292231 186118896600) 227 207 = true := tile_row897.h

set_option maxHeartbeats 6400000 in
lemma block895 : slots 19 83 1 [] 93707292231 186118896600 = true := by
  rw [slots]
  exact many_cert (L:=433) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=144) (n:=207) row896 row897)

set_option maxHeartbeats 6400000 in
lemma block898 : slots 19 83 1 [] 2717511474699 5403651964620 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block899 : slots 19 83 1 [] 78807832766271 156712110937200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block894 : slots 19 83 1 [(29,1,false)] 3231285939 6203963220 = true := by
  rw [slots]
  refine next_exp block895 ?_
  refine next_exp block898 ?_
  refine next_exp block899 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block900 : slots 19 83 1 [(29,1,false)] 74319576597 142702372800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block901 : slots 19 83 1 [(29,1,false)] 1709350261731 3282165793140 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block902 : slots 19 83 1 [(29,1,false)] 39315056019813 75489824460960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block903 : slots 19 83 1 [(29,1,false)] 904246288455699 1736265973820820 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block884 : slots 19 83 1 [(23,1,false),(29,1,false)] 6108291 11218740 = true := by
  rw [slots]
  refine next_exp block885 ?_
  refine next_exp block894 ?_
  refine next_exp block900 ?_
  refine next_exp block901 ?_
  refine next_exp block902 ?_
  refine next_exp block903 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row907 : Tile (screen (nextPrime 19 0 77410371843 153876237840) 83 114 = true) := ⟨by decide +kernel⟩
lemma row907 : screen (nextPrime 19 0 77410371843 153876237840) 83 114 = true := tile_row907.h

set_option maxHeartbeats 6400000 in
def tile_row908 : Tile (screen (nextPrime 19 0 77410371843 153876237840) 197 295 = true) := ⟨by decide +kernel⟩
lemma row908 : screen (nextPrime 19 0 77410371843 153876237840) 197 295 = true := tile_row908.h

set_option maxHeartbeats 6400000 in
lemma block906 : slots 19 83 1 [] 77410371843 153876237840 = true := by
  rw [slots]
  exact many_cert (L:=491) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=114) (n:=295) row907 row908)

set_option maxHeartbeats 6400000 in
lemma block909 : slots 19 83 1 [] 2244900783447 4467540105288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block910 : slots 19 83 1 [] 65102122719963 129563792261280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block905 : slots 19 83 1 [(29,1,false)] 2669323167 5129207928 = true := by
  rw [slots]
  refine next_exp block906 ?_
  refine next_exp block909 ?_
  refine next_exp block910 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row913 : Tile (screen (nextPrime 19 0 1780438552389 3545564980230) 83 416 = true) := ⟨by decide +kernel⟩
lemma row913 : screen (nextPrime 19 0 1780438552389 3545564980230) 83 416 = true := tile_row913.h

set_option maxHeartbeats 6400000 in
def tile_row914 : Tile (screen (nextPrime 19 0 1780438552389 3545564980230) 499 199 = true) := ⟨by decide +kernel⟩
lemma row914 : screen (nextPrime 19 0 1780438552389 3545564980230) 499 199 = true := tile_row914.h

set_option maxHeartbeats 6400000 in
lemma block912 : slots 19 83 1 [] 1780438552389 3545564980230 = true := by
  rw [slots]
  exact many_cert (L:=697) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=416) (n:=199) row913 row914)

set_option maxHeartbeats 6400000 in
lemma block915 : slots 19 83 1 [] 51632718019281 102939569926011 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block916 : slots 19 83 1 [] 1497348822559149 2985365713353660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block911 : slots 19 83 1 [(29,1,false)] 61394432841 118185499341 = true := by
  rw [slots]
  refine next_exp block912 ?_
  refine next_exp block915 ?_
  refine next_exp block916 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block917 : slots 19 83 1 [(29,1,false)] 1412071955343 2718480201840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block918 : slots 19 83 1 [(29,1,false)] 32477654972889 62525258359317 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block919 : slots 19 83 1 [(29,1,false)] 746986064376447 1438081155981288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block904 : slots 19 83 1 [(23,1,false),(29,1,false)] 116057529 213716997 = true := by
  rw [slots]
  refine next_exp block905 ?_
  refine next_exp block911 ?_
  refine next_exp block917 ?_
  refine next_exp block918 ?_
  refine next_exp block919 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block920 : slots 19 83 1 [(23,1,false),(29,1,false)] 2205093051 4061183880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block921 : slots 19 83 1 [(23,1,false),(29,1,false)] 41896767969 77163054657 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block922 : slots 19 83 1 [(23,1,false),(29,1,false)] 796038591411 1466098599420 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block923 : slots 19 83 1 [(23,1,false),(29,1,false)] 15124733236809 27855873949917 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block924 : slots 19 83 1 [(23,1,false),(29,1,false)] 287369931499371 529261605609360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block883 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 321489 560937 = true := by
  rw [slots]
  refine next_exp block884 ?_
  refine next_exp block904 ?_
  refine next_exp block920 ?_
  refine next_exp block921 ?_
  refine next_exp block922 ?_
  refine next_exp block923 ?_
  refine next_exp block924 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row929 : Tile (screen (nextPrime 19 0 28519610679 56684160000) 83 108 = true) := ⟨by decide +kernel⟩
lemma row929 : screen (nextPrime 19 0 28519610679 56684160000) 83 108 = true := tile_row929.h

set_option maxHeartbeats 6400000 in
def tile_row930 : Tile (screen (nextPrime 19 0 28519610679 56684160000) 191 168 = true) := ⟨by decide +kernel⟩
lemma row930 : screen (nextPrime 19 0 28519610679 56684160000) 191 168 = true := tile_row930.h

set_option maxHeartbeats 6400000 in
def tile_row931 : Tile (screen (nextPrime 19 0 28519610679 56684160000) 359 123 = true) := ⟨by decide +kernel⟩
lemma row931 : screen (nextPrime 19 0 28519610679 56684160000) 359 123 = true := tile_row931.h

set_option maxHeartbeats 6400000 in
lemma block928 : slots 19 83 1 [] 28519610679 56684160000 = true := by
  rw [slots]
  exact many_cert (L:=481) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=108) (n:=291) row929 (window_cat (m:=168) (n:=123) row930 row931))

set_option maxHeartbeats 6400000 in
def tile_row933 : Tile (screen (nextPrime 19 0 827068709691 1645730112000) 83 314 = true) := ⟨by decide +kernel⟩
lemma row933 : screen (nextPrime 19 0 827068709691 1645730112000) 83 314 = true := tile_row933.h

set_option maxHeartbeats 6400000 in
def tile_row934 : Tile (screen (nextPrime 19 0 827068709691 1645730112000) 397 194 = true) := ⟨by decide +kernel⟩
lemma row934 : screen (nextPrime 19 0 827068709691 1645730112000) 397 194 = true := tile_row934.h

set_option maxHeartbeats 6400000 in
lemma block932 : slots 19 83 1 [] 827068709691 1645730112000 = true := by
  rw [slots]
  exact many_cert (L:=590) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=314) (n:=194) row933 row934)

set_option maxHeartbeats 6400000 in
lemma block935 : slots 19 83 1 [] 23984992581039 47728062720000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block936 : slots 19 83 1 [] 695564784850131 1384115708352000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block927 : slots 19 83 1 [(29,1,false)] 983434851 1889472000 = true := by
  rw [slots]
  refine next_exp block928 ?_
  refine next_exp block932 ?_
  refine next_exp block935 ?_
  refine next_exp block936 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row939 : Tile (screen (nextPrime 19 0 655951045617 1306097520000) 83 266 = true) := ⟨by decide +kernel⟩
lemma row939 : screen (nextPrime 19 0 655951045617 1306097520000) 83 266 = true := tile_row939.h

set_option maxHeartbeats 6400000 in
def tile_row940 : Tile (screen (nextPrime 19 0 655951045617 1306097520000) 349 330 = true) := ⟨by decide +kernel⟩
lemma row940 : screen (nextPrime 19 0 655951045617 1306097520000) 349 330 = true := tile_row940.h

set_option maxHeartbeats 6400000 in
lemma block938 : slots 19 83 1 [] 655951045617 1306097520000 = true := by
  rw [slots]
  exact many_cert (L:=678) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=266) (n:=330) row939 row940)

set_option maxHeartbeats 6400000 in
lemma block941 : slots 19 83 1 [] 19022580322893 37920364664000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block942 : slots 19 83 1 [] 551654829363897 1099734111840000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block937 : slots 19 83 1 [(29,1,false)] 22619001573 43536584000 = true := by
  rw [slots]
  refine next_exp block938 ?_
  refine next_exp block941 ?_
  refine next_exp block942 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block943 : slots 19 83 1 [(29,1,false)] 520237036179 1001420160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block944 : slots 19 83 1 [(29,1,false)] 11965451832117 23032742408000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block945 : slots 19 83 1 [(29,1,false)] 275205392138691 529753154112000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block926 : slots 19 83 1 [(23,1,false),(29,1,false)] 42758037 78728000 = true := by
  rw [slots]
  refine next_exp block927 ?_
  refine next_exp block937 ?_
  refine next_exp block943 ?_
  refine next_exp block944 ?_
  refine next_exp block945 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row949 : Tile (screen (nextPrime 19 0 541872602901 1079833248000) 83 314 = true) := ⟨by decide +kernel⟩
lemma row949 : screen (nextPrime 19 0 541872602901 1079833248000) 83 314 = true := tile_row949.h

set_option maxHeartbeats 6400000 in
def tile_row950 : Tile (screen (nextPrime 19 0 541872602901 1079833248000) 397 435 = true) := ⟨by decide +kernel⟩
lemma row950 : screen (nextPrime 19 0 541872602901 1079833248000) 397 435 = true := tile_row950.h

set_option maxHeartbeats 6400000 in
lemma block948 : slots 19 83 1 [] 541872602901 1079833248000 = true := by
  rw [slots]
  exact many_cert (L:=831) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=314) (n:=435) row949 row950)

set_option maxHeartbeats 6400000 in
lemma block951 : slots 19 83 1 [] 15714305484129 31351158633600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block952 : slots 19 83 1 [] 455714859039741 909219594816000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block947 : slots 19 83 1 [(29,1,false)] 18685262169 35994441600 = true := by
  rw [slots]
  refine next_exp block948 ?_
  refine next_exp block951 ?_
  refine next_exp block952 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block953 : slots 19 83 1 [(29,1,false)] 429761029887 829371925200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block954 : slots 19 83 1 [(29,1,false)] 9884503687401 19077054048000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block955 : slots 19 83 1 [(29,1,false)] 227343584810223 438773742872400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block946 : slots 19 83 1 [(23,1,false),(29,1,false)] 812402703 1499768400 = true := by
  rw [slots]
  refine next_exp block947 ?_
  refine next_exp block953 ?_
  refine next_exp block954 ?_
  refine next_exp block955 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block956 : slots 19 83 1 [(23,1,false),(29,1,false)] 15435651357 28499536000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block957 : slots 19 83 1 [(23,1,false),(29,1,false)] 293277375783 541495120400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block958 : slots 19 83 1 [(23,1,false),(29,1,false)] 5572270139877 10288411224000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block959 : slots 19 83 1 [(23,1,false),(29,1,false)] 105873132657663 195479817192400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block925 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 2250423 3936400 = true := by
  rw [slots]
  refine next_exp block926 ?_
  refine next_exp block946 ?_
  refine next_exp block956 ?_
  refine next_exp block957 ?_
  refine next_exp block958 ?_
  refine next_exp block959 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row964 : Tile (screen (nextPrime 19 0 199637274753 396930830400) 83 186 = true) := ⟨by decide +kernel⟩
lemma row964 : screen (nextPrime 19 0 199637274753 396930830400) 83 186 = true := tile_row964.h

set_option maxHeartbeats 6400000 in
def tile_row965 : Tile (screen (nextPrime 19 0 199637274753 396930830400) 269 243 = true) := ⟨by decide +kernel⟩
lemma row965 : screen (nextPrime 19 0 199637274753 396930830400) 269 243 = true := tile_row965.h

set_option maxHeartbeats 6400000 in
lemma block963 : slots 19 83 1 [] 199637274753 396930830400 = true := by
  rw [slots]
  exact many_cert (L:=511) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=186) (n:=243) row964 row965)

set_option maxHeartbeats 6400000 in
lemma block966 : slots 19 83 1 [] 5789480967837 11524225109280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block967 : slots 19 83 1 [] 167894948067273 334215759196800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block962 : slots 19 83 1 [(29,1,false)] 6884043957 13231027680 = true := by
  rw [slots]
  refine next_exp block963 ?_
  refine next_exp block966 ?_
  refine next_exp block967 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block968 : slots 19 83 1 [(29,1,false)] 158333011011 304864929460 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block969 : slots 19 83 1 [(29,1,false)] 3641659253253 7012444670400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block970 : slots 19 83 1 [(29,1,false)] 83758162824819 161286778712020 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block961 : slots 19 83 1 [(23,1,false),(29,1,false)] 299306259 551292820 = true := by
  rw [slots]
  refine next_exp block962 ?_
  refine next_exp block968 ?_
  refine next_exp block969 ?_
  refine next_exp block970 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block971 : slots 19 83 1 [(23,1,false),(29,1,false)] 5686818921 10502128221 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block972 : slots 19 83 1 [(23,1,false),(29,1,false)] 108049559499 199568000840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block973 : slots 19 83 1 [(23,1,false),(29,1,false)] 2052941630481 3791819580601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block974 : slots 19 83 1 [(23,1,false),(29,1,false)] 39005890979139 72044599596060 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block975 : slots 19 83 1 [(23,1,false),(29,1,false)] 741111928603641 1368847419889781 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block960 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 15752961 27564641 = true := by
  rw [slots]
  refine next_exp block961 ?_
  refine next_exp block971 ?_
  refine next_exp block972 ?_
  refine next_exp block973 ?_
  refine next_exp block974 ?_
  refine next_exp block975 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block976 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 110270727 192962328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block977 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 771895089 1350746137 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block978 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 5403265623 9455232800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block979 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 37822859361 66186639441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block980 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 264760015527 463306485928 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block981 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1853320108689 3243145411337 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block982 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 12973240760823 22702017889200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block983 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 90812685325761 158914125234241 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block984 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 635688797280327 1112398876649528 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block882 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 6561 9841 = true := by
  rw [slots]
  refine next_exp block883 ?_
  refine next_exp block925 ?_
  refine next_exp block960 ?_
  refine next_exp block976 ?_
  refine next_exp block977 ?_
  refine next_exp block978 ?_
  refine next_exp block979 ?_
  refine next_exp block980 ?_
  refine next_exp block981 ?_
  refine next_exp block982 ?_
  refine next_exp block983 ?_
  refine next_exp block984 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row990 : Tile (screen (nextPrime 19 0 12222690291 24233299200) 83 188 = true) := ⟨by decide +kernel⟩
lemma row990 : screen (nextPrime 19 0 12222690291 24233299200) 83 188 = true := tile_row990.h

set_option maxHeartbeats 6400000 in
def tile_row991 : Tile (screen (nextPrime 19 0 12222690291 24233299200) 271 75 = true) := ⟨by decide +kernel⟩
lemma row991 : screen (nextPrime 19 0 12222690291 24233299200) 271 75 = true := tile_row991.h

set_option maxHeartbeats 6400000 in
lemma block989 : slots 19 83 1 [] 12222690291 24233299200 = true := by
  rw [slots]
  exact many_cert (L:=345) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=188) (n:=75) row990 row991)

set_option maxHeartbeats 6400000 in
lemma block992 : slots 19 83 1 [] 354458018439 703573453440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block993 : slots 19 83 1 [] 10279282534731 20404437926400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block994 : slots 19 83 1 [] 298099193507199 591729507642240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block988 : slots 19 83 1 [(29,1,false)] 421472079 807776640 = true := by
  rw [slots]
  refine next_exp block989 ?_
  refine next_exp block992 ?_
  refine next_exp block993 ?_
  refine next_exp block994 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row997 : Tile (screen (nextPrime 19 0 281121876693 558375602400) 83 290 = true) := ⟨by decide +kernel⟩
lemma row997 : screen (nextPrime 19 0 281121876693 558375602400) 83 290 = true := tile_row997.h

set_option maxHeartbeats 6400000 in
def tile_row998 : Tile (screen (nextPrime 19 0 281121876693 558375602400) 373 64 = true) := ⟨by decide +kernel⟩
lemma row998 : screen (nextPrime 19 0 281121876693 558375602400) 373 64 = true := tile_row998.h

set_option maxHeartbeats 6400000 in
lemma block996 : slots 19 83 1 [] 281121876693 558375602400 = true := by
  rw [slots]
  exact many_cert (L:=436) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=290) (n:=64) row997 row998)

set_option maxHeartbeats 6400000 in
lemma block999 : slots 19 83 1 [] 8152534424097 16211504989680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1000 : slots 19 83 1 [] 236423498298813 470152257220800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block995 : slots 19 83 1 [(29,1,false)] 9693857817 18612520080 = true := by
  rw [slots]
  refine next_exp block996 ?_
  refine next_exp block999 ?_
  refine next_exp block1000 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1001 : slots 19 83 1 [(29,1,false)] 222958729791 428121619200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1002 : slots 19 83 1 [(29,1,false)] 5128050785193 9846830898960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1003 : slots 19 83 1 [(29,1,false)] 117945168059439 226477144333440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block987 : slots 19 83 1 [(23,1,false),(29,1,false)] 18324873 33657360 = true := by
  rw [slots]
  refine next_exp block988 ?_
  refine next_exp block995 ?_
  refine next_exp block1001 ?_
  refine next_exp block1002 ?_
  refine next_exp block1003 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row1007 : Tile (screen (nextPrime 19 0 232231115529 461644349760) 83 200 = true) := ⟨by decide +kernel⟩
lemma row1007 : screen (nextPrime 19 0 232231115529 461644349760) 83 200 = true := tile_row1007.h

set_option maxHeartbeats 6400000 in
def tile_row1008 : Tile (screen (nextPrime 19 0 232231115529 461644349760) 283 212 = true) := ⟨by decide +kernel⟩
lemma row1008 : screen (nextPrime 19 0 232231115529 461644349760) 283 212 = true := tile_row1008.h

set_option maxHeartbeats 6400000 in
lemma block1006 : slots 19 83 1 [] 232231115529 461644349760 = true := by
  rw [slots]
  exact many_cert (L:=494) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=200) (n:=212) row1007 row1008)

set_option maxHeartbeats 6400000 in
lemma block1009 : slots 19 83 1 [] 6734702350341 13403074288032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1010 : slots 19 83 1 [] 195306368159889 388704542497920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1005 : slots 19 83 1 [(29,1,false)] 8007969501 15388144992 = true := by
  rw [slots]
  refine next_exp block1006 ?_
  refine next_exp block1009 ?_
  refine next_exp block1010 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1011 : slots 19 83 1 [(29,1,false)] 184183298523 354568507524 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1012 : slots 19 83 1 [(29,1,false)] 4236215866029 8155716845760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1013 : slots 19 83 1 [(29,1,false)] 97432964918667 187582128625188 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1004 : slots 19 83 1 [(23,1,false),(29,1,false)] 348172587 641172708 = true := by
  rw [slots]
  refine next_exp block1005 ?_
  refine next_exp block1011 ?_
  refine next_exp block1012 ?_
  refine next_exp block1013 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1014 : slots 19 83 1 [(23,1,false),(29,1,false)] 6615279153 12183964320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1015 : slots 19 83 1 [(23,1,false),(29,1,false)] 125690303907 231497004948 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1016 : slots 19 83 1 [(23,1,false),(29,1,false)] 2388115774233 4398444776880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1017 : slots 19 83 1 [(23,1,false),(29,1,false)] 45374199710427 83570452443588 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1018 : slots 19 83 1 [(23,1,false),(29,1,false)] 862109794498113 1587838598111040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block986 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 964467 1682868 = true := by
  rw [slots]
  refine next_exp block987 ?_
  refine next_exp block1004 ?_
  refine next_exp block1014 ?_
  refine next_exp block1015 ?_
  refine next_exp block1016 ?_
  refine next_exp block1017 ?_
  refine next_exp block1018 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row1023 : Tile (screen (nextPrime 19 0 85558832037 170058240000) 83 128 = true) := ⟨by decide +kernel⟩
lemma row1023 : screen (nextPrime 19 0 85558832037 170058240000) 83 128 = true := tile_row1023.h

set_option maxHeartbeats 6400000 in
def tile_row1024 : Tile (screen (nextPrime 19 0 85558832037 170058240000) 211 274 = true) := ⟨by decide +kernel⟩
lemma row1024 : screen (nextPrime 19 0 85558832037 170058240000) 211 274 = true := tile_row1024.h

set_option maxHeartbeats 6400000 in
lemma block1022 : slots 19 83 1 [] 85558832037 170058240000 = true := by
  rw [slots]
  exact many_cert (L:=484) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=128) (n:=274) row1023 row1024)

set_option maxHeartbeats 6400000 in
lemma block1025 : slots 19 83 1 [] 2481206129073 4937357568000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1026 : slots 19 83 1 [] 71954977743117 143189038080000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1021 : slots 19 83 1 [(29,1,false)] 2950304553 5668608000 = true := by
  rw [slots]
  refine next_exp block1022 ?_
  refine next_exp block1025 ?_
  refine next_exp block1026 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row1029 : Tile (screen (nextPrime 19 0 1967853136851 3918425280000) 83 416 = true) := ⟨by decide +kernel⟩
lemma row1029 : screen (nextPrime 19 0 1967853136851 3918425280000) 83 416 = true := tile_row1029.h

set_option maxHeartbeats 6400000 in
def tile_row1030 : Tile (screen (nextPrime 19 0 1967853136851 3918425280000) 499 185 = true) := ⟨by decide +kernel⟩
lemma row1030 : screen (nextPrime 19 0 1967853136851 3918425280000) 499 185 = true := tile_row1030.h

set_option maxHeartbeats 6400000 in
lemma block1028 : slots 19 83 1 [] 1967853136851 3918425280000 = true := by
  rw [slots]
  exact many_cert (L:=683) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=416) (n:=185) row1029 row1030)

set_option maxHeartbeats 6400000 in
lemma block1031 : slots 19 83 1 [] 57067740968679 113764947296000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1032 : slots 19 83 1 [] 1654964488091691 3299314085760000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1027 : slots 19 83 1 [(29,1,false)] 67857004719 130614176000 = true := by
  rw [slots]
  refine next_exp block1028 ?_
  refine next_exp block1031 ?_
  refine next_exp block1032 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1033 : slots 19 83 1 [(29,1,false)] 1560711108537 3004362240000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1034 : slots 19 83 1 [(29,1,false)] 35896355496351 69100567712000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1035 : slots 19 83 1 [(29,1,false)] 825616176416073 1589313293568000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1020 : slots 19 83 1 [(23,1,false),(29,1,false)] 128274111 236192000 = true := by
  rw [slots]
  refine next_exp block1021 ?_
  refine next_exp block1027 ?_
  refine next_exp block1033 ?_
  refine next_exp block1034 ?_
  refine next_exp block1035 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row1039 : Tile (screen (nextPrime 19 0 1625617808703 3239609472000) 83 494 = true) := ⟨by decide +kernel⟩
lemma row1039 : screen (nextPrime 19 0 1625617808703 3239609472000) 83 494 = true := tile_row1039.h

set_option maxHeartbeats 6400000 in
def tile_row1040 : Tile (screen (nextPrime 19 0 1625617808703 3239609472000) 577 262 = true) := ⟨by decide +kernel⟩
lemma row1040 : screen (nextPrime 19 0 1625617808703 3239609472000) 577 262 = true := tile_row1040.h

set_option maxHeartbeats 6400000 in
lemma block1038 : slots 19 83 1 [] 1625617808703 3239609472000 = true := by
  rw [slots]
  exact many_cert (L:=838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=494) (n:=262) row1039 row1040)

set_option maxHeartbeats 6400000 in
lemma block1041 : slots 19 83 1 [] 47142916452387 94056661670400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1042 : slots 19 83 1 [] 1367144577119223 2727751175424000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1037 : slots 19 83 1 [(29,1,false)] 56055786507 107986982400 = true := by
  rw [slots]
  refine next_exp block1038 ?_
  refine next_exp block1041 ?_
  refine next_exp block1042 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1043 : slots 19 83 1 [(29,1,false)] 1289283089661 2488200052800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1044 : slots 19 83 1 [(29,1,false)] 29653511062203 57233100672000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1045 : slots 19 83 1 [(29,1,false)] 682030754430669 1316365814913600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1036 : slots 19 83 1 [(23,1,false),(29,1,false)] 2437208109 4499457600 = true := by
  rw [slots]
  refine next_exp block1037 ?_
  refine next_exp block1043 ?_
  refine next_exp block1044 ?_
  refine next_exp block1045 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1046 : slots 19 83 1 [(23,1,false),(29,1,false)] 46306954071 85501504000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1047 : slots 19 83 1 [(23,1,false),(29,1,false)] 879832127349 1624540385600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1048 : slots 19 83 1 [(23,1,false),(29,1,false)] 16716810419631 30866279136000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1049 : slots 19 83 1 [(23,1,false),(29,1,false)] 317619397972989 586459315393600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1019 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 6751269 11809600 = true := by
  rw [slots]
  refine next_exp block1020 ?_
  refine next_exp block1036 ?_
  refine next_exp block1046 ?_
  refine next_exp block1047 ?_
  refine next_exp block1048 ?_
  refine next_exp block1049 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row1054 : Tile (screen (nextPrime 19 0 598911824259 1190832825600) 83 306 = true) := ⟨by decide +kernel⟩
lemma row1054 : screen (nextPrime 19 0 598911824259 1190832825600) 83 306 = true := tile_row1054.h

set_option maxHeartbeats 6400000 in
def tile_row1055 : Tile (screen (nextPrime 19 0 598911824259 1190832825600) 389 126 = true) := ⟨by decide +kernel⟩
lemma row1055 : screen (nextPrime 19 0 598911824259 1190832825600) 389 126 = true := tile_row1055.h

set_option maxHeartbeats 6400000 in
lemma block1053 : slots 19 83 1 [] 598911824259 1190832825600 = true := by
  rw [slots]
  exact many_cert (L:=514) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=306) (n:=126) row1054 row1055)

set_option maxHeartbeats 6400000 in
lemma block1056 : slots 19 83 1 [] 17368442903511 34573846369920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1057 : slots 19 83 1 [] 503684844201819 1002681239155200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1052 : slots 19 83 1 [(29,1,false)] 20652131871 39694427520 = true := by
  rw [slots]
  refine next_exp block1053 ?_
  refine next_exp block1056 ?_
  refine next_exp block1057 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1058 : slots 19 83 1 [(29,1,false)] 474999033033 914625767440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1059 : slots 19 83 1 [(29,1,false)] 10924977759759 21038046585600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1060 : slots 19 83 1 [(29,1,false)] 251274488474457 483876725403280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1051 : slots 19 83 1 [(23,1,false),(29,1,false)] 897918777 1653934480 = true := by
  rw [slots]
  refine next_exp block1052 ?_
  refine next_exp block1058 ?_
  refine next_exp block1059 ?_
  refine next_exp block1060 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1061 : slots 19 83 1 [(23,1,false),(29,1,false)] 17060456763 31507451844 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1062 : slots 19 83 1 [(23,1,false),(29,1,false)] 324148678497 598724281760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1063 : slots 19 83 1 [(23,1,false),(29,1,false)] 6158824891443 11375844050164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1064 : slots 19 83 1 [(23,1,false),(29,1,false)] 117017672937417 216141119649840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1050 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 47258883 82696724 = true := by
  rw [slots]
  refine next_exp block1051 ?_
  refine next_exp block1061 ?_
  refine next_exp block1062 ?_
  refine next_exp block1063 ?_
  refine next_exp block1064 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1065 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 330812181 578906592 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1066 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 2315685267 4052375668 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1067 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 16209796869 28366659200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1068 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 113468578083 198566643924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1069 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 794280046581 1389966536992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1070 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 5559960326067 9729765788468 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1071 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 38919722282469 68108360548800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1072 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 272438055977283 476758523871124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block985 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 19683 29524 = true := by
  rw [slots]
  refine next_exp block986 ?_
  refine next_exp block1019 ?_
  refine next_exp block1050 ?_
  refine next_exp block1065 ?_
  refine next_exp block1066 ?_
  refine next_exp block1067 ?_
  refine next_exp block1068 ?_
  refine next_exp block1069 ?_
  refine next_exp block1070 ?_
  refine next_exp block1071 ?_
  refine next_exp block1072 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1077 : slots 19 83 1 [] 36668070873 72700718400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1078 : slots 19 83 1 [] 1063374055317 2110744190880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1079 : slots 19 83 1 [] 30837847604193 61214004892800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1080 : slots 19 83 1 [] 894297580521597 1775208565248480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1076 : slots 19 83 1 [(29,1,false)] 1264416237 2423357280 = true := by
  rw [slots]
  refine next_exp block1077 ?_
  refine next_exp block1078 ?_
  refine next_exp block1079 ?_
  refine next_exp block1080 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1081 : slots 19 83 1 [(29,1,false)] 29081573451 55838190660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1082 : slots 19 83 1 [(29,1,false)] 668876189373 1284379358400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1083 : slots 19 83 1 [(29,1,false)] 15384152355579 29540826216420 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1084 : slots 19 83 1 [(29,1,false)] 353835504178317 679439103950880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1075 : slots 19 83 1 [(23,1,false),(29,1,false)] 54974619 100973220 = true := by
  rw [slots]
  refine next_exp block1076 ?_
  refine next_exp block1081 ?_
  refine next_exp block1082 ?_
  refine next_exp block1083 ?_
  refine next_exp block1084 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1087 : slots 19 83 1 [] 696693346587 1384948685520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1088 : slots 19 83 1 [] 20204107051023 40209676836264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1089 : slots 19 83 1 [] 585919104479667 1166126793207840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1086 : slots 19 83 1 [(29,1,false)] 24023908503 46164956184 = true := by
  rw [slots]
  refine next_exp block1087 ?_
  refine next_exp block1088 ?_
  refine next_exp block1089 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1090 : slots 19 83 1 [(29,1,false)] 552549895569 1063717532073 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1091 : slots 19 83 1 [(29,1,false)] 12708647598087 24467426777520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1092 : slots 19 83 1 [(29,1,false)] 292298894756001 562752739422801 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1085 : slots 19 83 1 [(23,1,false),(29,1,false)] 1044517761 1923539841 = true := by
  rw [slots]
  refine next_exp block1086 ?_
  refine next_exp block1090 ?_
  refine next_exp block1091 ?_
  refine next_exp block1092 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1093 : slots 19 83 1 [(23,1,false),(29,1,false)] 19845837459 36552305640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1094 : slots 19 83 1 [(23,1,false),(29,1,false)] 377070911721 694498855821 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1095 : slots 19 83 1 [(23,1,false),(29,1,false)] 7164347322699 13195483309260 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1096 : slots 19 83 1 [(23,1,false),(29,1,false)] 136122599131281 250714187924601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1074 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 2893401 5048661 = true := by
  rw [slots]
  refine next_exp block1075 ?_
  refine next_exp block1085 ?_
  refine next_exp block1093 ?_
  refine next_exp block1094 ?_
  refine next_exp block1095 ?_
  refine next_exp block1096 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row1101 : Tile (screen (nextPrime 19 0 256676496111 510180480000) 83 194 = true) := ⟨by decide +kernel⟩
lemma row1101 : screen (nextPrime 19 0 256676496111 510180480000) 83 194 = true := tile_row1101.h

set_option maxHeartbeats 6400000 in
def tile_row1102 : Tile (screen (nextPrime 19 0 256676496111 510180480000) 277 209 = true) := ⟨by decide +kernel⟩
lemma row1102 : screen (nextPrime 19 0 256676496111 510180480000) 277 209 = true := tile_row1102.h

set_option maxHeartbeats 6400000 in
lemma block1100 : slots 19 83 1 [] 256676496111 510180480000 = true := by
  rw [slots]
  exact many_cert (L:=485) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=194) (n:=209) row1101 row1102)

set_option maxHeartbeats 6400000 in
lemma block1103 : slots 19 83 1 [] 7443618387219 14812239936000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1104 : slots 19 83 1 [] 215864933229351 429571964160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1099 : slots 19 83 1 [(29,1,false)] 8850913659 17006016000 = true := by
  rw [slots]
  refine next_exp block1100 ?_
  refine next_exp block1103 ?_
  refine next_exp block1104 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1105 : slots 19 83 1 [(29,1,false)] 203571014157 391846952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1106 : slots 19 83 1 [(29,1,false)] 4682133325611 9013188480000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1107 : slots 19 83 1 [(29,1,false)] 107689066489053 207304043624000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1098 : slots 19 83 1 [(23,1,false),(29,1,false)] 384822333 708584000 = true := by
  rw [slots]
  refine next_exp block1099 ?_
  refine next_exp block1105 ?_
  refine next_exp block1106 ?_
  refine next_exp block1107 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1108 : slots 19 83 1 [(23,1,false),(29,1,false)] 7311624327 13498525200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1109 : slots 19 83 1 [(23,1,false),(29,1,false)] 138920862213 256507408000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1110 : slots 19 83 1 [(23,1,false),(29,1,false)] 2639496382047 4873676181200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1111 : slots 19 83 1 [(23,1,false),(29,1,false)] 50150431258893 92599882872000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1112 : slots 19 83 1 [(23,1,false),(29,1,false)] 952858193918967 1759397809997200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1097 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 20253807 35429200 = true := by
  rw [slots]
  refine next_exp block1098 ?_
  refine next_exp block1108 ?_
  refine next_exp block1109 ?_
  refine next_exp block1110 ?_
  refine next_exp block1111 ?_
  refine next_exp block1112 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1113 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 141776649 248092973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1114 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 992436543 1736739384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1115 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 6947055801 12157264261 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1116 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 48629390607 85100938400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1117 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 340405734249 595706657373 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1118 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 2382840139743 4169946690184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1119 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 16679880978201 29189626919861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1120 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 116759166847407 204327388527600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1121 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 817314167931849 1430291719781773 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1073 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 59049 88573 = true := by
  rw [slots]
  refine next_exp block1074 ?_
  refine next_exp block1097 ?_
  refine next_exp block1113 ?_
  refine next_exp block1114 ?_
  refine next_exp block1115 ?_
  refine next_exp block1116 ?_
  refine next_exp block1117 ?_
  refine next_exp block1118 ?_
  refine next_exp block1119 ?_
  refine next_exp block1120 ?_
  refine next_exp block1121 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1126 : slots 19 83 1 [] 110004212619 218102976000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1127 : slots 19 83 1 [] 3190122165951 6332256403200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1128 : slots 19 83 1 [] 92513542812579 183642705792000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1125 : slots 19 83 1 [(29,1,false)] 3793248711 7270099200 = true := by
  rw [slots]
  refine next_exp block1126 ?_
  refine next_exp block1127 ?_
  refine next_exp block1128 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1129 : slots 19 83 1 [(29,1,false)] 87244720353 167515202400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1130 : slots 19 83 1 [(29,1,false)] 2006628568119 3853152576000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1131 : slots 19 83 1 [(29,1,false)] 46152457066737 88622812168800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1132 : slots 19 83 1 [(29,1,false)] 1061506512534951 2038324982803200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1124 : slots 19 83 1 [(23,1,false),(29,1,false)] 164923857 302920800 = true := by
  rw [slots]
  refine next_exp block1125 ?_
  refine next_exp block1129 ?_
  refine next_exp block1130 ?_
  refine next_exp block1131 ?_
  refine next_exp block1132 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1133 : slots 19 83 1 [(23,1,false),(29,1,false)] 3133553283 5770641240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1134 : slots 19 83 1 [(23,1,false),(29,1,false)] 59537512377 109657329600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1135 : slots 19 83 1 [(23,1,false),(29,1,false)] 1131212735163 2083504408440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1136 : slots 19 83 1 [(23,1,false),(29,1,false)] 21493041968097 39586598906400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1137 : slots 19 83 1 [(23,1,false),(29,1,false)] 408367797393843 752145394367640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1123 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 8680203 15146040 = true := by
  rw [slots]
  refine next_exp block1124 ?_
  refine next_exp block1133 ?_
  refine next_exp block1134 ?_
  refine next_exp block1135 ?_
  refine next_exp block1136 ?_
  refine next_exp block1137 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1141 : slots 19 83 1 [] 770029488333 1530547200000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1142 : slots 19 83 1 [] 22330855161657 44436887040000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1143 : slots 19 83 1 [] 647594799688053 1288720742400000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1140 : slots 19 83 1 [(29,1,false)] 26552740977 51018240000 = true := by
  rw [slots]
  refine next_exp block1141 ?_
  refine next_exp block1142 ?_
  refine next_exp block1143 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1144 : slots 19 83 1 [(29,1,false)] 610713042471 1175545280000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1145 : slots 19 83 1 [(29,1,false)] 14046399976833 27039667200000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1146 : slots 19 83 1 [(29,1,false)] 323067199467159 621914471360000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1139 : slots 19 83 1 [(23,1,false),(29,1,false)] 1154466999 2125760000 = true := by
  rw [slots]
  refine next_exp block1140 ?_
  refine next_exp block1144 ?_
  refine next_exp block1145 ?_
  refine next_exp block1146 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1147 : slots 19 83 1 [(23,1,false),(29,1,false)] 21934872981 40495728000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1148 : slots 19 83 1 [(23,1,false),(29,1,false)] 416762586639 769525120000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1149 : slots 19 83 1 [(23,1,false),(29,1,false)] 7918489146141 14621083568000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1150 : slots 19 83 1 [(23,1,false),(29,1,false)] 150451293776679 277800694080000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1138 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 60761421 106288000 = true := by
  rw [slots]
  refine next_exp block1139 ?_
  refine next_exp block1147 ?_
  refine next_exp block1148 ?_
  refine next_exp block1149 ?_
  refine next_exp block1150 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1151 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 425329947 744281720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1152 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 2977309629 5210237760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1153 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 20841167403 36471930040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1154 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 145888171821 255303776000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1155 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1021217202747 1787126697720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1156 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 7148520419229 12509887149760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1157 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 50039642934603 87569210314040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1158 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 350277500542221 612984472464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1122 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 177147 265720 = true := by
  rw [slots]
  refine next_exp block1123 ?_
  refine next_exp block1138 ?_
  refine next_exp block1151 ?_
  refine next_exp block1152 ?_
  refine next_exp block1153 ?_
  refine next_exp block1154 ?_
  refine next_exp block1155 ?_
  refine next_exp block1156 ?_
  refine next_exp block1157 ?_
  refine next_exp block1158 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1162 : slots 19 83 1 [(29,1,false)] 11379746133 21810324960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1163 : slots 19 83 1 [(29,1,false)] 261734161059 502546237620 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1164 : slots 19 83 1 [(29,1,false)] 6019885704357 11559472228800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1165 : slots 19 83 1 [(29,1,false)] 138457371200211 265868770025940 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1161 : slots 19 83 1 [(23,1,false),(29,1,false)] 494771571 908763540 = true := by
  rw [slots]
  refine next_exp block1162 ?_
  refine next_exp block1163 ?_
  refine next_exp block1164 ?_
  refine next_exp block1165 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1166 : slots 19 83 1 [(23,1,false),(29,1,false)] 9400659849 17311945437 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1167 : slots 19 83 1 [(23,1,false),(29,1,false)] 178612537131 328972401480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1168 : slots 19 83 1 [(23,1,false),(29,1,false)] 3393638205489 6250521066297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1169 : slots 19 83 1 [(23,1,false),(29,1,false)] 64479125904291 118759945697820 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1170 : slots 19 83 1 [(23,1,false),(29,1,false)] 1225103392181529 2256439013696757 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1160 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 26040609 45438177 = true := by
  rw [slots]
  refine next_exp block1161 ?_
  refine next_exp block1166 ?_
  refine next_exp block1167 ?_
  refine next_exp block1168 ?_
  refine next_exp block1169 ?_
  refine next_exp block1170 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1171 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 182284263 318864400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1172 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1275989841 2232847961 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1173 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 8931928887 15630732888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1174 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 62523502209 109415927377 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1175 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 437664515463 765912288800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1176 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 3063651608241 5361386818761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1177 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 21445561257687 37529708528488 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1178 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 150118928803809 262707960496577 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1179 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1050832501626663 1838955724273200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1159 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 531441 797161 = true := by
  rw [slots]
  refine next_exp block1160 ?_
  refine next_exp block1171 ?_
  refine next_exp block1172 ?_
  refine next_exp block1173 ?_
  refine next_exp block1174 ?_
  refine next_exp block1175 ?_
  refine next_exp block1176 ?_
  refine next_exp block1177 ?_
  refine next_exp block1178 ?_
  refine next_exp block1179 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1182 : slots 19 83 1 [(23,1,false),(29,1,false)] 1484314713 2726291760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1183 : slots 19 83 1 [(23,1,false),(29,1,false)] 28201979547 51935858028 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1184 : slots 19 83 1 [(23,1,false),(29,1,false)] 535837611393 986917617120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1185 : slots 19 83 1 [(23,1,false),(29,1,false)] 10180914616467 18751571039868 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1186 : slots 19 83 1 [(23,1,false),(29,1,false)] 193437377712873 356279986072080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1181 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 78121827 136314588 = true := by
  rw [slots]
  refine next_exp block1182 ?_
  refine next_exp block1183 ?_
  refine next_exp block1184 ?_
  refine next_exp block1185 ?_
  refine next_exp block1186 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1187 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 546852789 956593600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1188 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 3827969523 6698546684 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1189 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 26795786661 46892218272 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1190 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 187570506627 328247919388 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1191 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 1312993546389 2297737827200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1192 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 9190954824723 16084167181884 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1193 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 64336683773061 112589172664672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1194 : slots 19 83 1 [(19,1,false),(23,1,false),(29,1,false)] 450356786411427 788124211044188 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1180 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 1594323 2391484 = true := by
  rw [slots]
  refine next_exp block1181 ?_
  refine next_exp block1187 ?_
  refine next_exp block1188 ?_
  refine next_exp block1189 ?_
  refine next_exp block1190 ?_
  refine next_exp block1191 ?_
  refine next_exp block1192 ?_
  refine next_exp block1193 ?_
  refine next_exp block1194 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1195 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1196 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1197 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1198 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1199 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1200 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1201 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1202 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1203 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1204 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1205 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1206 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1207 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1208 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1209 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1210 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1211 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1212 : slots 19 83 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all329 : slots 19 83 1 [(3,4,false),(7,2,false),(19,1,false),(23,1,false),(29,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block266 ?_
  refine next_exp block507 ?_
  refine next_exp block719 ?_
  refine next_exp block882 ?_
  refine next_exp block985 ?_
  refine next_exp block1073 ?_
  refine next_exp block1122 ?_
  refine next_exp block1159 ?_
  refine next_exp block1180 ?_
  refine next_exp block1195 ?_
  refine next_exp block1196 ?_
  refine next_exp block1197 ?_
  refine next_exp block1198 ?_
  refine next_exp block1199 ?_
  refine next_exp block1200 ?_
  refine next_exp block1201 ?_
  refine next_exp block1202 ?_
  refine next_exp block1203 ?_
  refine next_exp block1204 ?_
  refine next_exp block1205 ?_
  refine next_exp block1206 ?_
  refine next_exp block1207 ?_
  refine next_exp block1208 ?_
  refine next_exp block1209 ?_
  refine next_exp block1210 ?_
  refine next_exp block1211 ?_
  refine next_exp block1212 ?_
  exact max_exp (by decide +kernel)

end FillExcess

open FillExcess

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 83 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^t1 * (19:ℕ)^t2 * (23:ℕ)^t3 * (29:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(83^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (by decide) all329 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=23) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 23 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 83 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=23) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 50299137) res3 (by decide : 0 < (50299137:ℕ)) (by decide +kernel) (t0-4)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 7) dm0 res7 po0 (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 23) dm2 res23 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 4 t0 le0,factor 7 2 t1 le1,factor 19 1 t2 le2,factor 23 1 t3 le3,factor 29 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 83) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd
