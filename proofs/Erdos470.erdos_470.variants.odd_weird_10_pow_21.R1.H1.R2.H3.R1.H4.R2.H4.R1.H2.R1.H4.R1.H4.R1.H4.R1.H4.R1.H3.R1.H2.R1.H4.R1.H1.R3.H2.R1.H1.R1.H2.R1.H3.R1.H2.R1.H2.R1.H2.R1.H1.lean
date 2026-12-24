import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
def middle : List ℕ := [31, 37, 57, 63, 81, 87, 93, 111, 133, 171, 189, 203, 217, 243, 259, 261, 279, 333, 399, 513, 551, 567, 589, 609, 651, 703, 729, 777, 783, 837, 899, 999, 1073, 1147, 1197, 1539, 1653, 1701, 1767, 1827, 1953, 2109, 2331, 2349, 2511, 2697, 2997, 3219, 3441, 3591, 3857, 4123, 4617, 4921, 4959, 5103, 5301, 5481, 5859, 6293, 6327, 6993, 7047, 7511, 7533, 8029, 8091, 8991, 9657, 10323, 10773, 11571, 12369, 13851, 14763, 14877, 15903, 16443, 17081, 17577, 18879, 18981, 20387, 20979, 21141, 21793, 22533, 22599, 24087, 24273, 26973, 28971, 30969, 32319, 33263, 34713, 37107, 44289, 44631, 47709, 49329, 51243, 52731, 56637, 56943, 61161, 62937, 65379, 67599, 72261, 72819, 86913, 92907, 96957, 99789, 104139, 111321, 119567, 132867, 133893, 142709, 143127, 147987, 152551, 153729, 158193, 169911, 170829, 183483, 188811, 196137, 202797, 216783, 218457, 232841, 260739, 278721, 299367, 312417, 333963, 358701, 398601, 401679, 428127, 429381, 457653, 461187, 509733, 512487, 550449, 588411, 608391, 631997, 650349, 655371, 698523, 782217, 836163, 898101, 937251, 1001889, 1076103, 1195803, 1284381, 1372959, 1383561, 1529199, 1651347, 1765233, 1825173, 1895991, 1951047, 2095569, 2694303, 2811753, 3005667, 3228309, 3587409, 3853143, 4118877, 4150683, 4423979, 4587597, 4954041, 5295699, 5475519, 5687973, 5853141, 6286707, 8082909, 9684927, 11559429, 12356631, 12452049, 13271937, 14862123, 15887097, 17063919, 18860121, 24248727, 29054781, 34678287, 37069893, 39815811, 51191757, 56580363, 87164343, 104034861, 111209679, 119447433, 153575271, 169741089, 358342299, 460725813, 1075026897]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 3225080691 :=
  checked small middle 19 (3225080691/2) 79 3225080691 (by decide +kernel) (by decide +kernel)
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


lemma res19 : Rep 3225080691 19 37 :=
  rep_checked 3225080691 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 3225080691 29 47 :=
  rep_checked 3225080691 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 3225080691 31 76 :=
  rep_checked 3225080691 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 3225080691 37 79 :=
  rep_checked 3225080691 37 79 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 39, 3, 4, 79, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 3225080691 6379622400) 39 143 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 3225080691 6379622400) 39 143 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 19 0 3225080691 6379622400) 182 93 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 19 0 3225080691 6379622400) 182 93 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 39 1 [] 3225080691 6379622400 = true := by
  rw [slots]
  exact many_cert (L:=274) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=143) (n:=93) row7 row8)

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (screen (nextPrime 19 0 119327985567 236213913600) 39 152 = true) := ⟨by decide +kernel⟩
lemma row10 : screen (nextPrime 19 0 119327985567 236213913600) 39 152 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (screen (nextPrime 19 0 119327985567 236213913600) 191 103 = true) := ⟨by decide +kernel⟩
lemma row11 : screen (nextPrime 19 0 119327985567 236213913600) 191 103 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 39 1 [] 119327985567 236213913600 = true := by
  rw [slots]
  exact many_cert (L:=293) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=152) (n:=103) row10 row11)

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 19 39 1 [] 4415135465979 8740082688000 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 19 39 1 [] 4415135465979 8740082688000 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 19 39 1 [] 163360012241223 323383227340800 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 19 39 1 [] 163360012241223 323383227340800 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 19 39 1 [] 6044320452925251 11965179579494400 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 19 39 1 [] 6044320452925251 11965179579494400 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 39 1 [(37,1,false)] 87164343 167884800 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block9 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 19 0 99977501421 197967657600) 39 128 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 19 0 99977501421 197967657600) 39 128 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 19 0 99977501421 197967657600) 167 135 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 19 0 99977501421 197967657600) 167 135 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 39 1 [] 99977501421 197967657600 = true := by
  rw [slots]
  exact many_cert (L:=301) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=128) (n:=135) row17 row18)

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 39 1 [] 3699167552577 7330013006400 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 39 1 [] 3699167552577 7330013006400 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 19 39 1 [] 136869199445349 271215690912000 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 19 39 1 [] 136869199445349 271215690912000 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 39 1 [] 5064160379477913 10034985773419200 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 39 1 [] 5064160379477913 10034985773419200 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 39 1 [(37,1,false)] 2702094633 5209675200 = true := by
  rw [slots]
  refine next_exp block16 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 39 1 [(37,1,false)] 83764933623 161505177600 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 39 1 [(37,1,false)] 83764933623 161505177600 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 19 39 1 [(37,1,false)] 2596712942313 5006665752000 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 19 39 1 [(37,1,false)] 2596712942313 5006665752000 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 19 39 1 [(37,1,false)] 80498101211703 155206643558400 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 19 39 1 [(37,1,false)] 80498101211703 155206643558400 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 19 39 1 [(37,1,false)] 2495441137562793 4811405955556800 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 19 39 1 [(37,1,false)] 2495441137562793 4811405955556800 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 39 1 [(31,1,false),(37,1,false)] 2811753 5246400 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block15 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row29 : Tile (screen (nextPrime 19 0 93527340039 185221703680) 39 160 = true) := ⟨by decide +kernel⟩
lemma row29 : screen (nextPrime 19 0 93527340039 185221703680) 39 160 = true := tile_row29.h

set_option maxHeartbeats 6400000 in
def tile_row30 : Tile (screen (nextPrime 19 0 93527340039 185221703680) 199 108 = true) := ⟨by decide +kernel⟩
lemma row30 : screen (nextPrime 19 0 93527340039 185221703680) 199 108 = true := tile_row30.h

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 39 1 [] 93527340039 185221703680 = true := by
  rw [slots]
  exact many_cert (L:=306) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=160) (n:=108) row29 row30)

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 19 39 1 [] 3460511581443 6858077291520 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 19 39 1 [] 3460511581443 6858077291520 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 19 39 1 [] 128038928513391 253753734041600 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 19 39 1 [] 128038928513391 253753734041600 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 19 39 1 [] 4737440354995467 9388893033794560 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 19 39 1 [] 4737440354995467 9388893033794560 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 39 1 [(37,1,false)] 2527765947 4874255360 = true := by
  rw [slots]
  refine next_exp block28 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 19 39 1 [(37,1,false)] 78360744357 151254236640 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 19 39 1 [(37,1,false)] 78360744357 151254236640 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 39 1 [(37,1,false)] 2429183075067 4689033656320 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 39 1 [(37,1,false)] 2429183075067 4689033656320 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 19 39 1 [(37,1,false)] 75304675327077 145360195666400 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 19 39 1 [(37,1,false)] 75304675327077 145360195666400 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 19 39 1 [(37,1,false)] 2334444935139387 4506166217978880 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 19 39 1 [(37,1,false)] 2334444935139387 4506166217978880 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 39 1 [(31,1,false),(37,1,false)] 81540837 152320480 = true := by
  rw [slots]
  refine next_exp block27 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 2364684273 4417468800 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 39 1 [(31,1,false),(37,1,false)] 2364684273 4417468800 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 68575843917 128106770080 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 19 39 1 [(31,1,false),(37,1,false)] 68575843917 128106770080 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 1988699473593 3715096507200 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 19 39 1 [(31,1,false),(37,1,false)] 1988699473593 3715096507200 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 57672284734197 107737798883680 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 19 39 1 [(31,1,false),(37,1,false)] 57672284734197 107737798883680 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 1672496257291713 3124396167801600 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 19 39 1 [(31,1,false),(37,1,false)] 1672496257291713 3124396167801600 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 96957 174880 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block26 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row47 : Tile (screen (nextPrime 19 0 61276533129 121531806720) 39 242 = true) := ⟨by decide +kernel⟩
lemma row47 : screen (nextPrime 19 0 61276533129 121531806720) 39 242 = true := tile_row47.h

set_option maxHeartbeats 6400000 in
def tile_row48 : Tile (screen (nextPrime 19 0 61276533129 121531806720) 281 80 = true) := ⟨by decide +kernel⟩
lemma row48 : screen (nextPrime 19 0 61276533129 121531806720) 281 80 = true := tile_row48.h

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 39 1 [] 61276533129 121531806720 = true := by
  rw [slots]
  exact many_cert (L:=360) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=242) (n:=80) row47 row48)

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 19 39 1 [] 2267231725773 4499875054080 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 19 39 1 [] 2267231725773 4499875054080 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 19 39 1 [] 83887573853601 166498575206400 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 19 39 1 [] 83887573853601 166498575206400 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 19 39 1 [] 3103840232583237 6160450480842240 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 19 39 1 [] 3103840232583237 6160450480842240 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 39 1 [(37,1,false)] 1656122517 3198205440 = true := by
  rw [slots]
  refine next_exp block46 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 19 39 1 [(37,1,false)] 51339798027 99244312560 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 19 39 1 [(37,1,false)] 51339798027 99244312560 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 19 39 1 [(37,1,false)] 1591533738837 3076673633280 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 19 39 1 [(37,1,false)] 1591533738837 3076673633280 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 19 39 1 [(37,1,false)] 49337545903947 95376982575600 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 19 39 1 [(37,1,false)] 49337545903947 95376982575600 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 19 39 1 [(37,1,false)] 1529463923022357 2956686559787520 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 19 39 1 [(37,1,false)] 1529463923022357 2956686559787520 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 39 1 [(31,1,false),(37,1,false)] 53423307 99943920 = true := by
  rw [slots]
  refine next_exp block45 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 1549275903 2901705144 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 19 39 1 [(31,1,false),(37,1,false)] 1549275903 2901705144 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 44929001187 84152780640 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 19 39 1 [(31,1,false),(37,1,false)] 44929001187 84152780640 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 1302941034423 2440433970024 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 19 39 1 [(31,1,false),(37,1,false)] 1302941034423 2440433970024 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 37785289998267 70772588462160 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 19 39 1 [(31,1,false),(37,1,false)] 37785289998267 70772588462160 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 1095773409949743 2052405068734104 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 19 39 1 [(31,1,false),(37,1,false)] 1095773409949743 2052405068734104 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 1842183 3331464 = true := by
  rw [slots]
  refine next_exp block44 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 1015042833 1899196800 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 19 39 1 [(31,1,false),(37,1,false)] 1015042833 1899196800 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 29436242157 55140013760 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 19 39 1 [(31,1,false),(37,1,false)] 29436242157 55140013760 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 853651022553 1599123705600 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 19 39 1 [(31,1,false),(37,1,false)] 853651022553 1599123705600 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 24755879654037 46374650768960 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 19 39 1 [(31,1,false),(37,1,false)] 24755879654037 46374650768960 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 717920509967073 1344864935606400 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 19 39 1 [(31,1,false),(37,1,false)] 717920509967073 1344864935606400 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 35001477 63306560 = true := by
  rw [slots]
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 665028063 1202833384 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 665028063 1202833384 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 12635533197 22853843040 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 12635533197 22853843040 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 240075130743 434223026504 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 240075130743 434223026504 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 4561427484117 8250237512320 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 4561427484117 8250237512320 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 86667122198223 156754512742824 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 86667122198223 156754512742824 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 1646675321766237 2978335742122400 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 1646675321766237 2978335742122400 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 39 1 [(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 5103 8744 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block43 ?_
  refine next_exp block61 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 39 1 [(7,1,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 729 1093 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all743 : slots 19 39 1 [(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 39 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (37:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(39^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all743 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=37) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 37 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=37) t5 hx (by decide) (by omega)))
  obtain ⟨den2,dm2,po2⟩ := lift_dense start (by decide : 1 < 19) (dvd_refl 3225080691) res19 (by decide : 0 < (3225080691:ℕ)) (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 37) dm4 res37 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 37 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 39) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part0

namespace Part1

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 41, 57, 63, 81, 87, 93, 123, 133, 171, 189, 203, 217, 243, 261, 279, 287, 369, 399, 513, 551, 567, 589, 609, 651, 729, 779, 783, 837, 861, 899, 1107, 1189, 1197, 1271, 1539, 1653, 1701, 1767, 1827, 1953, 2337, 2349, 2511, 2583, 2697, 3321, 3567, 3591, 3813, 3857, 4123, 4617, 4959, 5103, 5301, 5453, 5481, 5859, 6293, 7011, 7047, 7533, 7749, 8091, 8323, 8897, 9963, 10701, 10773, 11439, 11571, 12369, 13851, 14877, 15903, 16359, 16443, 17081, 17577, 18879, 21033, 21141, 22591, 22599, 23247, 24149, 24273, 24969, 26691, 29889, 32103, 32319, 34317, 34713, 36859, 37107, 44631, 47709, 49077, 49329, 51243, 52731, 56637, 63099, 67773, 69741, 72447, 72819, 74907, 80073, 96309, 96957, 102951, 104139, 110577, 111321, 119567, 133893, 143127, 147231, 147987, 153729, 158137, 158193, 169043, 169911, 189297, 203319, 209223, 217341, 218457, 224721, 240219, 258013, 288927, 308853, 312417, 331731, 333963, 358701, 401679, 429381, 441693, 461187, 474411, 507129, 509733, 567891, 609957, 652023, 655371, 674163, 700321, 720657, 774039, 866781, 926559, 937251, 995193, 1001889, 1076103, 1325079, 1383561, 1423233, 1521387, 1529199, 1829871, 1956069, 2022489, 2100963, 2161971, 2322117, 2811753, 2985579, 3005667, 3228309, 3975237, 4150683, 4269699, 4564161, 4587597, 4902247, 5489613, 5868207, 6067467, 6302889, 6485913, 6966351, 8956737, 9684927, 12452049, 12809097, 13692483, 14706741, 16468839, 17604621, 18908667, 20899053, 26870211, 29054781, 38427291, 41077449, 44120223, 56726001, 62697159, 87164343, 115281873, 123232347, 132360669, 170178003, 188091477, 397082007, 510534009, 1191246021]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 3573738063 :=
  checked small middle 19 (3573738063/2) 79 3573738063 (by decide +kernel) (by decide +kernel)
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


lemma res19 : Rep 3573738063 19 37 :=
  rep_checked 3573738063 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 3573738063 29 47 :=
  rep_checked 3573738063 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 3573738063 31 76 :=
  rep_checked 3573738063 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 3573738063 41 59 :=
  rep_checked 3573738063 41 59 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 19 43 1 [] 3573738063 7051161600 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 19 43 1 [] 3573738063 7051161600 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 19 43 1 [] 146523260583 289265510400 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 19 43 1 [] 146523260583 289265510400 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 19 43 1 [] 6007453683903 11860053811200 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 19 43 1 [] 6007453683903 11860053811200 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 19 43 1 [] 246305601040023 486262374144000 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 19 43 1 [] 246305601040023 486262374144000 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 19 43 1 [] 10098529642640943 19936757507788800 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 19 43 1 [] 10098529642640943 19936757507788800 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 43 1 [(41,1,false)] 87164343 167884800 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 19 43 1 [(41,1,false)] 2702094633 5209675200 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 19 43 1 [(41,1,false)] 2702094633 5209675200 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 19 43 1 [(41,1,false)] 83764933623 161505177600 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 19 43 1 [(41,1,false)] 83764933623 161505177600 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 19 43 1 [(41,1,false)] 2596712942313 5006665752000 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 19 43 1 [(41,1,false)] 2596712942313 5006665752000 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 19 43 1 [(41,1,false)] 80498101211703 155206643558400 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 19 43 1 [(41,1,false)] 80498101211703 155206643558400 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 19 43 1 [(41,1,false)] 2495441137562793 4811405955556800 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 19 43 1 [(41,1,false)] 2495441137562793 4811405955556800 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 43 1 [(31,1,false),(41,1,false)] 2811753 5246400 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 19 43 1 [] 103638403827 204718725120 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 19 43 1 [] 103638403827 204718725120 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 43 1 [] 4249174556907 8398341985280 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 43 1 [] 4249174556907 8398341985280 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 19 43 1 [] 174216156833187 344336895651840 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 19 43 1 [] 174216156833187 344336895651840 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 43 1 [] 7142862430160667 14117817595980800 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 43 1 [] 7142862430160667 14117817595980800 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 43 1 [(41,1,false)] 2527765947 4874255360 = true := by
  rw [slots]
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 43 1 [(41,1,false)] 78360744357 151254236640 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 43 1 [(41,1,false)] 78360744357 151254236640 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 19 43 1 [(41,1,false)] 2429183075067 4689033656320 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 19 43 1 [(41,1,false)] 2429183075067 4689033656320 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 19 43 1 [(41,1,false)] 75304675327077 145360195666400 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 19 43 1 [(41,1,false)] 75304675327077 145360195666400 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 19 43 1 [(41,1,false)] 2334444935139387 4506166217978880 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 19 43 1 [(41,1,false)] 2334444935139387 4506166217978880 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 43 1 [(31,1,false),(41,1,false)] 81540837 152320480 = true := by
  rw [slots]
  refine next_exp block17 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 2364684273 4417468800 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 19 43 1 [(31,1,false),(41,1,false)] 2364684273 4417468800 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 68575843917 128106770080 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 19 43 1 [(31,1,false),(41,1,false)] 68575843917 128106770080 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 1988699473593 3715096507200 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 19 43 1 [(31,1,false),(41,1,false)] 1988699473593 3715096507200 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 57672284734197 107737798883680 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 19 43 1 [(31,1,false),(41,1,false)] 57672284734197 107737798883680 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 1672496257291713 3124396167801600 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 19 43 1 [(31,1,false),(41,1,false)] 1672496257291713 3124396167801600 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 96957 174880 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block16 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 19 43 1 [] 67901023197 134324628480 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 19 43 1 [] 67901023197 134324628480 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 43 1 [] 2783941951077 5510507973120 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 43 1 [] 2783941951077 5510507973120 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 19 43 1 [] 114141619994157 225934025103360 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 19 43 1 [] 114141619994157 225934025103360 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 19 43 1 [] 4679806419760437 9263298227443200 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 19 43 1 [] 4679806419760437 9263298227443200 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 43 1 [(41,1,false)] 1656122517 3198205440 = true := by
  rw [slots]
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 43 1 [(41,1,false)] 51339798027 99244312560 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 43 1 [(41,1,false)] 51339798027 99244312560 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 19 43 1 [(41,1,false)] 1591533738837 3076673633280 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 19 43 1 [(41,1,false)] 1591533738837 3076673633280 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 19 43 1 [(41,1,false)] 49337545903947 95376982575600 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 19 43 1 [(41,1,false)] 49337545903947 95376982575600 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 19 43 1 [(41,1,false)] 1529463923022357 2956686559787520 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 19 43 1 [(41,1,false)] 1529463923022357 2956686559787520 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 43 1 [(31,1,false),(41,1,false)] 53423307 99943920 = true := by
  rw [slots]
  refine next_exp block33 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 1549275903 2901705144 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 19 43 1 [(31,1,false),(41,1,false)] 1549275903 2901705144 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 44929001187 84152780640 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 19 43 1 [(31,1,false),(41,1,false)] 44929001187 84152780640 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 1302941034423 2440433970024 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 19 43 1 [(31,1,false),(41,1,false)] 1302941034423 2440433970024 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 37785289998267 70772588462160 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 19 43 1 [(31,1,false),(41,1,false)] 37785289998267 70772588462160 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 1095773409949743 2052405068734104 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 19 43 1 [(31,1,false),(41,1,false)] 1095773409949743 2052405068734104 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 1842183 3331464 = true := by
  rw [slots]
  refine next_exp block32 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 1015042833 1899196800 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 19 43 1 [(31,1,false),(41,1,false)] 1015042833 1899196800 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 29436242157 55140013760 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 19 43 1 [(31,1,false),(41,1,false)] 29436242157 55140013760 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 853651022553 1599123705600 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 19 43 1 [(31,1,false),(41,1,false)] 853651022553 1599123705600 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 24755879654037 46374650768960 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 19 43 1 [(31,1,false),(41,1,false)] 24755879654037 46374650768960 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 717920509967073 1344864935606400 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 19 43 1 [(31,1,false),(41,1,false)] 717920509967073 1344864935606400 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 35001477 63306560 = true := by
  rw [slots]
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 665028063 1202833384 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 665028063 1202833384 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 12635533197 22853843040 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 12635533197 22853843040 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 240075130743 434223026504 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 240075130743 434223026504 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 4561427484117 8250237512320 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 4561427484117 8250237512320 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 86667122198223 156754512742824 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 86667122198223 156754512742824 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 1646675321766237 2978335742122400 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 1646675321766237 2978335742122400 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 43 1 [(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 5103 8744 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block31 ?_
  refine next_exp block47 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 43 1 [(7,1,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 729 1093 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all743 : slots 19 43 1 [(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 43 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (41:ℕ)^t5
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
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all743 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=41) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 41 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=41) t5 hx (by decide) (by omega)))
  obtain ⟨den2,dm2,po2⟩ := lift_dense start (by decide : 1 < 19) (dvd_refl 3573738063) res19 (by decide : 0 < (3573738063:ℕ)) (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 41) dm4 res41 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 41 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 43) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part1

namespace Part2

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 47, 57, 63, 81, 87, 93, 133, 141, 171, 189, 203, 217, 243, 261, 279, 329, 399, 423, 513, 551, 567, 589, 609, 651, 729, 783, 837, 893, 899, 987, 1197, 1269, 1363, 1457, 1539, 1653, 1701, 1767, 1827, 1953, 2349, 2511, 2679, 2697, 2961, 3591, 3807, 3857, 4089, 4123, 4371, 4617, 4959, 5103, 5301, 5481, 5859, 6251, 6293, 7047, 7533, 8037, 8091, 8883, 9541, 10199, 10773, 11421, 11571, 12267, 12369, 13113, 13851, 14877, 15903, 16443, 17081, 17577, 18753, 18879, 21141, 22599, 24111, 24273, 25897, 26649, 27683, 28623, 30597, 32319, 34263, 34713, 36801, 37107, 39339, 42253, 44631, 47709, 49329, 51243, 52731, 56259, 56637, 72333, 72819, 77691, 79947, 83049, 85869, 91791, 96957, 104139, 110403, 111321, 118017, 119567, 126759, 133893, 143127, 147987, 153729, 158193, 168777, 169911, 181279, 193781, 216999, 218457, 233073, 239841, 249147, 257607, 275373, 295771, 312417, 331209, 333963, 354051, 358701, 380277, 401679, 429381, 461187, 506331, 509733, 543837, 581343, 650997, 655371, 699219, 747441, 772821, 802807, 826119, 887313, 937251, 993627, 1001889, 1062153, 1076103, 1140831, 1383561, 1518993, 1529199, 1631511, 1744029, 2097657, 2242323, 2318463, 2408421, 2478357, 2661939, 2811753, 3005667, 3228309, 3422493, 4150683, 4556979, 4587597, 4894533, 5232087, 5619649, 6292971, 6726969, 6955389, 7225263, 7435071, 7985817, 9684927, 10267479, 12452049, 14683599, 15696261, 16858947, 18878913, 20180907, 21675789, 23957451, 29054781, 30802437, 44050797, 47088783, 50576841, 65027367, 71872353, 87164343, 132152391, 141266349, 151730523, 195082101, 215617059, 455191569, 585246303, 1365574707]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 4096724121 :=
  checked small middle 19 (4096724121/2) 79 4096724121 (by decide +kernel) (by decide +kernel)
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


lemma res19 : Rep 4096724121 19 37 :=
  rep_checked 4096724121 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 4096724121 29 47 :=
  rep_checked 4096724121 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 4096724121 31 76 :=
  rep_checked 4096724121 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res47 : Rep 4096724121 47 65 :=
  rep_checked 4096724121 47 65 [1, 3, 7, 9, 19, 21, 27, 29] (fun i => ([0, 1, 49, 3, 4, 52, 53, 7, 8, 9, 10, 11, 12, 13, 61, 62, 16, 17, 65, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 19 49 1 [] 4096724121 8058470400 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 19 49 1 [] 4096724121 8058470400 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 19 49 1 [] 192546033687 378915993600 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 19 49 1 [] 192546033687 378915993600 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 19 49 1 [] 9049663583289 17809219584000 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 19 49 1 [] 9049663583289 17809219584000 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 19 49 1 [] 425334188414583 837033488332800 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 19 49 1 [] 425334188414583 837033488332800 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 49 1 [(47,1,false)] 87164343 167884800 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 19 49 1 [(47,1,false)] 2702094633 5209675200 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 19 49 1 [(47,1,false)] 2702094633 5209675200 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 19 49 1 [(47,1,false)] 83764933623 161505177600 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 19 49 1 [(47,1,false)] 83764933623 161505177600 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 19 49 1 [(47,1,false)] 2596712942313 5006665752000 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 19 49 1 [(47,1,false)] 2596712942313 5006665752000 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 19 49 1 [(47,1,false)] 80498101211703 155206643558400 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 19 49 1 [(47,1,false)] 80498101211703 155206643558400 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 19 49 1 [(47,1,false)] 2495441137562793 4811405955556800 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 19 49 1 [(47,1,false)] 2495441137562793 4811405955556800 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 49 1 [(31,1,false),(47,1,false)] 2811753 5246400 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 19 49 1 [(47,1,false)] 2527765947 4874255360 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 19 49 1 [(47,1,false)] 2527765947 4874255360 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 19 49 1 [(47,1,false)] 78360744357 151254236640 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 19 49 1 [(47,1,false)] 78360744357 151254236640 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 19 49 1 [(47,1,false)] 2429183075067 4689033656320 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 19 49 1 [(47,1,false)] 2429183075067 4689033656320 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 49 1 [(47,1,false)] 75304675327077 145360195666400 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 49 1 [(47,1,false)] 75304675327077 145360195666400 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 19 49 1 [(47,1,false)] 2334444935139387 4506166217978880 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 19 49 1 [(47,1,false)] 2334444935139387 4506166217978880 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 49 1 [(31,1,false),(47,1,false)] 81540837 152320480 = true := by
  rw [slots]
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 2364684273 4417468800 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 49 1 [(31,1,false),(47,1,false)] 2364684273 4417468800 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 68575843917 128106770080 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 49 1 [(31,1,false),(47,1,false)] 68575843917 128106770080 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 1988699473593 3715096507200 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 19 49 1 [(31,1,false),(47,1,false)] 1988699473593 3715096507200 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 57672284734197 107737798883680 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 19 49 1 [(31,1,false),(47,1,false)] 57672284734197 107737798883680 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 1672496257291713 3124396167801600 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 19 49 1 [(31,1,false),(47,1,false)] 1672496257291713 3124396167801600 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 96957 174880 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block15 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 19 49 1 [(47,1,false)] 1656122517 3198205440 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 19 49 1 [(47,1,false)] 1656122517 3198205440 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 19 49 1 [(47,1,false)] 51339798027 99244312560 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 19 49 1 [(47,1,false)] 51339798027 99244312560 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 19 49 1 [(47,1,false)] 1591533738837 3076673633280 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 19 49 1 [(47,1,false)] 1591533738837 3076673633280 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 19 49 1 [(47,1,false)] 49337545903947 95376982575600 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 19 49 1 [(47,1,false)] 49337545903947 95376982575600 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 19 49 1 [(47,1,false)] 1529463923022357 2956686559787520 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 19 49 1 [(47,1,false)] 1529463923022357 2956686559787520 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 49 1 [(31,1,false),(47,1,false)] 53423307 99943920 = true := by
  rw [slots]
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 1549275903 2901705144 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 19 49 1 [(31,1,false),(47,1,false)] 1549275903 2901705144 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 44929001187 84152780640 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 19 49 1 [(31,1,false),(47,1,false)] 44929001187 84152780640 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 1302941034423 2440433970024 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 49 1 [(31,1,false),(47,1,false)] 1302941034423 2440433970024 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 37785289998267 70772588462160 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 19 49 1 [(31,1,false),(47,1,false)] 37785289998267 70772588462160 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 19 49 1 [(31,1,false),(47,1,false)] 1095773409949743 2052405068734104 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 19 49 1 [(31,1,false),(47,1,false)] 1095773409949743 2052405068734104 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 1842183 3331464 = true := by
  rw [slots]
  refine next_exp block27 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 35001477 63306560 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 35001477 63306560 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 665028063 1202833384 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 665028063 1202833384 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 12635533197 22853843040 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 12635533197 22853843040 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 240075130743 434223026504 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 240075130743 434223026504 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 4561427484117 8250237512320 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 4561427484117 8250237512320 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 86667122198223 156754512742824 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 86667122198223 156754512742824 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 1646675321766237 2978335742122400 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 19 49 1 [(29,1,false),(31,1,false),(47,1,false)] 1646675321766237 2978335742122400 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 49 1 [(19,1,false),(29,1,false),(31,1,false),(47,1,false)] 5103 8744 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block26 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 49 1 [(7,1,true),(19,1,false),(29,1,false),(31,1,false),(47,1,false)] 729 1093 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all743 : slots 19 49 1 [(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(47,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(47,1,false)] 49 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 49 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (47:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(49^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (47:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all743 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=47) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 47 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 49 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=47) t5 hx (by decide) (by omega)))
  obtain ⟨den2,dm2,po2⟩ := lift_dense start (by decide : 1 < 19) (dvd_refl 4096724121) res19 (by decide : 0 < (4096724121:ℕ)) (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 47) dm4 res47 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 47 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 49) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part2

namespace Part3

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 37, 49, 57, 63, 81, 87, 93, 111, 133, 147, 171, 189, 203, 217, 243, 259, 261, 279, 333, 399, 441, 513, 551, 567, 589, 609, 651, 703, 729, 777, 783, 837, 899, 931, 999, 1073, 1147, 1197, 1323, 1421, 1519, 1539, 1653, 1701, 1767, 1813, 1827, 1953, 2109, 2331, 2349, 2511, 2697, 2793, 2997, 3219, 3441, 3591, 3857, 3969, 4123, 4263, 4557, 4617, 4921, 4959, 5103, 5301, 5439, 5481, 5859, 6293, 6327, 6993, 7047, 7511, 7533, 8029, 8091, 8379, 8991, 9657, 10323, 10773, 11571, 11907, 12369, 12789, 13671, 13851, 14763, 14877, 15903, 16317, 16443, 17081, 17577, 18879, 18981, 20387, 20979, 21141, 21793, 22533, 22599, 24087, 24273, 25137, 26973, 26999, 28861, 28971, 30969, 32319, 33263, 34447, 34713, 35721, 37107, 38367, 41013, 44051, 44289, 44631, 47709, 48951, 49329, 51243, 52577, 52731, 56203, 56637, 56943, 61161, 62937, 65379, 67599, 72261, 72819, 75411, 80997, 86583, 86913, 92907, 96957, 99789, 103341, 104139, 111321, 115101, 119567, 123039, 132153, 132867, 133893, 142709, 143127, 146853, 147987, 152551, 153729, 157731, 158193, 168609, 169911, 170829, 183483, 188811, 196137, 202797, 216783, 218457, 226233, 232841, 242991, 259749, 260739, 278721, 299367, 310023, 312417, 333963, 345303, 358701, 369117, 396459, 398601, 401679, 428127, 429381, 440559, 457653, 461187, 473193, 505827, 509733, 512487, 550449, 588411, 608391, 631997, 650349, 655371, 678699, 698523, 728973, 779247, 782217, 836163, 836969, 898101, 930069, 937251, 998963, 1001889, 1035909, 1067857, 1076103, 1107351, 1189377, 1195803, 1284381, 1321677, 1372959, 1383561, 1419579, 1517481, 1529199, 1629887, 1651347, 1765233, 1825173, 1895991, 1951047, 2095569, 2186919, 2337741, 2510907, 2694303, 2790207, 2811753, 2996889, 3005667, 3203571, 3228309, 3568131, 3587409, 3853143, 4118877, 4150683, 4258737, 4423979, 4552443, 4587597, 4889661, 4954041, 5295699, 5475519, 5687973, 5853141, 6286707, 6560757, 7013223, 7532721, 8082909, 8370621, 8990667, 9610713, 9684927, 10704393, 11559429, 12356631, 12452049, 12776211, 13271937, 13657329, 14668983, 14862123, 15887097, 17063919, 18860121, 19682271, 21039669, 22598163, 24248727, 25111863, 26972001, 28832139, 29054781, 30967853, 32113179, 34678287, 37069893, 38328633, 39815811, 40971987, 44006949, 51191757, 56580363, 67794489, 80916003, 86496417, 87164343, 92903559, 104034861, 111209679, 119447433, 132020847, 153575271, 169741089, 203383467, 242748009, 259489251, 278710677, 358342299, 396062541, 460725813, 610150401, 728244027, 778467753, 836132031, 1075026897, 1188187623, 2508396093, 3225080691, 7525188279]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 22575564837 :=
  checked small middle 19 (22575564837/2) 79 22575564837 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 22575564837 7 13 :=
  rep_checked 22575564837 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 22575564837 19 37 :=
  rep_checked 22575564837 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 22575564837 29 47 :=
  rep_checked 22575564837 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 22575564837 31 76 :=
  rep_checked 22575564837 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 22575564837 37 79 :=
  rep_checked 22575564837 37 79 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 39, 3, 4, 79, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma all743 : slots 19 39 1 [(3,6,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1 1 = true := by
  decide +kernel



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 39 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (37:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(39^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all743 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=37) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 37 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=37) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 22575564837) res7 (by decide : 0 < (22575564837:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 37) dm4 res37 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 37 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 39) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part3

namespace Part4

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 41, 49, 57, 63, 81, 87, 93, 123, 133, 147, 171, 189, 203, 217, 243, 261, 279, 287, 369, 399, 441, 513, 551, 567, 589, 609, 651, 729, 779, 783, 837, 861, 899, 931, 1107, 1189, 1197, 1271, 1323, 1421, 1519, 1539, 1653, 1701, 1767, 1827, 1953, 2009, 2337, 2349, 2511, 2583, 2697, 2793, 3321, 3567, 3591, 3813, 3857, 3969, 4123, 4263, 4557, 4617, 4959, 5103, 5301, 5453, 5481, 5859, 6027, 6293, 7011, 7047, 7533, 7749, 8091, 8323, 8379, 8897, 9963, 10701, 10773, 11439, 11571, 11907, 12369, 12789, 13671, 13851, 14877, 15903, 16359, 16443, 17081, 17577, 18081, 18879, 21033, 21141, 22591, 22599, 23247, 24149, 24273, 24969, 25137, 26691, 26999, 28861, 29889, 32103, 32319, 34317, 34713, 35721, 36859, 37107, 38171, 38367, 41013, 44051, 44631, 47709, 49077, 49329, 51243, 52731, 54243, 56637, 58261, 62279, 63099, 67773, 69741, 72447, 72819, 74907, 75411, 80073, 80997, 86583, 96309, 96957, 102951, 104139, 110577, 111321, 114513, 115101, 119567, 123039, 132153, 133893, 143127, 147231, 147987, 153729, 158137, 158193, 162729, 169043, 169911, 174783, 186837, 189297, 203319, 209223, 217341, 218457, 224721, 226233, 240219, 242991, 258013, 259749, 288927, 308853, 312417, 331731, 333963, 343539, 345303, 358701, 369117, 396459, 401679, 429381, 441693, 461187, 474411, 488187, 507129, 509733, 524349, 560511, 567891, 609957, 652023, 655371, 674163, 678699, 700321, 720657, 728973, 774039, 779247, 836969, 866781, 926559, 937251, 995193, 1001889, 1030617, 1035909, 1076103, 1106959, 1107351, 1183301, 1189377, 1325079, 1383561, 1423233, 1464561, 1521387, 1529199, 1573047, 1681533, 1806091, 1829871, 1956069, 2022489, 2100963, 2161971, 2186919, 2322117, 2337741, 2510907, 2811753, 2985579, 3005667, 3091851, 3228309, 3320877, 3549903, 3568131, 3975237, 4150683, 4269699, 4564161, 4587597, 4719141, 4902247, 5044599, 5418273, 5489613, 5868207, 6067467, 6302889, 6485913, 6560757, 6966351, 7013223, 7532721, 8956737, 9275553, 9684927, 9962631, 10649709, 10704393, 12452049, 12809097, 13692483, 14157423, 14706741, 15133797, 16254819, 16468839, 17604621, 18908667, 19682271, 20899053, 21039669, 22598163, 26870211, 27826659, 29054781, 29887893, 31949127, 32113179, 34315729, 38427291, 41077449, 42472269, 44120223, 45401391, 48764457, 56726001, 62697159, 67794489, 87164343, 89663679, 95847381, 102947187, 115281873, 123232347, 132360669, 146293371, 170178003, 188091477, 203383467, 268991037, 287542143, 308841561, 397082007, 438880113, 510534009, 610150401, 806973111, 862626429, 926524683, 1191246021, 1316640339, 2779574049, 3573738063, 8338722147]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 25016166441 :=
  checked small middle 19 (25016166441/2) 79 25016166441 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 25016166441 7 13 :=
  rep_checked 25016166441 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 25016166441 19 37 :=
  rep_checked 25016166441 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 25016166441 29 47 :=
  rep_checked 25016166441 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 25016166441 31 76 :=
  rep_checked 25016166441 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 25016166441 41 59 :=
  rep_checked 25016166441 41 59 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma all743 : slots 19 43 1 [(3,6,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1 1 = true := by
  decide +kernel



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 43 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (41:ℕ)^t5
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
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all743 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=41) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 41 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=41) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 25016166441) res7 (by decide : 0 < (25016166441:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 41) dm4 res41 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 41 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 43) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part4

namespace Part5

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 49, 57, 63, 81, 87, 93, 133, 147, 171, 189, 203, 217, 243, 261, 279, 399, 441, 513, 551, 567, 589, 609, 651, 729, 783, 837, 899, 931, 1197, 1323, 1421, 1519, 1539, 1653, 1701, 1767, 1827, 1953, 2349, 2511, 2697, 2793, 3591, 3857, 3969, 4123, 4263, 4557, 4617, 4959, 5103, 5301, 5481, 5859, 6293, 7047, 7533, 8091, 8379, 10773, 11571, 11907, 12369, 12789, 13671, 13851, 14877, 15903, 16443, 17081, 17577, 18879, 21141, 22599, 24273, 25137, 26999, 28861, 32319, 34713, 35721, 37107, 38367, 41013, 44051, 44631, 47709, 49329, 51243, 52731, 56637, 72819, 75411, 80997, 86583, 96957, 104139, 111321, 115101, 119567, 123039, 132153, 133893, 143127, 147987, 153729, 158193, 169911, 218457, 226233, 242991, 259749, 312417, 333963, 345303, 358701, 369117, 396459, 401679, 429381, 461187, 509733, 655371, 678699, 728973, 779247, 836969, 937251, 1001889, 1035909, 1076103, 1107351, 1189377, 1383561, 1529199, 2186919, 2337741, 2510907, 2811753, 3005667, 3228309, 3568131, 4150683, 4587597, 6560757, 7013223, 7532721, 9684927, 10704393, 12452049, 19682271, 21039669, 22598163, 29054781, 32113179, 67794489, 87164343, 203383467]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 610150401 :=
  checked small middle 19 (610150401/2) 79 610150401 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 610150401 7 13 :=
  rep_checked 610150401 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 610150401 19 37 :=
  rep_checked 610150401 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 610150401 29 47 :=
  rep_checked 610150401 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 610150401 31 76 :=
  rep_checked 610150401 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row6 : Tile (screen (nextPrime 19 1 610150401 1196179200) 45 8 = true) := ⟨by decide +kernel⟩
lemma row6 : screen (nextPrime 19 1 610150401 1196179200) 45 8 = true := tile_row6.h

set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 55 774 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 32337971253 64593676800) 55 774 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 829 34 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 19 0 32337971253 64593676800) 829 34 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 863 48 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (nextPrime 19 0 32337971253 64593676800) 863 48 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 911 50 = true) := ⟨by decide +kernel⟩
lemma row10 : screen (nextPrime 19 0 32337971253 64593676800) 911 50 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 961 48 = true) := ⟨by decide +kernel⟩
lemma row11 : screen (nextPrime 19 0 32337971253 64593676800) 961 48 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
def tile_row12 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1009 42 = true) := ⟨by decide +kernel⟩
lemma row12 : screen (nextPrime 19 0 32337971253 64593676800) 1009 42 = true := tile_row12.h

set_option maxHeartbeats 6400000 in
def tile_row13 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1051 46 = true) := ⟨by decide +kernel⟩
lemma row13 : screen (nextPrime 19 0 32337971253 64593676800) 1051 46 = true := tile_row13.h

set_option maxHeartbeats 6400000 in
def tile_row14 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1097 66 = true) := ⟨by decide +kernel⟩
lemma row14 : screen (nextPrime 19 0 32337971253 64593676800) 1097 66 = true := tile_row14.h

set_option maxHeartbeats 6400000 in
def tile_row15 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1163 66 = true) := ⟨by decide +kernel⟩
lemma row15 : screen (nextPrime 19 0 32337971253 64593676800) 1163 66 = true := tile_row15.h

set_option maxHeartbeats 6400000 in
def tile_row16 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1229 72 = true) := ⟨by decide +kernel⟩
lemma row16 : screen (nextPrime 19 0 32337971253 64593676800) 1229 72 = true := tile_row16.h

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1301 102 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 19 0 32337971253 64593676800) 1301 102 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1403 108 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 19 0 32337971253 64593676800) 1403 108 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
def tile_row19 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1511 126 = true) := ⟨by decide +kernel⟩
lemma row19 : screen (nextPrime 19 0 32337971253 64593676800) 1511 126 = true := tile_row19.h

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1637 210 = true) := ⟨by decide +kernel⟩
lemma row20 : screen (nextPrime 19 0 32337971253 64593676800) 1637 210 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
def tile_row21 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 1847 444 = true) := ⟨by decide +kernel⟩
lemma row21 : screen (nextPrime 19 0 32337971253 64593676800) 1847 444 = true := tile_row21.h

set_option maxHeartbeats 6400000 in
def tile_row22 : Tile (screen (nextPrime 19 0 32337971253 64593676800) 2291 68 = true) := ⟨by decide +kernel⟩
lemma row22 : screen (nextPrime 19 0 32337971253 64593676800) 2291 68 = true := tile_row22.h

set_option maxHeartbeats 6400000 in
lemma row23 : scan 19 1 55 32337971253 64593676800 = true := by
  exact many_cert (L:=2358) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1108) (n:=1196) (window_cat (m:=906) (n:=202) (window_cat (m:=808) (n:=98) (window_cat (m:=774) (n:=34) row7 row8) (window_cat (m:=48) (n:=50) row9 row10)) (window_cat (m:=90) (n:=112) (window_cat (m:=48) (n:=42) row11 row12) (window_cat (m:=46) (n:=66) row13 row14))) (window_cat (m:=348) (n:=848) (window_cat (m:=138) (n:=210) (window_cat (m:=66) (n:=72) row15 row16) (window_cat (m:=102) (n:=108) row17 row18)) (window_cat (m:=336) (n:=512) (window_cat (m:=126) (n:=210) row19 row20) (window_cat (m:=444) (n:=68) row21 row22))))

set_option maxHeartbeats 6400000 in
def tile_row24 : Tile (scan 19 1 55 1713912476409 3424661049600 = true) := ⟨by decide +kernel⟩
lemma row24 : scan 19 1 55 1713912476409 3424661049600 = true := tile_row24.h

set_option maxHeartbeats 6400000 in
def tile_row25 : Tile (scan 19 1 55 90837361249677 181508231808000 = true) := ⟨by decide +kernel⟩
lemma row25 : scan 19 1 55 90837361249677 181508231808000 = true := tile_row25.h

set_option maxHeartbeats 6400000 in
def tile_row26 : Tile (scan 19 1 55 4814380146232881 9619937482003200 = true) := ⟨by decide +kernel⟩
lemma row26 : scan 19 1 55 4814380146232881 9619937482003200 = true := tile_row26.h

set_option maxHeartbeats 6400000 in
lemma row27 : nextPrime 19 1 610150401 1196179200 53 = true := by
  unfold nextPrime
  refine next_exp row23 ?_
  refine next_exp row24 ?_
  refine next_exp row25 ?_
  refine next_exp row26 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row28 : screen (nextPrime 19 1 610150401 1196179200) 53 1 = true := by
  exact window_one row27

set_option maxHeartbeats 6400000 in
def tile_row29 : Tile (screen (nextPrime 19 1 610150401 1196179200) 54 5 = true) := ⟨by decide +kernel⟩
lemma row29 : screen (nextPrime 19 1 610150401 1196179200) 54 5 = true := tile_row29.h

set_option maxHeartbeats 6400000 in
def tile_row30 : Tile (screen (nextPrime 19 0 35998873659 71770752000) 61 288 = true) := ⟨by decide +kernel⟩
lemma row30 : screen (nextPrime 19 0 35998873659 71770752000) 61 288 = true := tile_row30.h

set_option maxHeartbeats 6400000 in
def tile_row31 : Tile (screen (nextPrime 19 0 35998873659 71770752000) 349 52 = true) := ⟨by decide +kernel⟩
lemma row31 : screen (nextPrime 19 0 35998873659 71770752000) 349 52 = true := tile_row31.h

set_option maxHeartbeats 6400000 in
def tile_row32 : Tile (screen (nextPrime 19 0 35998873659 71770752000) 401 162 = true) := ⟨by decide +kernel⟩
lemma row32 : screen (nextPrime 19 0 35998873659 71770752000) 401 162 = true := tile_row32.h

set_option maxHeartbeats 6400000 in
def tile_row33 : Tile (screen (nextPrime 19 0 35998873659 71770752000) 563 389 = true) := ⟨by decide +kernel⟩
lemma row33 : screen (nextPrime 19 0 35998873659 71770752000) 563 389 = true := tile_row33.h

set_option maxHeartbeats 6400000 in
lemma row34 : scan 19 1 61 35998873659 71770752000 = true := by
  exact many_cert (L:=951) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=340) (n:=551) (window_cat (m:=288) (n:=52) row30 row31) (window_cat (m:=162) (n:=389) row32 row33))

set_option maxHeartbeats 6400000 in
def tile_row35 : Tile (scan 19 1 61 2123933545881 4235670547200 = true) := ⟨by decide +kernel⟩
lemma row35 : scan 19 1 61 2123933545881 4235670547200 = true := tile_row35.h

set_option maxHeartbeats 6400000 in
def tile_row36 : Tile (scan 19 1 61 125312079206979 249905758464000 = true) := ⟨by decide +kernel⟩
lemma row36 : scan 19 1 61 125312079206979 249905758464000 = true := tile_row36.h

set_option maxHeartbeats 6400000 in
lemma row37 : nextPrime 19 1 610150401 1196179200 59 = true := by
  unfold nextPrime
  refine next_exp row34 ?_
  refine next_exp row35 ?_
  refine next_exp row36 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row38 : screen (nextPrime 19 1 610150401 1196179200) 59 1 = true := by
  exact window_one row37

set_option maxHeartbeats 6400000 in
def tile_row39 : Tile (screen (nextPrime 19 1 610150401 1196179200) 60 1 = true) := ⟨by decide +kernel⟩
lemma row39 : screen (nextPrime 19 1 610150401 1196179200) 60 1 = true := tile_row39.h

set_option maxHeartbeats 6400000 in
def tile_row40 : Tile (screen (nextPrime 19 0 37219174461 74163110400) 63 220 = true) := ⟨by decide +kernel⟩
lemma row40 : screen (nextPrime 19 0 37219174461 74163110400) 63 220 = true := tile_row40.h

set_option maxHeartbeats 6400000 in
def tile_row41 : Tile (screen (nextPrime 19 0 37219174461 74163110400) 283 64 = true) := ⟨by decide +kernel⟩
lemma row41 : screen (nextPrime 19 0 37219174461 74163110400) 283 64 = true := tile_row41.h

set_option maxHeartbeats 6400000 in
def tile_row42 : Tile (screen (nextPrime 19 0 37219174461 74163110400) 347 210 = true) := ⟨by decide +kernel⟩
lemma row42 : screen (nextPrime 19 0 37219174461 74163110400) 347 210 = true := tile_row42.h

set_option maxHeartbeats 6400000 in
def tile_row43 : Tile (screen (nextPrime 19 0 37219174461 74163110400) 557 255 = true) := ⟨by decide +kernel⟩
lemma row43 : screen (nextPrime 19 0 37219174461 74163110400) 557 255 = true := tile_row43.h

set_option maxHeartbeats 6400000 in
lemma row44 : scan 19 1 63 37219174461 74163110400 = true := by
  exact many_cert (L:=811) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=284) (n:=465) (window_cat (m:=220) (n:=64) row40 row41) (window_cat (m:=210) (n:=255) row42 row43))

set_option maxHeartbeats 6400000 in
def tile_row45 : Tile (scan 19 1 63 2270369642121 4525145913600 = true) := ⟨by decide +kernel⟩
lemma row45 : scan 19 1 63 2270369642121 4525145913600 = true := tile_row45.h

set_option maxHeartbeats 6400000 in
def tile_row46 : Tile (scan 19 1 63 138492548169381 276035096908800 = true) := ⟨by decide +kernel⟩
lemma row46 : scan 19 1 63 138492548169381 276035096908800 = true := tile_row46.h

set_option maxHeartbeats 6400000 in
lemma row47 : nextPrime 19 1 610150401 1196179200 61 = true := by
  unfold nextPrime
  refine next_exp row44 ?_
  refine next_exp row45 ?_
  refine next_exp row46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row48 : screen (nextPrime 19 1 610150401 1196179200) 61 1 = true := by
  exact window_one row47

set_option maxHeartbeats 6400000 in
def tile_row49 : Tile (screen (nextPrime 19 1 610150401 1196179200) 62 5 = true) := ⟨by decide +kernel⟩
lemma row49 : screen (nextPrime 19 1 610150401 1196179200) 62 5 = true := tile_row49.h

set_option maxHeartbeats 6400000 in
def tile_row50 : Tile (screen (nextPrime 19 0 40880076867 81340185600) 69 164 = true) := ⟨by decide +kernel⟩
lemma row50 : screen (nextPrime 19 0 40880076867 81340185600) 69 164 = true := tile_row50.h

set_option maxHeartbeats 6400000 in
def tile_row51 : Tile (screen (nextPrime 19 0 40880076867 81340185600) 233 338 = true) := ⟨by decide +kernel⟩
lemma row51 : screen (nextPrime 19 0 40880076867 81340185600) 233 338 = true := tile_row51.h

set_option maxHeartbeats 6400000 in
def tile_row52 : Tile (screen (nextPrime 19 0 40880076867 81340185600) 571 14 = true) := ⟨by decide +kernel⟩
lemma row52 : screen (nextPrime 19 0 40880076867 81340185600) 571 14 = true := tile_row52.h

set_option maxHeartbeats 6400000 in
lemma row53 : scan 19 1 69 40880076867 81340185600 = true := by
  exact many_cert (L:=584) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=164) (n:=352) row50 (window_cat (m:=338) (n:=14) row51 row52))

set_option maxHeartbeats 6400000 in
def tile_row54 : Tile (scan 19 1 69 2738965150089 5450988614400 = true) := ⟨by decide +kernel⟩
lemma row54 : scan 19 1 69 2738965150089 5450988614400 = true := tile_row54.h

set_option maxHeartbeats 6400000 in
def tile_row55 : Tile (scan 19 1 69 183510665055963 365217433344000 = true) := ⟨by decide +kernel⟩
lemma row55 : scan 19 1 69 183510665055963 365217433344000 = true := tile_row55.h

set_option maxHeartbeats 6400000 in
lemma row56 : nextPrime 19 1 610150401 1196179200 67 = true := by
  unfold nextPrime
  refine next_exp row53 ?_
  refine next_exp row54 ?_
  refine next_exp row55 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row57 : screen (nextPrime 19 1 610150401 1196179200) 67 1 = true := by
  exact window_one row56

set_option maxHeartbeats 6400000 in
def tile_row58 : Tile (screen (nextPrime 19 1 610150401 1196179200) 68 3 = true) := ⟨by decide +kernel⟩
lemma row58 : screen (nextPrime 19 1 610150401 1196179200) 68 3 = true := tile_row58.h

set_option maxHeartbeats 6400000 in
def tile_row59 : Tile (screen (nextPrime 19 0 43320678471 86124902400) 73 124 = true) := ⟨by decide +kernel⟩
lemma row59 : screen (nextPrime 19 0 43320678471 86124902400) 73 124 = true := tile_row59.h

set_option maxHeartbeats 6400000 in
def tile_row60 : Tile (screen (nextPrime 19 0 43320678471 86124902400) 197 307 = true) := ⟨by decide +kernel⟩
lemma row60 : screen (nextPrime 19 0 43320678471 86124902400) 197 307 = true := tile_row60.h

set_option maxHeartbeats 6400000 in
lemma row61 : scan 19 1 73 43320678471 86124902400 = true := by
  exact many_cert (L:=503) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=124) (n:=307) row59 row60)

set_option maxHeartbeats 6400000 in
def tile_row62 : Tile (scan 19 1 73 3075768171441 6116064249600 = true) := ⟨by decide +kernel⟩
lemma row62 : scan 19 1 73 3075768171441 6116064249600 = true := tile_row62.h

set_option maxHeartbeats 6400000 in
def tile_row63 : Tile (scan 19 1 73 218379540172311 434241757900800 = true) := ⟨by decide +kernel⟩
lemma row63 : scan 19 1 73 218379540172311 434241757900800 = true := tile_row63.h

set_option maxHeartbeats 6400000 in
lemma row64 : nextPrime 19 1 610150401 1196179200 71 = true := by
  unfold nextPrime
  refine next_exp row61 ?_
  refine next_exp row62 ?_
  refine next_exp row63 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 19 1 610150401 1196179200) 71 1 = true := by
  exact window_one row64

set_option maxHeartbeats 6400000 in
def tile_row66 : Tile (screen (nextPrime 19 1 610150401 1196179200) 72 1 = true) := ⟨by decide +kernel⟩
lemma row66 : screen (nextPrime 19 1 610150401 1196179200) 72 1 = true := tile_row66.h

set_option maxHeartbeats 6400000 in
def tile_row67 : Tile (screen (nextPrime 19 0 44540979273 88517260800) 75 116 = true) := ⟨by decide +kernel⟩
lemma row67 : screen (nextPrime 19 0 44540979273 88517260800) 75 116 = true := tile_row67.h

set_option maxHeartbeats 6400000 in
def tile_row68 : Tile (screen (nextPrime 19 0 44540979273 88517260800) 191 283 = true) := ⟨by decide +kernel⟩
lemma row68 : screen (nextPrime 19 0 44540979273 88517260800) 191 283 = true := tile_row68.h

set_option maxHeartbeats 6400000 in
lemma row69 : scan 19 1 75 44540979273 88517260800 = true := by
  exact many_cert (L:=473) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=116) (n:=283) row67 row68)

set_option maxHeartbeats 6400000 in
def tile_row70 : Tile (scan 19 1 75 3251491486929 6462956217600 = true) := ⟨by decide +kernel⟩
lemma row70 : scan 19 1 75 3251491486929 6462956217600 = true := tile_row70.h

set_option maxHeartbeats 6400000 in
def tile_row71 : Tile (scan 19 1 75 237358878545817 471797000064000 = true) := ⟨by decide +kernel⟩
lemma row71 : scan 19 1 75 237358878545817 471797000064000 = true := tile_row71.h

set_option maxHeartbeats 6400000 in
lemma row72 : nextPrime 19 1 610150401 1196179200 73 = true := by
  unfold nextPrime
  refine next_exp row69 ?_
  refine next_exp row70 ?_
  refine next_exp row71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row73 : screen (nextPrime 19 1 610150401 1196179200) 73 1 = true := by
  exact window_one row72

set_option maxHeartbeats 6400000 in
def tile_row74 : Tile (screen (nextPrime 19 1 610150401 1196179200) 74 5 = true) := ⟨by decide +kernel⟩
lemma row74 : screen (nextPrime 19 1 610150401 1196179200) 74 5 = true := tile_row74.h

set_option maxHeartbeats 6400000 in
def tile_row75 : Tile (screen (nextPrime 19 0 48201881679 95694336000) 81 92 = true) := ⟨by decide +kernel⟩
lemma row75 : screen (nextPrime 19 0 48201881679 95694336000) 81 92 = true := tile_row75.h

set_option maxHeartbeats 6400000 in
def tile_row76 : Tile (screen (nextPrime 19 0 48201881679 95694336000) 173 235 = true) := ⟨by decide +kernel⟩
lemma row76 : screen (nextPrime 19 0 48201881679 95694336000) 173 235 = true := tile_row76.h

set_option maxHeartbeats 6400000 in
lemma row77 : scan 19 1 81 48201881679 95694336000 = true := by
  exact many_cert (L:=407) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=92) (n:=235) row75 row76)

set_option maxHeartbeats 6400000 in
def tile_row78 : Tile (scan 19 1 81 3807948652641 7561048723200 = true) := ⟨by decide +kernel⟩
lemma row78 : scan 19 1 81 3807948652641 7561048723200 = true := tile_row78.h

set_option maxHeartbeats 6400000 in
def tile_row79 : Tile (scan 19 1 81 300827943558639 597324045312000 = true) := ⟨by decide +kernel⟩
lemma row79 : scan 19 1 81 300827943558639 597324045312000 = true := tile_row79.h

set_option maxHeartbeats 6400000 in
lemma row80 : nextPrime 19 1 610150401 1196179200 79 = true := by
  unfold nextPrime
  refine next_exp row77 ?_
  refine next_exp row78 ?_
  refine next_exp row79 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row81 : screen (nextPrime 19 1 610150401 1196179200) 79 1 = true := by
  exact window_one row80

set_option maxHeartbeats 6400000 in
def tile_row82 : Tile (screen (nextPrime 19 1 610150401 1196179200) 80 3 = true) := ⟨by decide +kernel⟩
lemma row82 : screen (nextPrime 19 1 610150401 1196179200) 80 3 = true := tile_row82.h

set_option maxHeartbeats 6400000 in
def tile_row83 : Tile (screen (nextPrime 19 0 50642483283 100479052800) 85 88 = true) := ⟨by decide +kernel⟩
lemma row83 : screen (nextPrime 19 0 50642483283 100479052800) 85 88 = true := tile_row83.h

set_option maxHeartbeats 6400000 in
def tile_row84 : Tile (screen (nextPrime 19 0 50642483283 100479052800) 173 205 = true) := ⟨by decide +kernel⟩
lemma row84 : screen (nextPrime 19 0 50642483283 100479052800) 173 205 = true := tile_row84.h

set_option maxHeartbeats 6400000 in
lemma row85 : scan 19 1 85 50642483283 100479052800 = true := by
  exact many_cert (L:=377) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=88) (n:=205) row83 row84)

set_option maxHeartbeats 6400000 in
def tile_row86 : Tile (scan 19 1 85 4203326112489 8340957561600 = true) := ⟨by decide +kernel⟩
lemma row86 : scan 19 1 85 4203326112489 8340957561600 = true := tile_row86.h

set_option maxHeartbeats 6400000 in
def tile_row87 : Tile (scan 19 1 85 348876067336587 692300673792000 = true) := ⟨by decide +kernel⟩
lemma row87 : scan 19 1 85 348876067336587 692300673792000 = true := tile_row87.h

set_option maxHeartbeats 6400000 in
lemma row88 : nextPrime 19 1 610150401 1196179200 83 = true := by
  unfold nextPrime
  refine next_exp row85 ?_
  refine next_exp row86 ?_
  refine next_exp row87 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row89 : screen (nextPrime 19 1 610150401 1196179200) 83 1 = true := by
  exact window_one row88

set_option maxHeartbeats 6400000 in
def tile_row90 : Tile (screen (nextPrime 19 1 610150401 1196179200) 84 5 = true) := ⟨by decide +kernel⟩
lemma row90 : screen (nextPrime 19 1 610150401 1196179200) 84 5 = true := tile_row90.h

set_option maxHeartbeats 6400000 in
def tile_row91 : Tile (scan 19 1 91 54303385689 107656128000 = true) := ⟨by decide +kernel⟩
lemma row91 : scan 19 1 91 54303385689 107656128000 = true := tile_row91.h

set_option maxHeartbeats 6400000 in
def tile_row92 : Tile (scan 19 1 91 4833001326321 9582591571200 = true) := ⟨by decide +kernel⟩
lemma row92 : scan 19 1 91 4833001326321 9582591571200 = true := tile_row92.h

set_option maxHeartbeats 6400000 in
def tile_row93 : Tile (scan 19 1 91 430137118042569 852851846016000 = true) := ⟨by decide +kernel⟩
lemma row93 : scan 19 1 91 430137118042569 852851846016000 = true := tile_row93.h

set_option maxHeartbeats 6400000 in
lemma row94 : nextPrime 19 1 610150401 1196179200 89 = true := by
  unfold nextPrime
  refine next_exp row91 ?_
  refine next_exp row92 ?_
  refine next_exp row93 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row95 : screen (nextPrime 19 1 610150401 1196179200) 89 1 = true := by
  exact window_one row94

set_option maxHeartbeats 6400000 in
def tile_row96 : Tile (screen (nextPrime 19 1 610150401 1196179200) 90 7 = true) := ⟨by decide +kernel⟩
lemma row96 : screen (nextPrime 19 1 610150401 1196179200) 90 7 = true := tile_row96.h

set_option maxHeartbeats 6400000 in
def tile_row97 : Tile (screen (nextPrime 19 0 59184588897 117225561600) 99 64 = true) := ⟨by decide +kernel⟩
lemma row97 : screen (nextPrime 19 0 59184588897 117225561600) 99 64 = true := tile_row97.h

set_option maxHeartbeats 6400000 in
def tile_row98 : Tile (screen (nextPrime 19 0 59184588897 117225561600) 163 148 = true) := ⟨by decide +kernel⟩
lemma row98 : screen (nextPrime 19 0 59184588897 117225561600) 163 148 = true := tile_row98.h

set_option maxHeartbeats 6400000 in
lemma row99 : scan 19 1 99 59184588897 117225561600 = true := by
  exact many_cert (L:=310) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=64) (n:=148) row97 row98)

set_option maxHeartbeats 6400000 in
def tile_row100 : Tile (scan 19 1 99 5740905123009 11372075654400 = true) := ⟨by decide +kernel⟩
lemma row100 : scan 19 1 99 5740905123009 11372075654400 = true := tile_row100.h

set_option maxHeartbeats 6400000 in
def tile_row101 : Tile (scan 19 1 99 556867796931873 1103092534656000 = true) := ⟨by decide +kernel⟩
lemma row101 : scan 19 1 99 556867796931873 1103092534656000 = true := tile_row101.h

set_option maxHeartbeats 6400000 in
lemma row102 : nextPrime 19 1 610150401 1196179200 97 = true := by
  unfold nextPrime
  refine next_exp row99 ?_
  refine next_exp row100 ?_
  refine next_exp row101 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row103 : screen (nextPrime 19 1 610150401 1196179200) 97 1 = true := by
  exact window_one row102

set_option maxHeartbeats 6400000 in
def tile_row104 : Tile (screen (nextPrime 19 1 610150401 1196179200) 98 3 = true) := ⟨by decide +kernel⟩
lemma row104 : screen (nextPrime 19 1 610150401 1196179200) 98 3 = true := tile_row104.h

set_option maxHeartbeats 6400000 in
def tile_row105 : Tile (scan 19 1 103 61625190501 122010278400 = true) := ⟨by decide +kernel⟩
lemma row105 : scan 19 1 103 61625190501 122010278400 = true := tile_row105.h

set_option maxHeartbeats 6400000 in
def tile_row106 : Tile (scan 19 1 103 6224144240601 12324234297600 = true) := ⟨by decide +kernel⟩
lemma row106 : scan 19 1 103 6224144240601 12324234297600 = true := tile_row106.h

set_option maxHeartbeats 6400000 in
def tile_row107 : Tile (scan 19 1 103 628638568300701 1244748860236800 = true) := ⟨by decide +kernel⟩
lemma row107 : scan 19 1 103 628638568300701 1244748860236800 = true := tile_row107.h

set_option maxHeartbeats 6400000 in
lemma row108 : nextPrime 19 1 610150401 1196179200 101 = true := by
  unfold nextPrime
  refine next_exp row105 ?_
  refine next_exp row106 ?_
  refine next_exp row107 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row109 : screen (nextPrime 19 1 610150401 1196179200) 101 1 = true := by
  exact window_one row108

set_option maxHeartbeats 6400000 in
def tile_row110 : Tile (screen (nextPrime 19 1 610150401 1196179200) 102 5 = true) := ⟨by decide +kernel⟩
lemma row110 : screen (nextPrime 19 1 610150401 1196179200) 102 5 = true := tile_row110.h

set_option maxHeartbeats 6400000 in
def tile_row111 : Tile (screen (nextPrime 19 1 610150401 1196179200) 107 2 = true) := ⟨by decide +kernel⟩
lemma row111 : screen (nextPrime 19 1 610150401 1196179200) 107 2 = true := tile_row111.h

set_option maxHeartbeats 6400000 in
def tile_row112 : Tile (screen (nextPrime 19 1 610150401 1196179200) 109 4 = true) := ⟨by decide +kernel⟩
lemma row112 : screen (nextPrime 19 1 610150401 1196179200) 109 4 = true := tile_row112.h

set_option maxHeartbeats 6400000 in
def tile_row113 : Tile (screen (nextPrime 19 1 610150401 1196179200) 113 18 = true) := ⟨by decide +kernel⟩
lemma row113 : screen (nextPrime 19 1 610150401 1196179200) 113 18 = true := tile_row113.h

set_option maxHeartbeats 6400000 in
def tile_row114 : Tile (screen (nextPrime 19 1 610150401 1196179200) 131 32 = true) := ⟨by decide +kernel⟩
lemma row114 : screen (nextPrime 19 1 610150401 1196179200) 131 32 = true := tile_row114.h

set_option maxHeartbeats 6400000 in
def tile_row115 : Tile (screen (nextPrime 19 1 610150401 1196179200) 163 40 = true) := ⟨by decide +kernel⟩
lemma row115 : screen (nextPrime 19 1 610150401 1196179200) 163 40 = true := tile_row115.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 45 2 [] 610150401 1196179200 = true := by
  rw [slots]
  exact many_cert (L:=202) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=35) (n:=123) (window_cat (m:=22) (n:=13) (window_cat (m:=14) (n:=8) (window_cat (m:=8) (n:=6) row6 (window_cat (m:=1) (n:=5) row28 row29)) (window_cat (m:=2) (n:=6) (window_cat (m:=1) (n:=1) row38 row39) (window_cat (m:=1) (n:=5) row48 row49))) (window_cat (m:=5) (n:=8) (window_cat (m:=1) (n:=4) row57 (window_cat (m:=3) (n:=1) row58 row65)) (window_cat (m:=2) (n:=6) (window_cat (m:=1) (n:=1) row66 row73) (window_cat (m:=5) (n:=1) row74 row81)))) (window_cat (m:=21) (n:=102) (window_cat (m:=9) (n:=12) (window_cat (m:=3) (n:=6) row82 (window_cat (m:=1) (n:=5) row89 row90)) (window_cat (m:=8) (n:=4) (window_cat (m:=1) (n:=7) row95 row96) (window_cat (m:=1) (n:=3) row103 row104))) (window_cat (m:=8) (n:=94) (window_cat (m:=1) (n:=7) row109 (window_cat (m:=5) (n:=2) row110 row111)) (window_cat (m:=22) (n:=72) (window_cat (m:=4) (n:=18) row112 row113) (window_cat (m:=32) (n:=40) row114 row115)))))

set_option maxHeartbeats 6400000 in
def tile_row117 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 45 16 = true) := ⟨by decide +kernel⟩
lemma row117 : screen (nextPrime 19 1 18914662431 37118935800) 45 16 = true := tile_row117.h

set_option maxHeartbeats 6400000 in
def tile_row118 : Tile (screen (nextPrime 19 0 1153794408291 2301374019600) 63 590 = true) := ⟨by decide +kernel⟩
lemma row118 : screen (nextPrime 19 0 1153794408291 2301374019600) 63 590 = true := tile_row118.h

set_option maxHeartbeats 6400000 in
def tile_row119 : Tile (screen (nextPrime 19 0 1153794408291 2301374019600) 653 372 = true) := ⟨by decide +kernel⟩
lemma row119 : screen (nextPrime 19 0 1153794408291 2301374019600) 653 372 = true := tile_row119.h

set_option maxHeartbeats 6400000 in
lemma row120 : scan 19 1 63 1153794408291 2301374019600 = true := by
  exact many_cert (L:=1024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=590) (n:=372) row118 row119)

set_option maxHeartbeats 6400000 in
def tile_row121 : Tile (scan 19 1 63 70381458905751 140420934131400 = true) := ⟨by decide +kernel⟩
lemma row121 : scan 19 1 63 70381458905751 140420934131400 = true := tile_row121.h

set_option maxHeartbeats 6400000 in
lemma row122 : nextPrime 19 1 18914662431 37118935800 61 = true := by
  unfold nextPrime
  refine next_exp row120 ?_
  refine next_exp row121 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row123 : screen (nextPrime 19 1 18914662431 37118935800) 61 1 = true := by
  exact window_one row122

set_option maxHeartbeats 6400000 in
def tile_row124 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 62 5 = true) := ⟨by decide +kernel⟩
lemma row124 : screen (nextPrime 19 1 18914662431 37118935800) 62 5 = true := tile_row124.h

set_option maxHeartbeats 6400000 in
def tile_row125 : Tile (screen (nextPrime 19 0 1267282382877 2524087634400) 69 380 = true) := ⟨by decide +kernel⟩
lemma row125 : screen (nextPrime 19 0 1267282382877 2524087634400) 69 380 = true := tile_row125.h

set_option maxHeartbeats 6400000 in
def tile_row126 : Tile (screen (nextPrime 19 0 1267282382877 2524087634400) 449 277 = true) := ⟨by decide +kernel⟩
lemma row126 : screen (nextPrime 19 0 1267282382877 2524087634400) 449 277 = true := tile_row126.h

set_option maxHeartbeats 6400000 in
lemma row127 : scan 19 1 69 1267282382877 2524087634400 = true := by
  exact many_cert (L:=725) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=380) (n:=277) row125 row126)

set_option maxHeartbeats 6400000 in
def tile_row128 : Tile (scan 19 1 69 84907919652759 169150990440600 = true) := ⟨by decide +kernel⟩
lemma row128 : scan 19 1 69 84907919652759 169150990440600 = true := tile_row128.h

set_option maxHeartbeats 6400000 in
lemma row129 : nextPrime 19 1 18914662431 37118935800 67 = true := by
  unfold nextPrime
  refine next_exp row127 ?_
  refine next_exp row128 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row130 : screen (nextPrime 19 1 18914662431 37118935800) 67 1 = true := by
  exact window_one row129

set_option maxHeartbeats 6400000 in
def tile_row131 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 68 3 = true) := ⟨by decide +kernel⟩
lemma row131 : screen (nextPrime 19 1 18914662431 37118935800) 68 3 = true := tile_row131.h

set_option maxHeartbeats 6400000 in
def tile_row132 : Tile (screen (nextPrime 19 0 1342941032601 2672563377600) 73 448 = true) := ⟨by decide +kernel⟩
lemma row132 : screen (nextPrime 19 0 1342941032601 2672563377600) 73 448 = true := tile_row132.h

set_option maxHeartbeats 6400000 in
def tile_row133 : Tile (screen (nextPrime 19 0 1342941032601 2672563377600) 521 84 = true) := ⟨by decide +kernel⟩
lemma row133 : screen (nextPrime 19 0 1342941032601 2672563377600) 521 84 = true := tile_row133.h

set_option maxHeartbeats 6400000 in
lemma row134 : scan 19 1 73 1342941032601 2672563377600 = true := by
  exact many_cert (L:=604) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=448) (n:=84) row132 row133)

set_option maxHeartbeats 6400000 in
def tile_row135 : Tile (scan 19 1 73 95348813314671 189789118745400 = true) := ⟨by decide +kernel⟩
lemma row135 : scan 19 1 73 95348813314671 189789118745400 = true := tile_row135.h

set_option maxHeartbeats 6400000 in
lemma row136 : nextPrime 19 1 18914662431 37118935800 71 = true := by
  unfold nextPrime
  refine next_exp row134 ?_
  refine next_exp row135 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row137 : screen (nextPrime 19 1 18914662431 37118935800) 71 1 = true := by
  exact window_one row136

set_option maxHeartbeats 6400000 in
def tile_row138 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 72 1 = true) := ⟨by decide +kernel⟩
lemma row138 : screen (nextPrime 19 1 18914662431 37118935800) 72 1 = true := tile_row138.h

set_option maxHeartbeats 6400000 in
def tile_row139 : Tile (screen (nextPrime 19 0 1380770357463 2746801249200) 75 466 = true) := ⟨by decide +kernel⟩
lemma row139 : screen (nextPrime 19 0 1380770357463 2746801249200) 75 466 = true := tile_row139.h

set_option maxHeartbeats 6400000 in
def tile_row140 : Tile (screen (nextPrime 19 0 1380770357463 2746801249200) 541 22 = true) := ⟨by decide +kernel⟩
lemma row140 : screen (nextPrime 19 0 1380770357463 2746801249200) 541 22 = true := tile_row140.h

set_option maxHeartbeats 6400000 in
lemma row141 : scan 19 1 75 1380770357463 2746801249200 = true := by
  exact many_cert (L:=562) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=466) (n:=22) row139 row140)

set_option maxHeartbeats 6400000 in
def tile_row142 : Tile (scan 19 1 75 100796236094799 200553610127400 = true) := ⟨by decide +kernel⟩
lemma row142 : scan 19 1 75 100796236094799 200553610127400 = true := tile_row142.h

set_option maxHeartbeats 6400000 in
lemma row143 : nextPrime 19 1 18914662431 37118935800 73 = true := by
  unfold nextPrime
  refine next_exp row141 ?_
  refine next_exp row142 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row144 : screen (nextPrime 19 1 18914662431 37118935800) 73 1 = true := by
  exact window_one row143

set_option maxHeartbeats 6400000 in
def tile_row145 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 74 9 = true) := ⟨by decide +kernel⟩
lemma row145 : screen (nextPrime 19 1 18914662431 37118935800) 74 9 = true := tile_row145.h

set_option maxHeartbeats 6400000 in
def tile_row146 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 83 6 = true) := ⟨by decide +kernel⟩
lemma row146 : screen (nextPrime 19 1 18914662431 37118935800) 83 6 = true := tile_row146.h

set_option maxHeartbeats 6400000 in
def tile_row147 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 89 8 = true) := ⟨by decide +kernel⟩
lemma row147 : screen (nextPrime 19 1 18914662431 37118935800) 89 8 = true := tile_row147.h

set_option maxHeartbeats 6400000 in
def tile_row148 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 97 6 = true) := ⟨by decide +kernel⟩
lemma row148 : screen (nextPrime 19 1 18914662431 37118935800) 97 6 = true := tile_row148.h

set_option maxHeartbeats 6400000 in
def tile_row149 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 103 6 = true) := ⟨by decide +kernel⟩
lemma row149 : screen (nextPrime 19 1 18914662431 37118935800) 103 6 = true := tile_row149.h

set_option maxHeartbeats 6400000 in
def tile_row150 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 109 40 = true) := ⟨by decide +kernel⟩
lemma row150 : screen (nextPrime 19 1 18914662431 37118935800) 109 40 = true := tile_row150.h

set_option maxHeartbeats 6400000 in
def tile_row151 : Tile (screen (nextPrime 19 1 18914662431 37118935800) 149 65 = true) := ⟨by decide +kernel⟩
lemma row151 : screen (nextPrime 19 1 18914662431 37118935800) 149 65 = true := tile_row151.h

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 45 2 [] 18914662431 37118935800 = true := by
  rw [slots]
  exact many_cert (L:=213) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=141) (window_cat (m:=22) (n:=6) (window_cat (m:=16) (n:=6) row117 (window_cat (m:=1) (n:=5) row123 row124)) (window_cat (m:=4) (n:=2) (window_cat (m:=1) (n:=3) row130 row131) (window_cat (m:=1) (n:=1) row137 row138))) (window_cat (m:=24) (n:=117) (window_cat (m:=10) (n:=14) (window_cat (m:=1) (n:=9) row144 row145) (window_cat (m:=6) (n:=8) row146 row147)) (window_cat (m:=12) (n:=105) (window_cat (m:=6) (n:=6) row148 row149) (window_cat (m:=40) (n:=65) row150 row151))))

set_option maxHeartbeats 6400000 in
def tile_row153 : Tile (screen (nextPrime 19 1 586354535361 1150724390400) 45 82 = true) := ⟨by decide +kernel⟩
lemma row153 : screen (nextPrime 19 1 586354535361 1150724390400) 45 82 = true := tile_row153.h

set_option maxHeartbeats 6400000 in
def tile_row154 : Tile (screen (nextPrime 19 1 586354535361 1150724390400) 127 87 = true) := ⟨by decide +kernel⟩
lemma row154 : screen (nextPrime 19 1 586354535361 1150724390400) 127 87 = true := tile_row154.h

set_option maxHeartbeats 6400000 in
lemma block152 : slots 19 45 2 [] 586354535361 1150724390400 = true := by
  rw [slots]
  exact many_cert (L:=213) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=82) (n:=87) row153 row154)

set_option maxHeartbeats 6400000 in
def tile_block155 : Tile (slots 19 45 2 [] 18176990596191 35672493483000 = true) := ⟨by decide +kernel⟩
lemma block155 : slots 19 45 2 [] 18176990596191 35672493483000 = true := tile_block155.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 45 2 [(31,1,false)] 19682271 37380600 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block116 ?_
  refine next_exp block152 ?_
  refine next_exp block155 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row158 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 45 16 = true) := ⟨by decide +kernel⟩
lemma row158 : screen (nextPrime 19 1 17694361629 34729069440) 45 16 = true := tile_row158.h

set_option maxHeartbeats 6400000 in
def tile_row159 : Tile (screen (nextPrime 19 0 1079356059369 2153202305280) 63 614 = true) := ⟨by decide +kernel⟩
lemma row159 : screen (nextPrime 19 0 1079356059369 2153202305280) 63 614 = true := tile_row159.h

set_option maxHeartbeats 6400000 in
def tile_row160 : Tile (screen (nextPrime 19 0 1079356059369 2153202305280) 677 348 = true) := ⟨by decide +kernel⟩
lemma row160 : screen (nextPrime 19 0 1079356059369 2153202305280) 677 348 = true := tile_row160.h

set_option maxHeartbeats 6400000 in
lemma row161 : scan 19 1 63 1079356059369 2153202305280 = true := by
  exact many_cert (L:=1024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=614) (n:=348) row159 row160)

set_option maxHeartbeats 6400000 in
def tile_row162 : Tile (scan 19 1 63 65840719621509 131380069691520 = true) := ⟨by decide +kernel⟩
lemma row162 : scan 19 1 63 65840719621509 131380069691520 = true := tile_row162.h

set_option maxHeartbeats 6400000 in
lemma row163 : nextPrime 19 1 17694361629 34729069440 61 = true := by
  unfold nextPrime
  refine next_exp row161 ?_
  refine next_exp row162 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row164 : screen (nextPrime 19 1 17694361629 34729069440) 61 1 = true := by
  exact window_one row163

set_option maxHeartbeats 6400000 in
def tile_row165 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 62 5 = true) := ⟨by decide +kernel⟩
lemma row165 : screen (nextPrime 19 1 17694361629 34729069440) 62 5 = true := tile_row165.h

set_option maxHeartbeats 6400000 in
def tile_row166 : Tile (screen (nextPrime 19 0 1185522229143 2361576721920) 69 370 = true) := ⟨by decide +kernel⟩
lemma row166 : screen (nextPrime 19 0 1185522229143 2361576721920) 69 370 = true := tile_row166.h

set_option maxHeartbeats 6400000 in
def tile_row167 : Tile (screen (nextPrime 19 0 1185522229143 2361576721920) 439 313 = true) := ⟨by decide +kernel⟩
lemma row167 : screen (nextPrime 19 0 1185522229143 2361576721920) 439 313 = true := tile_row167.h

set_option maxHeartbeats 6400000 in
lemma row168 : scan 19 1 69 1185522229143 2361576721920 = true := by
  exact many_cert (L:=751) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=370) (n:=313) row166 row167)

set_option maxHeartbeats 6400000 in
def tile_row169 : Tile (scan 19 1 69 79429989352581 158260369438080 = true) := ⟨by decide +kernel⟩
lemma row169 : scan 19 1 69 79429989352581 158260369438080 = true := tile_row169.h

set_option maxHeartbeats 6400000 in
lemma row170 : nextPrime 19 1 17694361629 34729069440 67 = true := by
  unfold nextPrime
  refine next_exp row168 ?_
  refine next_exp row169 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row171 : screen (nextPrime 19 1 17694361629 34729069440) 67 1 = true := by
  exact window_one row170

set_option maxHeartbeats 6400000 in
def tile_row172 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 68 3 = true) := ⟨by decide +kernel⟩
lemma row172 : screen (nextPrime 19 1 17694361629 34729069440) 68 3 = true := tile_row172.h

set_option maxHeartbeats 6400000 in
def tile_row173 : Tile (screen (nextPrime 19 0 1256299675659 2500492999680) 73 370 = true) := ⟨by decide +kernel⟩
lemma row173 : screen (nextPrime 19 0 1256299675659 2500492999680) 73 370 = true := tile_row173.h

set_option maxHeartbeats 6400000 in
def tile_row174 : Tile (screen (nextPrime 19 0 1256299675659 2500492999680) 443 180 = true) := ⟨by decide +kernel⟩
lemma row174 : screen (nextPrime 19 0 1256299675659 2500492999680) 443 180 = true := tile_row174.h

set_option maxHeartbeats 6400000 in
lemma row175 : scan 19 1 73 1256299675659 2500492999680 = true := by
  exact many_cert (L:=622) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=370) (n:=180) row173 row174)

set_option maxHeartbeats 6400000 in
def tile_row176 : Tile (scan 19 1 73 89197276971789 177569732046720 = true) := ⟨by decide +kernel⟩
lemma row176 : scan 19 1 73 89197276971789 177569732046720 = true := tile_row176.h

set_option maxHeartbeats 6400000 in
lemma row177 : nextPrime 19 1 17694361629 34729069440 71 = true := by
  unfold nextPrime
  refine next_exp row175 ?_
  refine next_exp row176 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row178 : screen (nextPrime 19 1 17694361629 34729069440) 71 1 = true := by
  exact window_one row177

set_option maxHeartbeats 6400000 in
def tile_row179 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 72 1 = true) := ⟨by decide +kernel⟩
lemma row179 : screen (nextPrime 19 1 17694361629 34729069440) 72 1 = true := tile_row179.h

set_option maxHeartbeats 6400000 in
def tile_row180 : Tile (screen (nextPrime 19 0 1291688398917 2569951138560) 75 392 = true) := ⟨by decide +kernel⟩
lemma row180 : screen (nextPrime 19 0 1291688398917 2569951138560) 75 392 = true := tile_row180.h

set_option maxHeartbeats 6400000 in
def tile_row181 : Tile (screen (nextPrime 19 0 1291688398917 2569951138560) 467 111 = true) := ⟨by decide +kernel⟩
lemma row181 : screen (nextPrime 19 0 1291688398917 2569951138560) 467 111 = true := tile_row181.h

set_option maxHeartbeats 6400000 in
lemma row182 : scan 19 1 75 1291688398917 2569951138560 = true := by
  exact many_cert (L:=577) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=392) (n:=111) row180 row181)

set_option maxHeartbeats 6400000 in
def tile_row183 : Tile (scan 19 1 75 94293253120941 187641162184320 = true) := ⟨by decide +kernel⟩
lemma row183 : scan 19 1 75 94293253120941 187641162184320 = true := tile_row183.h

set_option maxHeartbeats 6400000 in
lemma row184 : nextPrime 19 1 17694361629 34729069440 73 = true := by
  unfold nextPrime
  refine next_exp row182 ?_
  refine next_exp row183 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row185 : screen (nextPrime 19 1 17694361629 34729069440) 73 1 = true := by
  exact window_one row184

set_option maxHeartbeats 6400000 in
def tile_row186 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 74 9 = true) := ⟨by decide +kernel⟩
lemma row186 : screen (nextPrime 19 1 17694361629 34729069440) 74 9 = true := tile_row186.h

set_option maxHeartbeats 6400000 in
def tile_row187 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 83 6 = true) := ⟨by decide +kernel⟩
lemma row187 : screen (nextPrime 19 1 17694361629 34729069440) 83 6 = true := tile_row187.h

set_option maxHeartbeats 6400000 in
def tile_row188 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 89 8 = true) := ⟨by decide +kernel⟩
lemma row188 : screen (nextPrime 19 1 17694361629 34729069440) 89 8 = true := tile_row188.h

set_option maxHeartbeats 6400000 in
def tile_row189 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 97 6 = true) := ⟨by decide +kernel⟩
lemma row189 : screen (nextPrime 19 1 17694361629 34729069440) 97 6 = true := tile_row189.h

set_option maxHeartbeats 6400000 in
def tile_row190 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 103 6 = true) := ⟨by decide +kernel⟩
lemma row190 : screen (nextPrime 19 1 17694361629 34729069440) 103 6 = true := tile_row190.h

set_option maxHeartbeats 6400000 in
def tile_row191 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 109 30 = true) := ⟨by decide +kernel⟩
lemma row191 : screen (nextPrime 19 1 17694361629 34729069440) 109 30 = true := tile_row191.h

set_option maxHeartbeats 6400000 in
def tile_row192 : Tile (screen (nextPrime 19 1 17694361629 34729069440) 139 76 = true) := ⟨by decide +kernel⟩
lemma row192 : screen (nextPrime 19 1 17694361629 34729069440) 139 76 = true := tile_row192.h

set_option maxHeartbeats 6400000 in
lemma block157 : slots 19 45 2 [] 17694361629 34729069440 = true := by
  rw [slots]
  exact many_cert (L:=214) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=142) (window_cat (m:=22) (n:=6) (window_cat (m:=16) (n:=6) row158 (window_cat (m:=1) (n:=5) row164 row165)) (window_cat (m:=4) (n:=2) (window_cat (m:=1) (n:=3) row171 row172) (window_cat (m:=1) (n:=1) row178 row179))) (window_cat (m:=24) (n:=118) (window_cat (m:=10) (n:=14) (window_cat (m:=1) (n:=9) row185 row186) (window_cat (m:=6) (n:=8) row187 row188)) (window_cat (m:=12) (n:=106) (window_cat (m:=6) (n:=6) row189 row190) (window_cat (m:=30) (n:=76) row191 row192))))

set_option maxHeartbeats 6400000 in
def tile_row194 : Tile (screen (nextPrime 19 1 548525210499 1077686436060) 45 92 = true) := ⟨by decide +kernel⟩
lemma row194 : screen (nextPrime 19 1 548525210499 1077686436060) 45 92 = true := tile_row194.h

set_option maxHeartbeats 6400000 in
def tile_row195 : Tile (screen (nextPrime 19 1 548525210499 1077686436060) 137 90 = true) := ⟨by decide +kernel⟩
lemma row195 : screen (nextPrime 19 1 548525210499 1077686436060) 137 90 = true := tile_row195.h

set_option maxHeartbeats 6400000 in
lemma block193 : slots 19 45 2 [] 548525210499 1077686436060 = true := by
  rw [slots]
  exact many_cert (L:=226) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=92) (n:=90) row194 row195)

set_option maxHeartbeats 6400000 in
def tile_block196 : Tile (slots 19 45 2 [] 17004281525469 33409364801280 = true) := ⟨by decide +kernel⟩
lemma block196 : slots 19 45 2 [] 17004281525469 33409364801280 = true := tile_block196.h

set_option maxHeartbeats 6400000 in
lemma block156 : slots 19 45 2 [(31,1,false)] 570785859 1085283420 = true := by
  rw [slots]
  refine next_exp block157 ?_
  refine next_exp block193 ?_
  refine next_exp block196 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row199 : Tile (screen (nextPrime 19 1 513136487241 1007182886400) 45 64 = true) := ⟨by decide +kernel⟩
lemma row199 : screen (nextPrime 19 1 513136487241 1007182886400) 45 64 = true := tile_row199.h

set_option maxHeartbeats 6400000 in
def tile_row200 : Tile (screen (nextPrime 19 1 513136487241 1007182886400) 109 107 = true) := ⟨by decide +kernel⟩
lemma row200 : screen (nextPrime 19 1 513136487241 1007182886400) 109 107 = true := tile_row200.h

set_option maxHeartbeats 6400000 in
lemma block198 : slots 19 45 2 [] 513136487241 1007182886400 = true := by
  rw [slots]
  exact many_cert (L:=215) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=64) (n:=107) row199 row200)

set_option maxHeartbeats 6400000 in
def tile_block201 : Tile (slots 19 45 2 [] 15907231104471 31254143943600 = true) := ⟨by decide +kernel⟩
lemma block201 : slots 19 45 2 [] 15907231104471 31254143943600 = true := tile_block201.h

set_option maxHeartbeats 6400000 in
lemma block197 : slots 19 45 2 [(31,1,false)] 16552789911 31474465200 = true := by
  rw [slots]
  refine next_exp block198 ?_
  refine next_exp block201 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block202 : Tile (slots 19 45 2 [(31,1,false)] 480030907419 912760736820 = true) := ⟨by decide +kernel⟩
lemma block202 : slots 19 45 2 [(31,1,false)] 480030907419 912760736820 = true := tile_block202.h

set_option maxHeartbeats 6400000 in
def tile_block203 : Tile (slots 19 45 2 [(31,1,false)] 13920896315151 26470062613800 = true) := ⟨by decide +kernel⟩
lemma block203 : slots 19 45 2 [(31,1,false)] 13920896315151 26470062613800 = true := tile_block203.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 45 2 [(29,1,false),(31,1,false)] 678699 1246020 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block156 ?_
  refine next_exp block197 ?_
  refine next_exp block202 ?_
  refine next_exp block203 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row207 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 45 22 = true) := ⟨by decide +kernel⟩
lemma row207 : screen (nextPrime 19 1 11592857619 22787213760) 45 22 = true := tile_row207.h

set_option maxHeartbeats 6400000 in
def tile_row208 : Tile (screen (nextPrime 19 0 776721460473 1549530535680) 69 532 = true) := ⟨by decide +kernel⟩
lemma row208 : screen (nextPrime 19 0 776721460473 1549530535680) 69 532 = true := tile_row208.h

set_option maxHeartbeats 6400000 in
def tile_row209 : Tile (screen (nextPrime 19 0 776721460473 1549530535680) 601 591 = true) := ⟨by decide +kernel⟩
lemma row209 : screen (nextPrime 19 0 776721460473 1549530535680) 601 591 = true := tile_row209.h

set_option maxHeartbeats 6400000 in
lemma row210 : scan 19 1 69 776721460473 1549530535680 = true := by
  exact many_cert (L:=1191) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=532) (n:=591) row208 row209)

set_option maxHeartbeats 6400000 in
def tile_row211 : Tile (scan 19 1 69 52040337851691 103841333104320 = true) := ⟨by decide +kernel⟩
lemma row211 : scan 19 1 69 52040337851691 103841333104320 = true := tile_row211.h

set_option maxHeartbeats 6400000 in
lemma row212 : nextPrime 19 1 11592857619 22787213760 67 = true := by
  unfold nextPrime
  refine next_exp row210 ?_
  refine next_exp row211 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row213 : screen (nextPrime 19 1 11592857619 22787213760) 67 1 = true := by
  exact window_one row212

set_option maxHeartbeats 6400000 in
def tile_row214 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 68 3 = true) := ⟨by decide +kernel⟩
lemma row214 : screen (nextPrime 19 1 11592857619 22787213760) 68 3 = true := tile_row214.h

set_option maxHeartbeats 6400000 in
def tile_row215 : Tile (screen (nextPrime 19 0 823092890949 1640679390720) 73 390 = true) := ⟨by decide +kernel⟩
lemma row215 : screen (nextPrime 19 0 823092890949 1640679390720) 73 390 = true := tile_row215.h

set_option maxHeartbeats 6400000 in
def tile_row216 : Tile (screen (nextPrime 19 0 823092890949 1640679390720) 463 434 = true) := ⟨by decide +kernel⟩
lemma row216 : screen (nextPrime 19 0 823092890949 1640679390720) 463 434 = true := tile_row216.h

set_option maxHeartbeats 6400000 in
lemma row217 : scan 19 1 73 823092890949 1640679390720 = true := by
  exact many_cert (L:=896) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=390) (n:=434) row215 row216)

set_option maxHeartbeats 6400000 in
def tile_row218 : Tile (scan 19 1 73 58439595257379 116511023954880 = true) := ⟨by decide +kernel⟩
lemma row218 : scan 19 1 73 58439595257379 116511023954880 = true := tile_row218.h

set_option maxHeartbeats 6400000 in
lemma row219 : nextPrime 19 1 11592857619 22787213760 71 = true := by
  unfold nextPrime
  refine next_exp row217 ?_
  refine next_exp row218 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row220 : screen (nextPrime 19 1 11592857619 22787213760) 71 1 = true := by
  exact window_one row219

set_option maxHeartbeats 6400000 in
def tile_row221 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 72 1 = true) := ⟨by decide +kernel⟩
lemma row221 : screen (nextPrime 19 1 11592857619 22787213760) 72 1 = true := tile_row221.h

set_option maxHeartbeats 6400000 in
def tile_row222 : Tile (screen (nextPrime 19 0 846278606187 1686253818240) 75 346 = true) := ⟨by decide +kernel⟩
lemma row222 : screen (nextPrime 19 0 846278606187 1686253818240) 75 346 = true := tile_row222.h

set_option maxHeartbeats 6400000 in
def tile_row223 : Tile (screen (nextPrime 19 0 846278606187 1686253818240) 421 385 = true) := ⟨by decide +kernel⟩
lemma row223 : screen (nextPrime 19 0 846278606187 1686253818240) 421 385 = true := tile_row223.h

set_option maxHeartbeats 6400000 in
lemma row224 : scan 19 1 75 846278606187 1686253818240 = true := by
  exact many_cert (L:=805) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=346) (n:=385) row222 row223)

set_option maxHeartbeats 6400000 in
def tile_row225 : Tile (scan 19 1 75 61778338251651 123119315945280 = true) := ⟨by decide +kernel⟩
lemma row225 : scan 19 1 75 61778338251651 123119315945280 = true := tile_row225.h

set_option maxHeartbeats 6400000 in
lemma row226 : nextPrime 19 1 11592857619 22787213760 73 = true := by
  unfold nextPrime
  refine next_exp row224 ?_
  refine next_exp row225 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row227 : screen (nextPrime 19 1 11592857619 22787213760) 73 1 = true := by
  exact window_one row226

set_option maxHeartbeats 6400000 in
def tile_row228 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 74 5 = true) := ⟨by decide +kernel⟩
lemma row228 : screen (nextPrime 19 1 11592857619 22787213760) 74 5 = true := tile_row228.h

set_option maxHeartbeats 6400000 in
def tile_row229 : Tile (screen (nextPrime 19 0 915835751901 1822977100800) 81 302 = true) := ⟨by decide +kernel⟩
lemma row229 : screen (nextPrime 19 0 915835751901 1822977100800) 81 302 = true := tile_row229.h

set_option maxHeartbeats 6400000 in
def tile_row230 : Tile (screen (nextPrime 19 0 915835751901 1822977100800) 383 250 = true) := ⟨by decide +kernel⟩
lemma row230 : screen (nextPrime 19 0 915835751901 1822977100800) 383 250 = true := tile_row230.h

set_option maxHeartbeats 6400000 in
lemma row231 : scan 19 1 81 915835751901 1822977100800 = true := by
  exact many_cert (L:=632) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=302) (n:=250) row229 row230)

set_option maxHeartbeats 6400000 in
def tile_row232 : Tile (scan 19 1 81 72351024400179 144037978176960 = true) := ⟨by decide +kernel⟩
lemma row232 : scan 19 1 81 72351024400179 144037978176960 = true := tile_row232.h

set_option maxHeartbeats 6400000 in
lemma row233 : nextPrime 19 1 11592857619 22787213760 79 = true := by
  unfold nextPrime
  refine next_exp row231 ?_
  refine next_exp row232 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row234 : screen (nextPrime 19 1 11592857619 22787213760) 79 1 = true := by
  exact window_one row233

set_option maxHeartbeats 6400000 in
def tile_row235 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 80 3 = true) := ⟨by decide +kernel⟩
lemma row235 : screen (nextPrime 19 1 11592857619 22787213760) 80 3 = true := tile_row235.h

set_option maxHeartbeats 6400000 in
def tile_row236 : Tile (screen (nextPrime 19 0 962207182377 1914125955840) 85 348 = true) := ⟨by decide +kernel⟩
lemma row236 : screen (nextPrime 19 0 962207182377 1914125955840) 85 348 = true := tile_row236.h

set_option maxHeartbeats 6400000 in
def tile_row237 : Tile (screen (nextPrime 19 0 962207182377 1914125955840) 433 129 = true) := ⟨by decide +kernel⟩
lemma row237 : screen (nextPrime 19 0 962207182377 1914125955840) 433 129 = true := tile_row237.h

set_option maxHeartbeats 6400000 in
lemma row238 : scan 19 1 85 962207182377 1914125955840 = true := by
  exact many_cert (L:=561) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=348) (n:=129) row236 row237)

set_option maxHeartbeats 6400000 in
def tile_row239 : Tile (scan 19 1 85 79863196137291 158895241548480 = true) := ⟨by decide +kernel⟩
lemma row239 : scan 19 1 85 79863196137291 158895241548480 = true := tile_row239.h

set_option maxHeartbeats 6400000 in
lemma row240 : nextPrime 19 1 11592857619 22787213760 83 = true := by
  unfold nextPrime
  refine next_exp row238 ?_
  refine next_exp row239 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row241 : screen (nextPrime 19 1 11592857619 22787213760) 83 1 = true := by
  exact window_one row240

set_option maxHeartbeats 6400000 in
def tile_row242 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 84 13 = true) := ⟨by decide +kernel⟩
lemma row242 : screen (nextPrime 19 1 11592857619 22787213760) 84 13 = true := tile_row242.h

set_option maxHeartbeats 6400000 in
def tile_row243 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 97 4 = true) := ⟨by decide +kernel⟩
lemma row243 : screen (nextPrime 19 1 11592857619 22787213760) 97 4 = true := tile_row243.h

set_option maxHeartbeats 6400000 in
def tile_row244 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 101 2 = true) := ⟨by decide +kernel⟩
lemma row244 : screen (nextPrime 19 1 11592857619 22787213760) 101 2 = true := tile_row244.h

set_option maxHeartbeats 6400000 in
def tile_row245 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 103 4 = true) := ⟨by decide +kernel⟩
lemma row245 : screen (nextPrime 19 1 11592857619 22787213760) 103 4 = true := tile_row245.h

set_option maxHeartbeats 6400000 in
def tile_row246 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 107 2 = true) := ⟨by decide +kernel⟩
lemma row246 : screen (nextPrime 19 1 11592857619 22787213760) 107 2 = true := tile_row246.h

set_option maxHeartbeats 6400000 in
def tile_row247 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 109 4 = true) := ⟨by decide +kernel⟩
lemma row247 : screen (nextPrime 19 1 11592857619 22787213760) 109 4 = true := tile_row247.h

set_option maxHeartbeats 6400000 in
def tile_row248 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 113 18 = true) := ⟨by decide +kernel⟩
lemma row248 : screen (nextPrime 19 1 11592857619 22787213760) 113 18 = true := tile_row248.h

set_option maxHeartbeats 6400000 in
def tile_row249 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 131 48 = true) := ⟨by decide +kernel⟩
lemma row249 : screen (nextPrime 19 1 11592857619 22787213760) 131 48 = true := tile_row249.h

set_option maxHeartbeats 6400000 in
def tile_row250 : Tile (screen (nextPrime 19 1 11592857619 22787213760) 179 54 = true) := ⟨by decide +kernel⟩
lemma row250 : screen (nextPrime 19 1 11592857619 22787213760) 179 54 = true := tile_row250.h

set_option maxHeartbeats 6400000 in
lemma block206 : slots 19 45 2 [] 11592857619 22787213760 = true := by
  rw [slots]
  exact many_cert (L:=232) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=38) (n:=150) (window_cat (m:=27) (n:=11) (window_cat (m:=23) (n:=4) (window_cat (m:=22) (n:=1) row207 row213) (window_cat (m:=3) (n:=1) row214 row220)) (window_cat (m:=2) (n:=9) (window_cat (m:=1) (n:=1) row221 row227) (window_cat (m:=5) (n:=4) row228 (window_cat (m:=1) (n:=3) row234 row235)))) (window_cat (m:=24) (n:=126) (window_cat (m:=14) (n:=10) (window_cat (m:=1) (n:=13) row241 row242) (window_cat (m:=4) (n:=6) row243 (window_cat (m:=2) (n:=4) row244 row245))) (window_cat (m:=6) (n:=120) (window_cat (m:=2) (n:=4) row246 row247) (window_cat (m:=18) (n:=102) row248 (window_cat (m:=48) (n:=54) row249 row250)))))

set_option maxHeartbeats 6400000 in
def tile_row252 : Tile (screen (nextPrime 19 1 359378586189 707115726990) 45 86 = true) := ⟨by decide +kernel⟩
lemma row252 : screen (nextPrime 19 1 359378586189 707115726990) 45 86 = true := tile_row252.h

set_option maxHeartbeats 6400000 in
def tile_row253 : Tile (screen (nextPrime 19 1 359378586189 707115726990) 131 116 = true) := ⟨by decide +kernel⟩
lemma row253 : screen (nextPrime 19 1 359378586189 707115726990) 131 116 = true := tile_row253.h

set_option maxHeartbeats 6400000 in
lemma block251 : slots 19 45 2 [] 359378586189 707115726990 = true := by
  rw [slots]
  exact many_cert (L:=246) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=86) (n:=116) row252 row253)

set_option maxHeartbeats 6400000 in
def tile_block254 : Tile (slots 19 45 2 [] 11140736171859 21921299637120 = true) := ⟨by decide +kernel⟩
lemma block254 : slots 19 45 2 [] 11140736171859 21921299637120 = true := tile_block254.h

set_option maxHeartbeats 6400000 in
lemma block205 : slots 19 45 2 [(31,1,false)] 373963149 712100430 = true := by
  rw [slots]
  refine next_exp block206 ?_
  refine next_exp block251 ?_
  refine next_exp block254 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row257 : Tile (screen (nextPrime 19 1 336192870951 661588772832) 45 82 = true) := ⟨by decide +kernel⟩
lemma row257 : screen (nextPrime 19 1 336192870951 661588772832) 45 82 = true := tile_row257.h

set_option maxHeartbeats 6400000 in
def tile_row258 : Tile (screen (nextPrime 19 1 336192870951 661588772832) 127 123 = true) := ⟨by decide +kernel⟩
lemma row258 : screen (nextPrime 19 1 336192870951 661588772832) 127 123 = true := tile_row258.h

set_option maxHeartbeats 6400000 in
lemma block256 : slots 19 45 2 [] 336192870951 661588772832 = true := by
  rw [slots]
  exact many_cert (L:=249) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=82) (n:=123) row257 row258)

set_option maxHeartbeats 6400000 in
def tile_block259 : Tile (slots 19 45 2 [] 10421978999481 20529926606943 = true) := ⟨by decide +kernel⟩
lemma block259 : slots 19 45 2 [] 10421978999481 20529926606943 = true := tile_block259.h

set_option maxHeartbeats 6400000 in
lemma block255 : slots 19 45 2 [(31,1,false)] 10844931321 20674649151 = true := by
  rw [slots]
  refine next_exp block256 ?_
  refine next_exp block259 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block260 : Tile (slots 19 45 2 [(31,1,false)] 314503008309 599588562060 = true) := ⟨by decide +kernel⟩
lemma block260 : slots 19 45 2 [(31,1,false)] 314503008309 599588562060 = true := tile_block260.h

set_option maxHeartbeats 6400000 in
def tile_block261 : Tile (slots 19 45 2 [(31,1,false)] 9120587240961 17388092036421 = true) := ⟨by decide +kernel⟩
lemma block261 : slots 19 45 2 [(31,1,false)] 9120587240961 17388092036421 = true := tile_block261.h

set_option maxHeartbeats 6400000 in
lemma block204 : slots 19 45 2 [(29,1,false),(31,1,false)] 12895281 23736681 = true := by
  rw [slots]
  refine next_exp block205 ?_
  refine next_exp block255 ?_
  refine next_exp block260 ?_
  refine next_exp block261 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row265 : Tile (screen (nextPrime 19 1 220264294761 433016870400) 45 56 = true) := ⟨by decide +kernel⟩
lemma row265 : screen (nextPrime 19 1 220264294761 433016870400) 45 56 = true := tile_row265.h

set_option maxHeartbeats 6400000 in
def tile_row266 : Tile (screen (nextPrime 19 1 220264294761 433016870400) 101 12 = true) := ⟨by decide +kernel⟩
lemma row266 : screen (nextPrime 19 1 220264294761 433016870400) 101 12 = true := tile_row266.h

set_option maxHeartbeats 6400000 in
def tile_row267 : Tile (screen (nextPrime 19 1 220264294761 433016870400) 113 38 = true) := ⟨by decide +kernel⟩
lemma row267 : screen (nextPrime 19 1 220264294761 433016870400) 113 38 = true := tile_row267.h

set_option maxHeartbeats 6400000 in
def tile_row268 : Tile (screen (nextPrime 19 1 220264294761 433016870400) 151 84 = true) := ⟨by decide +kernel⟩
lemma row268 : screen (nextPrime 19 1 220264294761 433016870400) 151 84 = true := tile_row268.h

set_option maxHeartbeats 6400000 in
lemma block264 : slots 19 45 2 [] 220264294761 433016870400 = true := by
  rw [slots]
  exact many_cert (L:=234) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=68) (n:=122) (window_cat (m:=56) (n:=12) row265 row266) (window_cat (m:=38) (n:=84) row267 row268))

set_option maxHeartbeats 6400000 in
def tile_block269 : Tile (slots 19 45 2 [] 6828193137591 13437054759600 = true) := ⟨by decide +kernel⟩
lemma block269 : slots 19 45 2 [] 6828193137591 13437054759600 = true := tile_block269.h

set_option maxHeartbeats 6400000 in
def tile_block270 : Tile (slots 19 45 2 [] 211673987265321 416562229324800 = true) := ⟨by decide +kernel⟩
lemma block270 : slots 19 45 2 [] 211673987265321 416562229324800 = true := tile_block270.h

set_option maxHeartbeats 6400000 in
lemma block263 : slots 19 45 2 [(31,1,false)] 7105299831 13531777200 = true := by
  rw [slots]
  refine next_exp block264 ?_
  refine next_exp block269 ?_
  refine next_exp block270 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block271 : Tile (slots 19 45 2 [(31,1,false)] 206053695099 392872598040 = true) := ⟨by decide +kernel⟩
lemma block271 : slots 19 45 2 [(31,1,false)] 206053695099 392872598040 = true := tile_block271.h

set_option maxHeartbeats 6400000 in
def tile_block272 : Tile (slots 19 45 2 [(31,1,false)] 5975557157871 11393756402400 = true) := ⟨by decide +kernel⟩
lemma block272 : slots 19 45 2 [(31,1,false)] 5975557157871 11393756402400 = true := tile_block272.h

set_option maxHeartbeats 6400000 in
def tile_block273 : Tile (slots 19 45 2 [(31,1,false)] 173291157578259 330419386728840 = true) := ⟨by decide +kernel⟩
lemma block273 : slots 19 45 2 [(31,1,false)] 173291157578259 330419386728840 = true := tile_block273.h

set_option maxHeartbeats 6400000 in
lemma block262 : slots 19 45 2 [(29,1,false),(31,1,false)] 245010339 451059240 = true := by
  rw [slots]
  refine next_exp block263 ?_
  refine next_exp block271 ?_
  refine next_exp block272 ?_
  refine next_exp block273 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block274 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 4655196441 8570187861 = true) := ⟨by decide +kernel⟩
lemma block274 : slots 19 45 2 [(29,1,false),(31,1,false)] 4655196441 8570187861 = true := tile_block274.h

set_option maxHeartbeats 6400000 in
def tile_block275 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 88448732379 162833631660 = true) := ⟨by decide +kernel⟩
lemma block275 : slots 19 45 2 [(29,1,false),(31,1,false)] 88448732379 162833631660 = true := tile_block275.h

set_option maxHeartbeats 6400000 in
def tile_block276 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 1680525915201 3093839063841 = true) := ⟨by decide +kernel⟩
lemma block276 : slots 19 45 2 [(29,1,false),(31,1,false)] 1680525915201 3093839063841 = true := tile_block276.h

set_option maxHeartbeats 6400000 in
def tile_block277 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 31929992388819 58782942275280 = true) := ⟨by decide +kernel⟩
lemma block277 : slots 19 45 2 [(29,1,false),(31,1,false)] 31929992388819 58782942275280 = true := tile_block277.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 35721 62301 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block204 ?_
  refine next_exp block262 ?_
  refine next_exp block274 ?_
  refine next_exp block275 ?_
  refine next_exp block276 ?_
  refine next_exp block277 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row282 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 45 16 = true) := ⟨by decide +kernel⟩
lemma row282 : screen (nextPrime 19 1 4271052807 8394240000) 45 16 = true := tile_row282.h

set_option maxHeartbeats 6400000 in
def tile_row283 : Tile (screen (nextPrime 19 0 260534221227 520442880000) 63 970 = true) := ⟨by decide +kernel⟩
lemma row283 : screen (nextPrime 19 0 260534221227 520442880000) 63 970 = true := tile_row283.h

set_option maxHeartbeats 6400000 in
def tile_row284 : Tile (screen (nextPrime 19 0 260534221227 520442880000) 1033 438 = true) := ⟨by decide +kernel⟩
lemma row284 : screen (nextPrime 19 0 260534221227 520442880000) 1033 438 = true := tile_row284.h

set_option maxHeartbeats 6400000 in
def tile_row285 : Tile (screen (nextPrime 19 0 260534221227 520442880000) 1471 578 = true) := ⟨by decide +kernel⟩
lemma row285 : screen (nextPrime 19 0 260534221227 520442880000) 1471 578 = true := tile_row285.h

set_option maxHeartbeats 6400000 in
lemma row286 : scan 19 1 63 260534221227 520442880000 = true := by
  exact many_cert (L:=2048) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=970) (n:=1016) row283 (window_cat (m:=438) (n:=578) row284 row285))

set_option maxHeartbeats 6400000 in
def tile_row287 : Tile (scan 19 1 63 15892587494847 31755409920000 = true) := ⟨by decide +kernel⟩
lemma row287 : scan 19 1 63 15892587494847 31755409920000 = true := tile_row287.h

set_option maxHeartbeats 6400000 in
def tile_row288 : Tile (scan 19 1 63 969447837185667 1937088399360000 = true) := ⟨by decide +kernel⟩
lemma row288 : scan 19 1 63 969447837185667 1937088399360000 = true := tile_row288.h

set_option maxHeartbeats 6400000 in
lemma row289 : nextPrime 19 1 4271052807 8394240000 61 = true := by
  unfold nextPrime
  refine next_exp row286 ?_
  refine next_exp row287 ?_
  refine next_exp row288 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row290 : screen (nextPrime 19 1 4271052807 8394240000) 61 1 = true := by
  exact window_one row289

set_option maxHeartbeats 6400000 in
def tile_row291 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 62 5 = true) := ⟨by decide +kernel⟩
lemma row291 : screen (nextPrime 19 1 4271052807 8394240000) 62 5 = true := tile_row291.h

set_option maxHeartbeats 6400000 in
def tile_row292 : Tile (screen (nextPrime 19 0 286160538069 570808320000) 69 394 = true) := ⟨by decide +kernel⟩
lemma row292 : screen (nextPrime 19 0 286160538069 570808320000) 69 394 = true := tile_row292.h

set_option maxHeartbeats 6400000 in
def tile_row293 : Tile (screen (nextPrime 19 0 286160538069 570808320000) 463 130 = true) := ⟨by decide +kernel⟩
lemma row293 : screen (nextPrime 19 0 286160538069 570808320000) 463 130 = true := tile_row293.h

set_option maxHeartbeats 6400000 in
def tile_row294 : Tile (screen (nextPrime 19 0 286160538069 570808320000) 593 236 = true) := ⟨by decide +kernel⟩
lemma row294 : screen (nextPrime 19 0 286160538069 570808320000) 593 236 = true := tile_row294.h

set_option maxHeartbeats 6400000 in
def tile_row295 : Tile (screen (nextPrime 19 0 286160538069 570808320000) 829 306 = true) := ⟨by decide +kernel⟩
lemma row295 : screen (nextPrime 19 0 286160538069 570808320000) 829 306 = true := tile_row295.h

set_option maxHeartbeats 6400000 in
lemma row296 : scan 19 1 69 286160538069 570808320000 = true := by
  exact many_cert (L:=1134) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=524) (n:=542) (window_cat (m:=394) (n:=130) row292 row293) (window_cat (m:=236) (n:=306) row294 row295))

set_option maxHeartbeats 6400000 in
def tile_row297 : Tile (scan 19 1 69 19172756050623 38252551680000 = true) := ⟨by decide +kernel⟩
lemma row297 : scan 19 1 69 19172756050623 38252551680000 = true := tile_row297.h

set_option maxHeartbeats 6400000 in
def tile_row298 : Tile (scan 19 1 69 1284574655391741 2562929356800000 = true) := ⟨by decide +kernel⟩
lemma row298 : scan 19 1 69 1284574655391741 2562929356800000 = true := tile_row298.h

set_option maxHeartbeats 6400000 in
lemma row299 : nextPrime 19 1 4271052807 8394240000 67 = true := by
  unfold nextPrime
  refine next_exp row296 ?_
  refine next_exp row297 ?_
  refine next_exp row298 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row300 : screen (nextPrime 19 1 4271052807 8394240000) 67 1 = true := by
  exact window_one row299

set_option maxHeartbeats 6400000 in
def tile_row301 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 68 3 = true) := ⟨by decide +kernel⟩
lemma row301 : screen (nextPrime 19 1 4271052807 8394240000) 68 3 = true := tile_row301.h

set_option maxHeartbeats 6400000 in
def tile_row302 : Tile (screen (nextPrime 19 0 303244749297 604385280000) 73 310 = true) := ⟨by decide +kernel⟩
lemma row302 : screen (nextPrime 19 0 303244749297 604385280000) 73 310 = true := tile_row302.h

set_option maxHeartbeats 6400000 in
def tile_row303 : Tile (screen (nextPrime 19 0 303244749297 604385280000) 383 248 = true) := ⟨by decide +kernel⟩
lemma row303 : screen (nextPrime 19 0 303244749297 604385280000) 383 248 = true := tile_row303.h

set_option maxHeartbeats 6400000 in
def tile_row304 : Tile (screen (nextPrime 19 0 303244749297 604385280000) 631 234 = true) := ⟨by decide +kernel⟩
lemma row304 : screen (nextPrime 19 0 303244749297 604385280000) 631 234 = true := tile_row304.h

set_option maxHeartbeats 6400000 in
lemma row305 : scan 19 1 73 303244749297 604385280000 = true := by
  exact many_cert (L:=864) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=310) (n:=482) row302 (window_cat (m:=248) (n:=234) row303 row304))

set_option maxHeartbeats 6400000 in
def tile_row306 : Tile (scan 19 1 73 21530377200087 42919749120000 = true) := ⟨by decide +kernel⟩
lemma row306 : scan 19 1 73 21530377200087 42919749120000 = true := tile_row306.h

set_option maxHeartbeats 6400000 in
def tile_row307 : Tile (scan 19 1 73 1528656781206177 3047310581760000 = true) := ⟨by decide +kernel⟩
lemma row307 : scan 19 1 73 1528656781206177 3047310581760000 = true := tile_row307.h

set_option maxHeartbeats 6400000 in
lemma row308 : nextPrime 19 1 4271052807 8394240000 71 = true := by
  unfold nextPrime
  refine next_exp row305 ?_
  refine next_exp row306 ?_
  refine next_exp row307 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row309 : screen (nextPrime 19 1 4271052807 8394240000) 71 1 = true := by
  exact window_one row308

set_option maxHeartbeats 6400000 in
def tile_row310 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 72 1 = true) := ⟨by decide +kernel⟩
lemma row310 : screen (nextPrime 19 1 4271052807 8394240000) 72 1 = true := tile_row310.h

set_option maxHeartbeats 6400000 in
def tile_row311 : Tile (screen (nextPrime 19 0 311786854911 621173760000) 75 274 = true) := ⟨by decide +kernel⟩
lemma row311 : screen (nextPrime 19 0 311786854911 621173760000) 75 274 = true := tile_row311.h

set_option maxHeartbeats 6400000 in
def tile_row312 : Tile (screen (nextPrime 19 0 311786854911 621173760000) 349 431 = true) := ⟨by decide +kernel⟩
lemma row312 : screen (nextPrime 19 0 311786854911 621173760000) 349 431 = true := tile_row312.h

set_option maxHeartbeats 6400000 in
lemma row313 : scan 19 1 75 311786854911 621173760000 = true := by
  exact many_cert (L:=779) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=274) (n:=431) row311 row312)

set_option maxHeartbeats 6400000 in
def tile_row314 : Tile (scan 19 1 75 22760440408503 45354078720000 = true) := ⟨by decide +kernel⟩
lemma row314 : scan 19 1 75 22760440408503 45354078720000 = true := tile_row314.h

set_option maxHeartbeats 6400000 in
def tile_row315 : Tile (scan 19 1 75 1661512149820719 3310856140800000 = true) := ⟨by decide +kernel⟩
lemma row315 : scan 19 1 75 1661512149820719 3310856140800000 = true := tile_row315.h

set_option maxHeartbeats 6400000 in
lemma row316 : nextPrime 19 1 4271052807 8394240000 73 = true := by
  unfold nextPrime
  refine next_exp row313 ?_
  refine next_exp row314 ?_
  refine next_exp row315 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row317 : screen (nextPrime 19 1 4271052807 8394240000) 73 1 = true := by
  exact window_one row316

set_option maxHeartbeats 6400000 in
def tile_row318 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 74 5 = true) := ⟨by decide +kernel⟩
lemma row318 : screen (nextPrime 19 1 4271052807 8394240000) 74 5 = true := tile_row318.h

set_option maxHeartbeats 6400000 in
def tile_row319 : Tile (screen (nextPrime 19 0 337413171753 671539200000) 81 236 = true) := ⟨by decide +kernel⟩
lemma row319 : screen (nextPrime 19 0 337413171753 671539200000) 81 236 = true := tile_row319.h

set_option maxHeartbeats 6400000 in
def tile_row320 : Tile (screen (nextPrime 19 0 337413171753 671539200000) 317 299 = true) := ⟨by decide +kernel⟩
lemma row320 : screen (nextPrime 19 0 337413171753 671539200000) 317 299 = true := tile_row320.h

set_option maxHeartbeats 6400000 in
lemma row321 : scan 19 1 81 337413171753 671539200000 = true := by
  exact many_cert (L:=615) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=236) (n:=299) row319 row320)

set_option maxHeartbeats 6400000 in
def tile_row322 : Tile (scan 19 1 81 26655640568487 53059991040000 = true) := ⟨by decide +kernel⟩
lemma row322 : scan 19 1 81 26655640568487 53059991040000 = true := tile_row322.h

set_option maxHeartbeats 6400000 in
lemma row323 : nextPrime 19 1 4271052807 8394240000 79 = true := by
  unfold nextPrime
  refine next_exp row321 ?_
  refine next_exp row322 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row324 : screen (nextPrime 19 1 4271052807 8394240000) 79 1 = true := by
  exact window_one row323

set_option maxHeartbeats 6400000 in
def tile_row325 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 80 3 = true) := ⟨by decide +kernel⟩
lemma row325 : screen (nextPrime 19 1 4271052807 8394240000) 80 3 = true := tile_row325.h

set_option maxHeartbeats 6400000 in
def tile_row326 : Tile (screen (nextPrime 19 0 354497382981 705116160000) 85 268 = true) := ⟨by decide +kernel⟩
lemma row326 : screen (nextPrime 19 0 354497382981 705116160000) 85 268 = true := tile_row326.h

set_option maxHeartbeats 6400000 in
def tile_row327 : Tile (screen (nextPrime 19 0 354497382981 705116160000) 353 196 = true) := ⟨by decide +kernel⟩
lemma row327 : screen (nextPrime 19 0 354497382981 705116160000) 353 196 = true := tile_row327.h

set_option maxHeartbeats 6400000 in
lemma row328 : scan 19 1 85 354497382981 705116160000 = true := by
  exact many_cert (L:=548) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=268) (n:=196) row326 row327)

set_option maxHeartbeats 6400000 in
def tile_row329 : Tile (scan 19 1 85 29423282787423 58533035520000 = true) := ⟨by decide +kernel⟩
lemma row329 : scan 19 1 85 29423282787423 58533035520000 = true := tile_row329.h

set_option maxHeartbeats 6400000 in
lemma row330 : nextPrime 19 1 4271052807 8394240000 83 = true := by
  unfold nextPrime
  refine next_exp row328 ?_
  refine next_exp row329 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row331 : screen (nextPrime 19 1 4271052807 8394240000) 83 1 = true := by
  exact window_one row330

set_option maxHeartbeats 6400000 in
def tile_row332 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 84 5 = true) := ⟨by decide +kernel⟩
lemma row332 : screen (nextPrime 19 1 4271052807 8394240000) 84 5 = true := tile_row332.h

set_option maxHeartbeats 6400000 in
def tile_row333 : Tile (screen (nextPrime 19 0 380123699823 755481600000) 91 298 = true) := ⟨by decide +kernel⟩
lemma row333 : screen (nextPrime 19 0 380123699823 755481600000) 91 298 = true := tile_row333.h

set_option maxHeartbeats 6400000 in
def tile_row334 : Tile (screen (nextPrime 19 0 380123699823 755481600000) 389 90 = true) := ⟨by decide +kernel⟩
lemma row334 : screen (nextPrime 19 0 380123699823 755481600000) 389 90 = true := tile_row334.h

set_option maxHeartbeats 6400000 in
lemma row335 : scan 19 1 91 380123699823 755481600000 = true := by
  exact many_cert (L:=478) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=298) (n:=90) row333 row334)

set_option maxHeartbeats 6400000 in
def tile_row336 : Tile (scan 19 1 91 33831009284247 67246256640000 = true) := ⟨by decide +kernel⟩
lemma row336 : scan 19 1 91 33831009284247 67246256640000 = true := tile_row336.h

set_option maxHeartbeats 6400000 in
lemma row337 : nextPrime 19 1 4271052807 8394240000 89 = true := by
  unfold nextPrime
  refine next_exp row335 ?_
  refine next_exp row336 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row338 : screen (nextPrime 19 1 4271052807 8394240000) 89 1 = true := by
  exact window_one row337

set_option maxHeartbeats 6400000 in
def tile_row339 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 90 11 = true) := ⟨by decide +kernel⟩
lemma row339 : screen (nextPrime 19 1 4271052807 8394240000) 90 11 = true := tile_row339.h

set_option maxHeartbeats 6400000 in
def tile_row340 : Tile (scan 19 1 103 431376333507 856212480000 = true) := ⟨by decide +kernel⟩
lemma row340 : scan 19 1 103 431376333507 856212480000 = true := tile_row340.h

set_option maxHeartbeats 6400000 in
def tile_row341 : Tile (scan 19 1 103 43569009684207 86485854720000 = true) := ⟨by decide +kernel⟩
lemma row341 : scan 19 1 103 43569009684207 86485854720000 = true := tile_row341.h

set_option maxHeartbeats 6400000 in
lemma row342 : nextPrime 19 1 4271052807 8394240000 101 = true := by
  unfold nextPrime
  refine next_exp row340 ?_
  refine next_exp row341 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row343 : screen (nextPrime 19 1 4271052807 8394240000) 101 1 = true := by
  exact window_one row342

set_option maxHeartbeats 6400000 in
def tile_row344 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 102 5 = true) := ⟨by decide +kernel⟩
lemma row344 : screen (nextPrime 19 1 4271052807 8394240000) 102 5 = true := tile_row344.h

set_option maxHeartbeats 6400000 in
def tile_row345 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 107 2 = true) := ⟨by decide +kernel⟩
lemma row345 : screen (nextPrime 19 1 4271052807 8394240000) 107 2 = true := tile_row345.h

set_option maxHeartbeats 6400000 in
def tile_row346 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 109 4 = true) := ⟨by decide +kernel⟩
lemma row346 : screen (nextPrime 19 1 4271052807 8394240000) 109 4 = true := tile_row346.h

set_option maxHeartbeats 6400000 in
def tile_row347 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 113 14 = true) := ⟨by decide +kernel⟩
lemma row347 : screen (nextPrime 19 1 4271052807 8394240000) 113 14 = true := tile_row347.h

set_option maxHeartbeats 6400000 in
def tile_row348 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 127 12 = true) := ⟨by decide +kernel⟩
lemma row348 : screen (nextPrime 19 1 4271052807 8394240000) 127 12 = true := tile_row348.h

set_option maxHeartbeats 6400000 in
def tile_row349 : Tile (screen (nextPrime 19 1 4271052807 8394240000) 139 93 = true) := ⟨by decide +kernel⟩
lemma row349 : screen (nextPrime 19 1 4271052807 8394240000) 139 93 = true := tile_row349.h

set_option maxHeartbeats 6400000 in
lemma block281 : slots 19 45 2 [] 4271052807 8394240000 = true := by
  rw [slots]
  exact many_cert (L:=231) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=38) (n:=149) (window_cat (m:=26) (n:=12) (window_cat (m:=17) (n:=9) (window_cat (m:=16) (n:=1) row282 row290) (window_cat (m:=5) (n:=4) row291 (window_cat (m:=1) (n:=3) row300 row301))) (window_cat (m:=3) (n:=9) (window_cat (m:=1) (n:=2) row309 (window_cat (m:=1) (n:=1) row310 row317)) (window_cat (m:=5) (n:=4) row318 (window_cat (m:=1) (n:=3) row324 row325)))) (window_cat (m:=19) (n:=130) (window_cat (m:=6) (n:=13) (window_cat (m:=1) (n:=5) row331 row332) (window_cat (m:=1) (n:=12) row338 (window_cat (m:=11) (n:=1) row339 row343))) (window_cat (m:=11) (n:=119) (window_cat (m:=5) (n:=6) row344 (window_cat (m:=2) (n:=4) row345 row346)) (window_cat (m:=14) (n:=105) row347 (window_cat (m:=12) (n:=93) row348 row349)))))

set_option maxHeartbeats 6400000 in
def tile_row351 : Tile (screen (nextPrime 19 1 132402637017 260483760000) 45 52 = true) := ⟨by decide +kernel⟩
lemma row351 : screen (nextPrime 19 1 132402637017 260483760000) 45 52 = true := tile_row351.h

set_option maxHeartbeats 6400000 in
def tile_row352 : Tile (screen (nextPrime 19 1 132402637017 260483760000) 97 6 = true) := ⟨by decide +kernel⟩
lemma row352 : screen (nextPrime 19 1 132402637017 260483760000) 97 6 = true := tile_row352.h

set_option maxHeartbeats 6400000 in
def tile_row353 : Tile (screen (nextPrime 19 1 132402637017 260483760000) 103 6 = true) := ⟨by decide +kernel⟩
lemma row353 : screen (nextPrime 19 1 132402637017 260483760000) 103 6 = true := tile_row353.h

set_option maxHeartbeats 6400000 in
def tile_row354 : Tile (screen (nextPrime 19 1 132402637017 260483760000) 109 22 = true) := ⟨by decide +kernel⟩
lemma row354 : screen (nextPrime 19 1 132402637017 260483760000) 109 22 = true := tile_row354.h

set_option maxHeartbeats 6400000 in
def tile_row355 : Tile (screen (nextPrime 19 1 132402637017 260483760000) 131 26 = true) := ⟨by decide +kernel⟩
lemma row355 : screen (nextPrime 19 1 132402637017 260483760000) 131 26 = true := tile_row355.h

set_option maxHeartbeats 6400000 in
def tile_row356 : Tile (screen (nextPrime 19 1 132402637017 260483760000) 157 89 = true) := ⟨by decide +kernel⟩
lemma row356 : screen (nextPrime 19 1 132402637017 260483760000) 157 89 = true := tile_row356.h

set_option maxHeartbeats 6400000 in
lemma block350 : slots 19 45 2 [] 132402637017 260483760000 = true := by
  rw [slots]
  exact many_cert (L:=245) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=64) (n:=137) (window_cat (m:=52) (n:=12) row351 (window_cat (m:=6) (n:=6) row352 row353)) (window_cat (m:=22) (n:=115) row354 (window_cat (m:=26) (n:=89) row355 row356)))

set_option maxHeartbeats 6400000 in
def tile_block357 : Tile (slots 19 45 2 [] 4104481747527 8075258880000 = true) := ⟨by decide +kernel⟩
lemma block357 : slots 19 45 2 [] 4104481747527 8075258880000 = true := tile_block357.h

set_option maxHeartbeats 6400000 in
def tile_block358 : Tile (slots 19 45 2 [] 127238934173337 250333287600000 = true) := ⟨by decide +kernel⟩
lemma block358 : slots 19 45 2 [] 127238934173337 250333287600000 = true := tile_block358.h

set_option maxHeartbeats 6400000 in
lemma block280 : slots 19 45 2 [(31,1,false)] 137775897 262320000 = true := by
  rw [slots]
  refine next_exp block281 ?_
  refine next_exp block350 ?_
  refine next_exp block357 ?_
  refine next_exp block358 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row361 : Tile (screen (nextPrime 19 1 123860531403 243712768000) 45 52 = true) := ⟨by decide +kernel⟩
lemma row361 : screen (nextPrime 19 1 123860531403 243712768000) 45 52 = true := tile_row361.h

set_option maxHeartbeats 6400000 in
def tile_row362 : Tile (screen (nextPrime 19 1 123860531403 243712768000) 97 6 = true) := ⟨by decide +kernel⟩
lemma row362 : screen (nextPrime 19 1 123860531403 243712768000) 97 6 = true := tile_row362.h

set_option maxHeartbeats 6400000 in
def tile_row363 : Tile (screen (nextPrime 19 1 123860531403 243712768000) 103 6 = true) := ⟨by decide +kernel⟩
lemma row363 : screen (nextPrime 19 1 123860531403 243712768000) 103 6 = true := tile_row363.h

set_option maxHeartbeats 6400000 in
def tile_row364 : Tile (screen (nextPrime 19 1 123860531403 243712768000) 109 18 = true) := ⟨by decide +kernel⟩
lemma row364 : screen (nextPrime 19 1 123860531403 243712768000) 109 18 = true := tile_row364.h

set_option maxHeartbeats 6400000 in
def tile_row365 : Tile (screen (nextPrime 19 1 123860531403 243712768000) 127 22 = true) := ⟨by decide +kernel⟩
lemma row365 : screen (nextPrime 19 1 123860531403 243712768000) 127 22 = true := tile_row365.h

set_option maxHeartbeats 6400000 in
def tile_row366 : Tile (screen (nextPrime 19 1 123860531403 243712768000) 149 99 = true) := ⟨by decide +kernel⟩
lemma row366 : screen (nextPrime 19 1 123860531403 243712768000) 149 99 = true := tile_row366.h

set_option maxHeartbeats 6400000 in
lemma block360 : slots 19 45 2 [] 123860531403 243712768000 = true := by
  rw [slots]
  exact many_cert (L:=247) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=64) (n:=139) (window_cat (m:=52) (n:=12) row361 (window_cat (m:=6) (n:=6) row362 row363)) (window_cat (m:=18) (n:=121) row364 (window_cat (m:=22) (n:=99) row365 row366)))

set_option maxHeartbeats 6400000 in
def tile_block367 : Tile (slots 19 45 2 [] 3839676473493 7562711832000 = true) := ⟨by decide +kernel⟩
lemma block367 : slots 19 45 2 [] 3839676473493 7562711832000 = true := tile_block367.h

set_option maxHeartbeats 6400000 in
def tile_block368 : Tile (slots 19 45 2 [] 119029970678283 234451682816000 = true) := ⟨by decide +kernel⟩
lemma block368 : slots 19 45 2 [] 119029970678283 234451682816000 = true := tile_block368.h

set_option maxHeartbeats 6400000 in
lemma block359 : slots 19 45 2 [(31,1,false)] 3995501013 7616024000 = true := by
  rw [slots]
  refine next_exp block360 ?_
  refine next_exp block367 ?_
  refine next_exp block368 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block369 : Tile (slots 19 45 2 [(31,1,false)] 115869529377 220873440000 = true) := ⟨by decide +kernel⟩
lemma block369 : slots 19 45 2 [(31,1,false)] 115869529377 220873440000 = true := tile_block369.h

set_option maxHeartbeats 6400000 in
def tile_block370 : Tile (slots 19 45 2 [(31,1,false)] 3360216351933 6405338504000 = true) := ⟨by decide +kernel⟩
lemma block370 : slots 19 45 2 [(31,1,false)] 3360216351933 6405338504000 = true := tile_block370.h

set_option maxHeartbeats 6400000 in
def tile_block371 : Tile (slots 19 45 2 [(31,1,false)] 97446274206057 185754825360000 = true) := ⟨by decide +kernel⟩
lemma block371 : slots 19 45 2 [(31,1,false)] 97446274206057 185754825360000 = true := tile_block371.h

set_option maxHeartbeats 6400000 in
lemma block279 : slots 19 45 2 [(29,1,false),(31,1,false)] 4750893 8744000 = true := by
  rw [slots]
  refine next_exp block280 ?_
  refine next_exp block359 ?_
  refine next_exp block369 ?_
  refine next_exp block370 ?_
  refine next_exp block371 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row375 : Tile (screen (nextPrime 19 1 81150003333 159910272000) 45 56 = true) := ⟨by decide +kernel⟩
lemma row375 : screen (nextPrime 19 1 81150003333 159910272000) 45 56 = true := tile_row375.h

set_option maxHeartbeats 6400000 in
def tile_row376 : Tile (screen (nextPrime 19 1 81150003333 159910272000) 101 6 = true) := ⟨by decide +kernel⟩
lemma row376 : screen (nextPrime 19 1 81150003333 159910272000) 101 6 = true := tile_row376.h

set_option maxHeartbeats 6400000 in
def tile_row377 : Tile (screen (nextPrime 19 1 81150003333 159910272000) 107 6 = true) := ⟨by decide +kernel⟩
lemma row377 : screen (nextPrime 19 1 81150003333 159910272000) 107 6 = true := tile_row377.h

set_option maxHeartbeats 6400000 in
def tile_row378 : Tile (screen (nextPrime 19 1 81150003333 159910272000) 113 18 = true) := ⟨by decide +kernel⟩
lemma row378 : screen (nextPrime 19 1 81150003333 159910272000) 113 18 = true := tile_row378.h

set_option maxHeartbeats 6400000 in
def tile_row379 : Tile (screen (nextPrime 19 1 81150003333 159910272000) 131 8 = true) := ⟨by decide +kernel⟩
lemma row379 : screen (nextPrime 19 1 81150003333 159910272000) 131 8 = true := tile_row379.h

set_option maxHeartbeats 6400000 in
def tile_row380 : Tile (screen (nextPrime 19 1 81150003333 159910272000) 139 18 = true) := ⟨by decide +kernel⟩
lemma row380 : screen (nextPrime 19 1 81150003333 159910272000) 139 18 = true := tile_row380.h

set_option maxHeartbeats 6400000 in
def tile_row381 : Tile (screen (nextPrime 19 1 81150003333 159910272000) 157 34 = true) := ⟨by decide +kernel⟩
lemma row381 : screen (nextPrime 19 1 81150003333 159910272000) 157 34 = true := tile_row381.h

set_option maxHeartbeats 6400000 in
def tile_row382 : Tile (screen (nextPrime 19 1 81150003333 159910272000) 191 81 = true) := ⟨by decide +kernel⟩
lemma row382 : screen (nextPrime 19 1 81150003333 159910272000) 191 81 = true := tile_row382.h

set_option maxHeartbeats 6400000 in
lemma block374 : slots 19 45 2 [] 81150003333 159910272000 = true := by
  rw [slots]
  exact many_cert (L:=271) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=86) (n:=141) (window_cat (m:=62) (n:=24) (window_cat (m:=56) (n:=6) row375 row376) (window_cat (m:=6) (n:=18) row377 row378)) (window_cat (m:=26) (n:=115) (window_cat (m:=8) (n:=18) row379 row380) (window_cat (m:=34) (n:=81) row381 row382)))

set_option maxHeartbeats 6400000 in
def tile_block383 : Tile (slots 19 45 2 [] 2515650103323 4962215628000 = true) := ⟨by decide +kernel⟩
lemma block383 : slots 19 45 2 [] 2515650103323 4962215628000 = true := tile_block383.h

set_option maxHeartbeats 6400000 in
def tile_block384 : Tile (slots 19 45 2 [] 77985153203013 153833681664000 = true) := ⟨by decide +kernel⟩
lemma block384 : slots 19 45 2 [] 77985153203013 153833681664000 = true := tile_block384.h

set_option maxHeartbeats 6400000 in
lemma block373 : slots 19 45 2 [(31,1,false)] 2617742043 4997196000 = true := by
  rw [slots]
  refine next_exp block374 ?_
  refine next_exp block383 ?_
  refine next_exp block384 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block385 : Tile (slots 19 45 2 [(31,1,false)] 75914519247 145085257200 = true) := ⟨by decide +kernel⟩
lemma block385 : slots 19 45 2 [(31,1,false)] 75914519247 145085257200 = true := tile_block385.h

set_option maxHeartbeats 6400000 in
def tile_block386 : Tile (slots 19 45 2 [(31,1,false)] 2201521058163 4207639032000 = true) := ⟨by decide +kernel⟩
lemma block386 : slots 19 45 2 [(31,1,false)] 2201521058163 4207639032000 = true := tile_block386.h

set_option maxHeartbeats 6400000 in
def tile_block387 : Tile (slots 19 45 2 [(31,1,false)] 63844110686727 122021698501200 = true) := ⟨by decide +kernel⟩
lemma block387 : slots 19 45 2 [(31,1,false)] 63844110686727 122021698501200 = true := tile_block387.h

set_option maxHeartbeats 6400000 in
lemma block372 : slots 19 45 2 [(29,1,false),(31,1,false)] 90266967 166573200 = true := by
  rw [slots]
  refine next_exp block373 ?_
  refine next_exp block385 ?_
  refine next_exp block386 ?_
  refine next_exp block387 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block388 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 1715072373 3165328000 = true) := ⟨by decide +kernel⟩
lemma block388 : slots 19 45 2 [(29,1,false),(31,1,false)] 1715072373 3165328000 = true := tile_block388.h

set_option maxHeartbeats 6400000 in
def tile_block389 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 32586375087 60141669200 = true) := ⟨by decide +kernel⟩
lemma block389 : slots 19 45 2 [(29,1,false),(31,1,false)] 32586375087 60141669200 = true := tile_block389.h

set_option maxHeartbeats 6400000 in
def tile_block390 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 619141126653 1142692152000 = true) := ⟨by decide +kernel⟩
lemma block390 : slots 19 45 2 [(29,1,false),(31,1,false)] 619141126653 1142692152000 = true := tile_block390.h

set_option maxHeartbeats 6400000 in
def tile_block391 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 11763681406407 21711151325200 = true) := ⟨by decide +kernel⟩
lemma block391 : slots 19 45 2 [(29,1,false),(31,1,false)] 11763681406407 21711151325200 = true := tile_block391.h

set_option maxHeartbeats 6400000 in
def tile_block392 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 223509946721733 412511875616000 = true) := ⟨by decide +kernel⟩
lemma block392 : slots 19 45 2 [(29,1,false),(31,1,false)] 223509946721733 412511875616000 = true := tile_block392.h

set_option maxHeartbeats 6400000 in
lemma block278 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 250047 437200 = true := by
  rw [slots]
  refine next_exp block279 ?_
  refine next_exp block372 ?_
  refine next_exp block388 ?_
  refine next_exp block389 ?_
  refine next_exp block390 ?_
  refine next_exp block391 ?_
  refine next_exp block392 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row397 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 45 26 = true) := ⟨by decide +kernel⟩
lemma row397 : screen (nextPrime 19 1 29897369649 58780665600) 45 26 = true := tile_row397.h

set_option maxHeartbeats 6400000 in
def tile_row398 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 71 2 = true) := ⟨by decide +kernel⟩
lemma row398 : screen (nextPrime 19 1 29897369649 58780665600) 71 2 = true := tile_row398.h

set_option maxHeartbeats 6400000 in
def tile_row399 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 73 6 = true) := ⟨by decide +kernel⟩
lemma row399 : screen (nextPrime 19 1 29897369649 58780665600) 73 6 = true := tile_row399.h

set_option maxHeartbeats 6400000 in
def tile_row400 : Tile (screen (nextPrime 19 0 2361892202271 4702453248000) 81 496 = true) := ⟨by decide +kernel⟩
lemma row400 : screen (nextPrime 19 0 2361892202271 4702453248000) 81 496 = true := tile_row400.h

set_option maxHeartbeats 6400000 in
def tile_row401 : Tile (screen (nextPrime 19 0 2361892202271 4702453248000) 577 88 = true) := ⟨by decide +kernel⟩
lemma row401 : screen (nextPrime 19 0 2361892202271 4702453248000) 577 88 = true := tile_row401.h

set_option maxHeartbeats 6400000 in
lemma row402 : scan 19 1 81 2361892202271 4702453248000 = true := by
  exact many_cert (L:=664) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=496) (n:=88) row400 row401)

set_option maxHeartbeats 6400000 in
def tile_row403 : Tile (scan 19 1 81 186589483979409 371552587257600 = true) := ⟨by decide +kernel⟩
lemma row403 : scan 19 1 81 186589483979409 371552587257600 = true := tile_row403.h

set_option maxHeartbeats 6400000 in
lemma row404 : nextPrime 19 1 29897369649 58780665600 79 = true := by
  unfold nextPrime
  refine next_exp row402 ?_
  refine next_exp row403 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row405 : screen (nextPrime 19 1 29897369649 58780665600) 79 1 = true := by
  exact window_one row404

set_option maxHeartbeats 6400000 in
def tile_row406 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 80 9 = true) := ⟨by decide +kernel⟩
lemma row406 : screen (nextPrime 19 1 29897369649 58780665600) 80 9 = true := tile_row406.h

set_option maxHeartbeats 6400000 in
def tile_row407 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 89 8 = true) := ⟨by decide +kernel⟩
lemma row407 : screen (nextPrime 19 1 29897369649 58780665600) 89 8 = true := tile_row407.h

set_option maxHeartbeats 6400000 in
def tile_row408 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 97 4 = true) := ⟨by decide +kernel⟩
lemma row408 : screen (nextPrime 19 1 29897369649 58780665600) 97 4 = true := tile_row408.h

set_option maxHeartbeats 6400000 in
def tile_row409 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 101 2 = true) := ⟨by decide +kernel⟩
lemma row409 : screen (nextPrime 19 1 29897369649 58780665600) 101 2 = true := tile_row409.h

set_option maxHeartbeats 6400000 in
def tile_row410 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 103 4 = true) := ⟨by decide +kernel⟩
lemma row410 : screen (nextPrime 19 1 29897369649 58780665600) 103 4 = true := tile_row410.h

set_option maxHeartbeats 6400000 in
def tile_row411 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 107 2 = true) := ⟨by decide +kernel⟩
lemma row411 : screen (nextPrime 19 1 29897369649 58780665600) 107 2 = true := tile_row411.h

set_option maxHeartbeats 6400000 in
def tile_row412 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 109 4 = true) := ⟨by decide +kernel⟩
lemma row412 : screen (nextPrime 19 1 29897369649 58780665600) 109 4 = true := tile_row412.h

set_option maxHeartbeats 6400000 in
def tile_row413 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 113 24 = true) := ⟨by decide +kernel⟩
lemma row413 : screen (nextPrime 19 1 29897369649 58780665600) 113 24 = true := tile_row413.h

set_option maxHeartbeats 6400000 in
def tile_row414 : Tile (screen (nextPrime 19 1 29897369649 58780665600) 137 99 = true) := ⟨by decide +kernel⟩
lemma row414 : screen (nextPrime 19 1 29897369649 58780665600) 137 99 = true := tile_row414.h

set_option maxHeartbeats 6400000 in
lemma block396 : slots 19 45 2 [] 29897369649 58780665600 = true := by
  rw [slots]
  exact many_cert (L:=235) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=52) (n:=139) (window_cat (m:=34) (n:=18) (window_cat (m:=26) (n:=8) row397 (window_cat (m:=2) (n:=6) row398 row399)) (window_cat (m:=1) (n:=17) row405 (window_cat (m:=9) (n:=8) row406 row407))) (window_cat (m:=10) (n:=129) (window_cat (m:=4) (n:=6) row408 (window_cat (m:=2) (n:=4) row409 row410)) (window_cat (m:=6) (n:=123) (window_cat (m:=2) (n:=4) row411 row412) (window_cat (m:=24) (n:=99) row413 row414))))

set_option maxHeartbeats 6400000 in
def tile_block415 : Tile (slots 19 45 2 [] 926818459119 1824037529400 = true) := ⟨by decide +kernel⟩
lemma block415 : slots 19 45 2 [] 926818459119 1824037529400 = true := tile_block415.h

set_option maxHeartbeats 6400000 in
def tile_block416 : Tile (slots 19 45 2 [] 28731372232689 56547000307200 = true) := ⟨by decide +kernel⟩
lemma block416 : slots 19 45 2 [] 28731372232689 56547000307200 = true := tile_block416.h

set_option maxHeartbeats 6400000 in
lemma block395 : slots 19 45 2 [(31,1,false)] 964431279 1836895800 = true := by
  rw [slots]
  refine next_exp block396 ?_
  refine next_exp block415 ?_
  refine next_exp block416 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block417 : Tile (slots 19 45 2 [(31,1,false)] 27968507091 53331208060 = true) := ⟨by decide +kernel⟩
lemma block417 : slots 19 45 2 [(31,1,false)] 27968507091 53331208060 = true := tile_block417.h

set_option maxHeartbeats 6400000 in
def tile_block418 : Tile (slots 19 45 2 [(31,1,false)] 811086705639 1546666263600 = true) := ⟨by decide +kernel⟩
lemma block418 : slots 19 45 2 [(31,1,false)] 811086705639 1546666263600 = true := tile_block418.h

set_option maxHeartbeats 6400000 in
def tile_block419 : Tile (slots 19 45 2 [(31,1,false)] 23521514463531 44853382874260 = true) := ⟨by decide +kernel⟩
lemma block419 : slots 19 45 2 [(31,1,false)] 23521514463531 44853382874260 = true := tile_block419.h

set_option maxHeartbeats 6400000 in
lemma block394 : slots 19 45 2 [(29,1,false),(31,1,false)] 33256251 61229860 = true := by
  rw [slots]
  refine next_exp block395 ?_
  refine next_exp block417 ?_
  refine next_exp block418 ?_
  refine next_exp block419 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block420 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 631868769 1166428833 = true) := ⟨by decide +kernel⟩
lemma block420 : slots 19 45 2 [(29,1,false),(31,1,false)] 631868769 1166428833 = true := tile_block420.h

set_option maxHeartbeats 6400000 in
def tile_block421 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 12005506611 22165209320 = true) := ⟨by decide +kernel⟩
lemma block421 : slots 19 45 2 [(29,1,false),(31,1,false)] 12005506611 22165209320 = true := tile_block421.h

set_option maxHeartbeats 6400000 in
def tile_block422 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 228104625609 421142038573 = true) := ⟨by decide +kernel⟩
lemma block422 : slots 19 45 2 [(29,1,false),(31,1,false)] 228104625609 421142038573 = true := tile_block422.h

set_option maxHeartbeats 6400000 in
def tile_block423 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 4333987886571 8001701794380 = true) := ⟨by decide +kernel⟩
lemma block423 : slots 19 45 2 [(29,1,false),(31,1,false)] 4333987886571 8001701794380 = true := tile_block423.h

set_option maxHeartbeats 6400000 in
def tile_block424 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 82345769844849 152032337154713 = true) := ⟨by decide +kernel⟩
lemma block424 : slots 19 45 2 [(29,1,false),(31,1,false)] 82345769844849 152032337154713 = true := tile_block424.h

set_option maxHeartbeats 6400000 in
lemma block393 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 1750329 3061493 = true := by
  rw [slots]
  refine next_exp block394 ?_
  refine next_exp block420 ?_
  refine next_exp block421 ?_
  refine next_exp block422 ?_
  refine next_exp block423 ?_
  refine next_exp block424 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row429 : Tile (screen (nextPrime 19 1 209281587543 411485644800) 45 56 = true) := ⟨by decide +kernel⟩
lemma row429 : screen (nextPrime 19 1 209281587543 411485644800) 45 56 = true := tile_row429.h

set_option maxHeartbeats 6400000 in
def tile_row430 : Tile (screen (nextPrime 19 1 209281587543 411485644800) 101 12 = true) := ⟨by decide +kernel⟩
lemma row430 : screen (nextPrime 19 1 209281587543 411485644800) 101 12 = true := tile_row430.h

set_option maxHeartbeats 6400000 in
def tile_row431 : Tile (screen (nextPrime 19 1 209281587543 411485644800) 113 36 = true) := ⟨by decide +kernel⟩
lemma row431 : screen (nextPrime 19 1 209281587543 411485644800) 113 36 = true := tile_row431.h

set_option maxHeartbeats 6400000 in
def tile_row432 : Tile (screen (nextPrime 19 1 209281587543 411485644800) 149 88 = true) := ⟨by decide +kernel⟩
lemma row432 : screen (nextPrime 19 1 209281587543 411485644800) 149 88 = true := tile_row432.h

set_option maxHeartbeats 6400000 in
lemma block428 : slots 19 45 2 [] 209281587543 411485644800 = true := by
  rw [slots]
  exact many_cert (L:=236) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=68) (n:=124) (window_cat (m:=56) (n:=12) row429 row430) (window_cat (m:=36) (n:=88) row431 row432))

set_option maxHeartbeats 6400000 in
def tile_block433 : Tile (slots 19 45 2 [] 6487729213833 12768913915200 = true) := ⟨by decide +kernel⟩
lemma block433 : slots 19 45 2 [] 6487729213833 12768913915200 = true := tile_block433.h

set_option maxHeartbeats 6400000 in
def tile_block434 : Tile (slots 19 45 2 [] 201119605628823 395849190297600 = true) := ⟨by decide +kernel⟩
lemma block434 : slots 19 45 2 [] 201119605628823 395849190297600 = true := tile_block434.h

set_option maxHeartbeats 6400000 in
lemma block427 : slots 19 45 2 [(31,1,false)] 6751018953 12858926400 = true := by
  rw [slots]
  refine next_exp block428 ?_
  refine next_exp block433 ?_
  refine next_exp block434 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block435 : Tile (slots 19 45 2 [(31,1,false)] 195779549637 373337496480 = true) := ⟨by decide +kernel⟩
lemma block435 : slots 19 45 2 [(31,1,false)] 195779549637 373337496480 = true := tile_block435.h

set_option maxHeartbeats 6400000 in
def tile_block436 : Tile (slots 19 45 2 [(31,1,false)] 5677606939473 10827216028800 = true) := ⟨by decide +kernel⟩
lemma block436 : slots 19 45 2 [(31,1,false)] 5677606939473 10827216028800 = true := tile_block436.h

set_option maxHeartbeats 6400000 in
def tile_block437 : Tile (slots 19 45 2 [(31,1,false)] 164650601244717 313989693466080 = true) := ⟨by decide +kernel⟩
lemma block437 : slots 19 45 2 [(31,1,false)] 164650601244717 313989693466080 = true := tile_block437.h

set_option maxHeartbeats 6400000 in
lemma block426 : slots 19 45 2 [(29,1,false),(31,1,false)] 232793757 428630880 = true := by
  rw [slots]
  refine next_exp block427 ?_
  refine next_exp block435 ?_
  refine next_exp block436 ?_
  refine next_exp block437 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block438 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 4423081383 8165418264 = true) := ⟨by decide +kernel⟩
lemma block438 : slots 19 45 2 [(29,1,false),(31,1,false)] 4423081383 8165418264 = true := tile_block438.h

set_option maxHeartbeats 6400000 in
def tile_block439 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 84038546277 155164378560 = true) := ⟨by decide +kernel⟩
lemma block439 : slots 19 45 2 [(29,1,false),(31,1,false)] 84038546277 155164378560 = true := tile_block439.h

set_option maxHeartbeats 6400000 in
def tile_block440 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 1596732379263 2948144624184 = true) := ⟨by decide +kernel⟩
lemma block440 : slots 19 45 2 [(29,1,false),(31,1,false)] 1596732379263 2948144624184 = true := tile_block440.h

set_option maxHeartbeats 6400000 in
def tile_block441 : Tile (slots 19 45 2 [(29,1,false),(31,1,false)] 30337915205997 56014769291040 = true) := ⟨by decide +kernel⟩
lemma block441 : slots 19 45 2 [(29,1,false),(31,1,false)] 30337915205997 56014769291040 = true := tile_block441.h

set_option maxHeartbeats 6400000 in
lemma block425 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 12252303 21431544 = true := by
  rw [slots]
  refine next_exp block426 ?_
  refine next_exp block438 ?_
  refine next_exp block439 ?_
  refine next_exp block440 ?_
  refine next_exp block441 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block442 : Tile (slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 85766121 150021901 = true) := ⟨by decide +kernel⟩
lemma block442 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 85766121 150021901 = true := tile_block442.h

set_option maxHeartbeats 6400000 in
def tile_block443 : Tile (slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 600362847 1050154400 = true) := ⟨by decide +kernel⟩
lemma block443 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 600362847 1050154400 = true := tile_block443.h

set_option maxHeartbeats 6400000 in
def tile_block444 : Tile (slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 4202539929 7351081893 = true) := ⟨by decide +kernel⟩
lemma block444 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 4202539929 7351081893 = true := tile_block444.h

set_option maxHeartbeats 6400000 in
def tile_block445 : Tile (slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 29417779503 51457574344 = true) := ⟨by decide +kernel⟩
lemma block445 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 29417779503 51457574344 = true := tile_block445.h

set_option maxHeartbeats 6400000 in
def tile_block446 : Tile (slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 205924456521 360203021501 = true) := ⟨by decide +kernel⟩
lemma block446 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 205924456521 360203021501 = true := tile_block446.h

set_option maxHeartbeats 6400000 in
def tile_block447 : Tile (slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 1441471195647 2521421151600 = true) := ⟨by decide +kernel⟩
lemma block447 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 1441471195647 2521421151600 = true := tile_block447.h

set_option maxHeartbeats 6400000 in
def tile_block448 : Tile (slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 10090298369529 17649948062293 = true) := ⟨by decide +kernel⟩
lemma block448 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 10090298369529 17649948062293 = true := tile_block448.h

set_option maxHeartbeats 6400000 in
def tile_block449 : Tile (slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 70632088586703 123549636437144 = true) := ⟨by decide +kernel⟩
lemma block449 : slots 19 45 2 [(19,1,false),(29,1,false),(31,1,false)] 70632088586703 123549636437144 = true := tile_block449.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 45 2 [(7,2,false),(19,1,false),(29,1,false),(31,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block278 ?_
  refine next_exp block393 ?_
  refine next_exp block425 ?_
  refine next_exp block442 ?_
  refine next_exp block443 ?_
  refine next_exp block444 ?_
  refine next_exp block445 ?_
  refine next_exp block446 ?_
  refine next_exp block447 ?_
  refine next_exp block448 ?_
  refine next_exp block449 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all743 : slots 19 45 2 [(3,6,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)] 45 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 45 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(45^4) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all743 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 45 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 610150401) res7 (by decide : 0 < (610150401:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=2) (by decide : 20 ≤ 45) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part5

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change (Close [(3,6,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(43,1,false)] 45 3 ∧
    Close [(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)] 53 4) → Close [(3,6,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false)] 33 4
  rintro ⟨h0,h1⟩
  exact (splitExp [(3,6,true)] (p:=7) (e:=1) (D:=[(19,1,false),(29,1,false),(31,1,false)]) (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=3) (D:=[(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part0.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part1.result (firstCut (p:=43) (r:=3) (D:=[(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,6,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(43,1,false)]) (L:=45) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=3) (D:=[(3,6,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part2.result (noPrime (K:=49) (L:=53) (by decide +kernel) h1)))))))) (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=3) (D:=[(3,6,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part3.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,6,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part4.result (firstCut (p:=43) (r:=3) (D:=[(3,6,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,6,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(43,1,false)]) (L:=45) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) Part5.result))))))
