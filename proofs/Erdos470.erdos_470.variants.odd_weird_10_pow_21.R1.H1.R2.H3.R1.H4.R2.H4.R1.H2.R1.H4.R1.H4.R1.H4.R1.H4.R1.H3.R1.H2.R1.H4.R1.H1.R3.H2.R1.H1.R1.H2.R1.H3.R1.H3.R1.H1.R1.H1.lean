import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 31, 37]
def middle : List ℕ := [57, 63, 81, 93, 111, 133, 171, 189, 217, 243, 259, 279, 333, 399, 513, 567, 589, 651, 703, 729, 777, 837, 999, 1147, 1197, 1539, 1701, 1767, 1953, 2109, 2331, 2511, 2997, 3441, 3591, 4123, 4617, 4921, 5103, 5301, 5859, 6327, 6993, 7533, 8029, 8991, 10323, 10773, 12369, 13851, 14763, 15903, 17577, 18981, 20979, 21793, 22599, 24087, 26973, 30969, 32319, 37107, 44289, 47709, 52731, 56943, 62937, 65379, 72261, 92907, 96957, 111321, 132867, 143127, 152551, 158193, 170829, 188811, 196137, 216783, 278721, 333963, 398601, 429381, 457653, 512487, 588411, 650349, 836163, 1001889, 1195803, 1372959, 1765233, 1951047, 3005667, 3587409, 4118877, 5295699, 5853141, 12356631, 15887097, 37069893]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 111209679 :=
  checked small middle 19 (111209679/2) 118 111209679 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 111209679 7 13 :=
  rep_checked 111209679 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 111209679 19 37 :=
  rep_checked 111209679 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 111209679 31 76 :=
  rep_checked 111209679 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 111209679 37 79 :=
  rep_checked 111209679 37 79 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 39, 3, 4, 79, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row6 : Tile (screen (nextPrime 19 1 111209679 212654080) 39 4 = true) := ⟨by decide +kernel⟩
lemma row6 : screen (nextPrime 19 1 111209679 212654080) 39 4 = true := tile_row6.h

set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (scan 19 1 45 4782016197 9356779520 = true) := ⟨by decide +kernel⟩
lemma row7 : scan 19 1 45 4782016197 9356779520 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (scan 19 1 45 205626696471 402554173440 = true) := ⟨by decide +kernel⟩
lemma row8 : scan 19 1 45 205626696471 402554173440 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (scan 19 1 45 8841947948253 17310042112000 = true) := ⟨by decide +kernel⟩
lemma row9 : scan 19 1 45 8841947948253 17310042112000 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (scan 19 1 45 380203761774879 744332023470080 = true) := ⟨by decide +kernel⟩
lemma row10 : scan 19 1 45 380203761774879 744332023470080 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
lemma row11 : nextPrime 19 1 111209679 212654080 43 = true := by
  unfold nextPrime
  refine next_exp row7 ?_
  refine next_exp row8 ?_
  refine next_exp row9 ?_
  refine next_exp row10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row12 : screen (nextPrime 19 1 111209679 212654080) 43 1 = true := by
  exact window_one row11

set_option maxHeartbeats 6400000 in
def tile_row13 : Tile (screen (nextPrime 19 1 111209679 212654080) 44 15 = true) := ⟨by decide +kernel⟩
lemma row13 : screen (nextPrime 19 1 111209679 212654080) 44 15 = true := tile_row13.h

set_option maxHeartbeats 6400000 in
def tile_row14 : Tile (screen (nextPrime 19 1 111209679 212654080) 59 33 = true) := ⟨by decide +kernel⟩
lemma row14 : screen (nextPrime 19 1 111209679 212654080) 59 33 = true := tile_row14.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 39 2 [] 111209679 212654080 = true := by
  rw [slots]
  exact many_cert (L:=91) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=5) (n:=48) (window_cat (m:=4) (n:=1) row6 row12) (window_cat (m:=15) (n:=33) row13 row14))

set_option maxHeartbeats 6400000 in
def tile_row16 : Tile (screen (nextPrime 19 1 4114758123 7873797120) 39 4 = true) := ⟨by decide +kernel⟩
lemma row16 : screen (nextPrime 19 1 4114758123 7873797120) 39 4 = true := tile_row16.h

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 19 1 4114758123 7873797120) 43 4 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 19 1 4114758123 7873797120) 43 4 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 19 1 4114758123 7873797120) 47 46 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 19 1 4114758123 7873797120) 47 46 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 39 2 [] 4114758123 7873797120 = true := by
  rw [slots]
  exact many_cert (L:=92) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=4) (n:=50) row16 (window_cat (m:=4) (n:=46) row17 row18))

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 39 2 [] 152246050551 291336089600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 39 2 [] 5633103870387 10779440911360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 39 2 [] 208424843204319 398839319316480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 39 2 [(37,1,false)] 3005667 5596160 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block15 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row24 : Tile (screen (nextPrime 19 1 3447500049 6598921920) 39 4 = true) := ⟨by decide +kernel⟩
lemma row24 : screen (nextPrime 19 1 3447500049 6598921920) 39 4 = true := tile_row24.h

set_option maxHeartbeats 6400000 in
def tile_row25 : Tile (screen (nextPrime 19 1 3447500049 6598921920) 43 10 = true) := ⟨by decide +kernel⟩
lemma row25 : screen (nextPrime 19 1 3447500049 6598921920) 43 10 = true := tile_row25.h

set_option maxHeartbeats 6400000 in
def tile_row26 : Tile (screen (nextPrime 19 1 3447500049 6598921920) 53 41 = true) := ⟨by decide +kernel⟩
lemma row26 : screen (nextPrime 19 1 3447500049 6598921920) 53 41 = true := tile_row26.h

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 39 2 [] 3447500049 6598921920 = true := by
  rw [slots]
  exact many_cert (L:=93) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=4) (n:=51) row24 (window_cat (m:=10) (n:=41) row25 row26))

set_option maxHeartbeats 6400000 in
def tile_row28 : Tile (screen (nextPrime 19 1 127557501813 244333766880) 39 22 = true) := ⟨by decide +kernel⟩
lemma row28 : screen (nextPrime 19 1 127557501813 244333766880) 39 22 = true := tile_row28.h

set_option maxHeartbeats 6400000 in
def tile_row29 : Tile (screen (nextPrime 19 1 127557501813 244333766880) 61 34 = true) := ⟨by decide +kernel⟩
lemma row29 : screen (nextPrime 19 1 127557501813 244333766880) 61 34 = true := tile_row29.h

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 39 2 [] 127557501813 244333766880 = true := by
  rw [slots]
  exact many_cert (L:=94) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=22) (n:=34) row28 row29)

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 39 2 [] 4719627567081 9040523030400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 39 2 [] 174626219981997 334499525780640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 39 2 [(37,1,false)] 93175677 173655840 = true := by
  rw [slots]
  refine next_exp block23 ?_
  refine next_exp block27 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row34 : Tile (screen (nextPrime 19 1 106872501519 204573224960) 39 28 = true) := ⟨by decide +kernel⟩
lemma row34 : screen (nextPrime 19 1 106872501519 204573224960) 39 28 = true := tile_row34.h

set_option maxHeartbeats 6400000 in
def tile_row35 : Tile (screen (nextPrime 19 1 106872501519 204573224960) 67 27 = true) := ⟨by decide +kernel⟩
lemma row35 : screen (nextPrime 19 1 106872501519 204573224960) 67 27 = true := tile_row35.h

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 39 2 [] 106872501519 204573224960 = true := by
  rw [slots]
  exact many_cert (L:=93) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=27) row34 row35)

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 39 2 [] 3954282556203 7574592829440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 39 2 [] 146308454579511 280265318195200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 39 2 [(37,1,false)] 2888445987 5383505920 = true := by
  rw [slots]
  refine next_exp block33 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 39 2 [(37,1,false)] 89541825597 166888858400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 39 2 [(37,1,false)] 2775796593507 5173554785280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 39 2 [(37,1,false)] 86049694398717 160380198518560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 39 2 [(31,1,false),(37,1,false)] 96957 174880 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block22 ?_
  refine next_exp block32 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row44 : Tile (screen (nextPrime 19 1 2112983901 4051060224) 39 4 = true) := ⟨by decide +kernel⟩
lemma row44 : screen (nextPrime 19 1 2112983901 4051060224) 39 4 = true := tile_row44.h

set_option maxHeartbeats 6400000 in
def tile_row45 : Tile (screen (nextPrime 19 1 2112983901 4051060224) 43 4 = true) := ⟨by decide +kernel⟩
lemma row45 : screen (nextPrime 19 1 2112983901 4051060224) 43 4 = true := tile_row45.h

set_option maxHeartbeats 6400000 in
def tile_row46 : Tile (screen (nextPrime 19 1 2112983901 4051060224) 47 14 = true) := ⟨by decide +kernel⟩
lemma row46 : screen (nextPrime 19 1 2112983901 4051060224) 47 14 = true := tile_row46.h

set_option maxHeartbeats 6400000 in
def tile_row47 : Tile (screen (nextPrime 19 1 2112983901 4051060224) 61 36 = true) := ⟨by decide +kernel⟩
lemma row47 : screen (nextPrime 19 1 2112983901 4051060224) 61 36 = true := tile_row47.h

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 39 2 [] 2112983901 4051060224 = true := by
  rw [slots]
  exact many_cert (L:=96) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=50) (window_cat (m:=4) (n:=4) row44 row45) (window_cat (m:=14) (n:=36) row46 row47))

set_option maxHeartbeats 6400000 in
def tile_row49 : Tile (screen (nextPrime 19 1 78180404337 149995835136) 39 14 = true) := ⟨by decide +kernel⟩
lemma row49 : screen (nextPrime 19 1 78180404337 149995835136) 39 14 = true := tile_row49.h

set_option maxHeartbeats 6400000 in
def tile_row50 : Tile (screen (nextPrime 19 1 78180404337 149995835136) 53 46 = true) := ⟨by decide +kernel⟩
lemma row50 : screen (nextPrime 19 1 78180404337 149995835136) 53 46 = true := tile_row50.h

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 39 2 [] 78180404337 149995835136 = true := by
  rw [slots]
  exact many_cert (L:=98) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=14) (n:=46) row49 row50)

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 39 2 [] 2892674960469 5549952506880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 39 2 [] 107028973537353 205348349361408 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 39 2 [(37,1,false)] 57107673 106606848 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block48 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row55 : Tile (screen (nextPrime 19 1 65502500931 125709462576) 39 8 = true) := ⟨by decide +kernel⟩
lemma row55 : screen (nextPrime 19 1 65502500931 125709462576) 39 8 = true := tile_row55.h

set_option maxHeartbeats 6400000 in
def tile_row56 : Tile (screen (nextPrime 19 1 65502500931 125709462576) 47 52 = true) := ⟨by decide +kernel⟩
lemma row56 : screen (nextPrime 19 1 65502500931 125709462576) 47 52 = true := tile_row56.h

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 39 2 [] 65502500931 125709462576 = true := by
  rw [slots]
  exact many_cert (L:=98) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=52) row55 row56)

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 39 2 [] 2423592534447 4654558259064 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 39 2 [] 89672923774539 172221963729120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 39 2 [(37,1,false)] 1770337863 3308143752 = true := by
  rw [slots]
  refine next_exp block54 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 39 2 [(37,1,false)] 54880473753 102555787776 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 39 2 [(37,1,false)] 1701294686343 3179232752520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 39 2 [(37,1,false)] 52740135276633 98556218659584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 39 2 [(31,1,false),(37,1,false)] 1842183 3331464 = true := by
  rw [slots]
  refine next_exp block42 ?_
  refine next_exp block53 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row65 : Tile (screen (nextPrime 19 1 40146694119 76980776960) 39 8 = true) := ⟨by decide +kernel⟩
lemma row65 : screen (nextPrime 19 1 40146694119 76980776960) 39 8 = true := tile_row65.h

set_option maxHeartbeats 6400000 in
def tile_row66 : Tile (screen (nextPrime 19 1 40146694119 76980776960) 47 50 = true) := ⟨by decide +kernel⟩
lemma row66 : screen (nextPrime 19 1 40146694119 76980776960) 47 50 = true := tile_row66.h

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 39 2 [] 40146694119 76980776960 = true := by
  rw [slots]
  exact many_cert (L:=96) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=50) row65 row66)

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 39 2 [] 1485427682403 2850314557440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 39 2 [] 54960824248911 105463664435200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 39 2 [(37,1,false)] 1085045787 2025809920 = true := by
  rw [slots]
  refine next_exp block64 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 39 2 [(37,1,false)] 33636419397 62863414080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 39 2 [(37,1,false)] 1042729001307 1948829143040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 39 2 [(37,1,false)] 32324599040517 60413766740800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 39 2 [(31,1,false),(37,1,false)] 35001477 63306560 = true := by
  rw [slots]
  refine next_exp block63 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 39 2 [(31,1,false),(37,1,false)] 665028063 1202833384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 39 2 [(31,1,false),(37,1,false)] 12635533197 22853843040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 39 2 [(31,1,false),(37,1,false)] 240075130743 434223026504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 39 2 [(31,1,false),(37,1,false)] 4561427484117 8250237512320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 39 2 [(31,1,false),(37,1,false)] 86667122198223 156754512742824 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 5103 8744 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block41 ?_
  refine next_exp block62 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row81 : Tile (screen (nextPrime 19 1 778467753 1515160320) 39 2 = true) := ⟨by decide +kernel⟩
lemma row81 : screen (nextPrime 19 1 778467753 1515160320) 39 2 = true := tile_row81.h

set_option maxHeartbeats 6400000 in
def tile_row82 : Tile (screen (nextPrime 19 0 31917177873 63636733440) 43 310 = true) := ⟨by decide +kernel⟩
lemma row82 : screen (nextPrime 19 0 31917177873 63636733440) 43 310 = true := tile_row82.h

set_option maxHeartbeats 6400000 in
def tile_row83 : Tile (screen (nextPrime 19 0 31917177873 63636733440) 353 48 = true) := ⟨by decide +kernel⟩
lemma row83 : screen (nextPrime 19 0 31917177873 63636733440) 353 48 = true := tile_row83.h

set_option maxHeartbeats 6400000 in
def tile_row84 : Tile (screen (nextPrime 19 0 31917177873 63636733440) 401 128 = true) := ⟨by decide +kernel⟩
lemma row84 : screen (nextPrime 19 0 31917177873 63636733440) 401 128 = true := tile_row84.h

set_option maxHeartbeats 6400000 in
def tile_row85 : Tile (screen (nextPrime 19 0 31917177873 63636733440) 529 441 = true) := ⟨by decide +kernel⟩
lemma row85 : screen (nextPrime 19 0 31917177873 63636733440) 529 441 = true := tile_row85.h

set_option maxHeartbeats 6400000 in
lemma row86 : scan 19 1 43 31917177873 63636733440 = true := by
  exact many_cert (L:=969) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=358) (n:=569) (window_cat (m:=310) (n:=48) row82 row83) (window_cat (m:=128) (n:=441) row84 row85))

set_option maxHeartbeats 6400000 in
def tile_row87 : Tile (screen (nextPrime 19 0 1308604292793 2610621231360) 43 768 = true) := ⟨by decide +kernel⟩
lemma row87 : screen (nextPrime 19 0 1308604292793 2610621231360) 43 768 = true := tile_row87.h

set_option maxHeartbeats 6400000 in
def tile_row88 : Tile (screen (nextPrime 19 0 1308604292793 2610621231360) 811 214 = true) := ⟨by decide +kernel⟩
lemma row88 : screen (nextPrime 19 0 1308604292793 2610621231360) 811 214 = true := tile_row88.h

set_option maxHeartbeats 6400000 in
lemma row89 : scan 19 1 43 1308604292793 2610621231360 = true := by
  exact many_cert (L:=1024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=768) (n:=214) row87 row88)

set_option maxHeartbeats 6400000 in
def tile_row90 : Tile (scan 19 1 43 53652776004513 107036985646080 = true) := ⟨by decide +kernel⟩
lemma row90 : scan 19 1 43 53652776004513 107036985646080 = true := tile_row90.h

set_option maxHeartbeats 6400000 in
def tile_row91 : Tile (scan 19 1 43 2199763816185033 4388517926649600 = true) := ⟨by decide +kernel⟩
lemma row91 : scan 19 1 43 2199763816185033 4388517926649600 = true := tile_row91.h

set_option maxHeartbeats 6400000 in
lemma row92 : nextPrime 19 1 778467753 1515160320 41 = true := by
  unfold nextPrime
  refine next_exp row86 ?_
  refine next_exp row89 ?_
  refine next_exp row90 ?_
  refine next_exp row91 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row93 : screen (nextPrime 19 1 778467753 1515160320) 41 1 = true := by
  exact window_one row92

set_option maxHeartbeats 6400000 in
def tile_row94 : Tile (screen (nextPrime 19 1 778467753 1515160320) 42 1 = true) := ⟨by decide +kernel⟩
lemma row94 : screen (nextPrime 19 1 778467753 1515160320) 42 1 = true := tile_row94.h

set_option maxHeartbeats 6400000 in
def tile_row95 : Tile (screen (nextPrime 19 0 33474113379 66667054080) 45 218 = true) := ⟨by decide +kernel⟩
lemma row95 : screen (nextPrime 19 0 33474113379 66667054080) 45 218 = true := tile_row95.h

set_option maxHeartbeats 6400000 in
def tile_row96 : Tile (screen (nextPrime 19 0 33474113379 66667054080) 263 86 = true) := ⟨by decide +kernel⟩
lemma row96 : screen (nextPrime 19 0 33474113379 66667054080) 263 86 = true := tile_row96.h

set_option maxHeartbeats 6400000 in
def tile_row97 : Tile (screen (nextPrime 19 0 33474113379 66667054080) 349 366 = true) := ⟨by decide +kernel⟩
lemma row97 : screen (nextPrime 19 0 33474113379 66667054080) 349 366 = true := tile_row97.h

set_option maxHeartbeats 6400000 in
lemma row98 : scan 19 1 45 33474113379 66667054080 = true := by
  exact many_cert (L:=714) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=218) (n:=452) row95 (window_cat (m:=86) (n:=366) row96 row97))

set_option maxHeartbeats 6400000 in
def tile_row99 : Tile (screen (nextPrime 19 0 1439386875297 2868198485760) 45 478 = true) := ⟨by decide +kernel⟩
lemma row99 : screen (nextPrime 19 0 1439386875297 2868198485760) 45 478 = true := tile_row99.h

set_option maxHeartbeats 6400000 in
def tile_row100 : Tile (screen (nextPrime 19 0 1439386875297 2868198485760) 523 294 = true) := ⟨by decide +kernel⟩
lemma row100 : screen (nextPrime 19 0 1439386875297 2868198485760) 523 294 = true := tile_row100.h

set_option maxHeartbeats 6400000 in
lemma row101 : scan 19 1 45 1439386875297 2868198485760 = true := by
  exact many_cert (L:=816) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=478) (n:=294) row99 row100)

set_option maxHeartbeats 6400000 in
def tile_row102 : Tile (scan 19 1 45 61893635637771 123334050048000 = true) := ⟨by decide +kernel⟩
lemma row102 : scan 19 1 45 61893635637771 123334050048000 = true := tile_row102.h

set_option maxHeartbeats 6400000 in
def tile_row103 : Tile (scan 19 1 45 2661426332424153 5303365667224320 = true) := ⟨by decide +kernel⟩
lemma row103 : scan 19 1 45 2661426332424153 5303365667224320 = true := tile_row103.h

set_option maxHeartbeats 6400000 in
lemma row104 : nextPrime 19 1 778467753 1515160320 43 = true := by
  unfold nextPrime
  refine next_exp row98 ?_
  refine next_exp row101 ?_
  refine next_exp row102 ?_
  refine next_exp row103 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row105 : screen (nextPrime 19 1 778467753 1515160320) 43 1 = true := by
  exact window_one row104

set_option maxHeartbeats 6400000 in
def tile_row106 : Tile (screen (nextPrime 19 1 778467753 1515160320) 44 3 = true) := ⟨by decide +kernel⟩
lemma row106 : screen (nextPrime 19 1 778467753 1515160320) 44 3 = true := tile_row106.h

set_option maxHeartbeats 6400000 in
def tile_row107 : Tile (screen (nextPrime 19 0 36587984391 72727695360) 49 132 = true) := ⟨by decide +kernel⟩
lemma row107 : screen (nextPrime 19 0 36587984391 72727695360) 49 132 = true := tile_row107.h

set_option maxHeartbeats 6400000 in
def tile_row108 : Tile (screen (nextPrime 19 0 36587984391 72727695360) 181 156 = true) := ⟨by decide +kernel⟩
lemma row108 : screen (nextPrime 19 0 36587984391 72727695360) 181 156 = true := tile_row108.h

set_option maxHeartbeats 6400000 in
def tile_row109 : Tile (screen (nextPrime 19 0 36587984391 72727695360) 337 153 = true) := ⟨by decide +kernel⟩
lemma row109 : screen (nextPrime 19 0 36587984391 72727695360) 337 153 = true := tile_row109.h

set_option maxHeartbeats 6400000 in
lemma row110 : scan 19 1 49 36587984391 72727695360 = true := by
  exact many_cert (L:=489) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=132) (n:=309) row107 (window_cat (m:=156) (n:=153) row108 row109))

set_option maxHeartbeats 6400000 in
def tile_row111 : Tile (scan 19 1 49 1719635266377 3419716842240 = true) := ⟨by decide +kernel⟩
lemma row111 : scan 19 1 49 1719635266377 3419716842240 = true := tile_row111.h

set_option maxHeartbeats 6400000 in
def tile_row112 : Tile (scan 19 1 49 80822857519719 160728206745600 = true) := ⟨by decide +kernel⟩
lemma row112 : scan 19 1 49 80822857519719 160728206745600 = true := tile_row112.h

set_option maxHeartbeats 6400000 in
def tile_row113 : Tile (scan 19 1 49 3798674303426793 7554227232203520 = true) := ⟨by decide +kernel⟩
lemma row113 : scan 19 1 49 3798674303426793 7554227232203520 = true := tile_row113.h

set_option maxHeartbeats 6400000 in
lemma row114 : nextPrime 19 1 778467753 1515160320 47 = true := by
  unfold nextPrime
  refine next_exp row110 ?_
  refine next_exp row111 ?_
  refine next_exp row112 ?_
  refine next_exp row113 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row115 : screen (nextPrime 19 1 778467753 1515160320) 47 1 = true := by
  exact window_one row114

set_option maxHeartbeats 6400000 in
def tile_row116 : Tile (screen (nextPrime 19 1 778467753 1515160320) 48 5 = true) := ⟨by decide +kernel⟩
lemma row116 : screen (nextPrime 19 1 778467753 1515160320) 48 5 = true := tile_row116.h

set_option maxHeartbeats 6400000 in
def tile_row117 : Tile (screen (nextPrime 19 0 41258790909 81818657280) 55 228 = true) := ⟨by decide +kernel⟩
lemma row117 : screen (nextPrime 19 0 41258790909 81818657280) 55 228 = true := tile_row117.h

set_option maxHeartbeats 6400000 in
def tile_row118 : Tile (screen (nextPrime 19 0 41258790909 81818657280) 283 72 = true) := ⟨by decide +kernel⟩
lemma row118 : screen (nextPrime 19 0 41258790909 81818657280) 283 72 = true := tile_row118.h

set_option maxHeartbeats 6400000 in
lemma row119 : scan 19 1 55 41258790909 81818657280 = true := by
  exact many_cert (L:=354) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=228) (n:=72) row117 row118)

set_option maxHeartbeats 6400000 in
def tile_row120 : Tile (scan 19 1 55 2186715918177 4337903996160 = true) := ⟨by decide +kernel⟩
lemma row120 : scan 19 1 55 2186715918177 4337903996160 = true := tile_row120.h

set_option maxHeartbeats 6400000 in
def tile_row121 : Tile (scan 19 1 55 115895943663381 229910426956800 = true) := ⟨by decide +kernel⟩
lemma row121 : scan 19 1 55 115895943663381 229910426956800 = true := tile_row121.h

set_option maxHeartbeats 6400000 in
lemma row122 : nextPrime 19 1 778467753 1515160320 53 = true := by
  unfold nextPrime
  refine next_exp row119 ?_
  refine next_exp row120 ?_
  refine next_exp row121 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row123 : screen (nextPrime 19 1 778467753 1515160320) 53 1 = true := by
  exact window_one row122

set_option maxHeartbeats 6400000 in
def tile_row124 : Tile (screen (nextPrime 19 1 778467753 1515160320) 54 5 = true) := ⟨by decide +kernel⟩
lemma row124 : screen (nextPrime 19 1 778467753 1515160320) 54 5 = true := tile_row124.h

set_option maxHeartbeats 6400000 in
def tile_row125 : Tile (screen (nextPrime 19 0 45929597427 90909619200) 61 76 = true) := ⟨by decide +kernel⟩
lemma row125 : screen (nextPrime 19 0 45929597427 90909619200) 61 76 = true := tile_row125.h

set_option maxHeartbeats 6400000 in
def tile_row126 : Tile (screen (nextPrime 19 0 45929597427 90909619200) 137 154 = true) := ⟨by decide +kernel⟩
lemma row126 : screen (nextPrime 19 0 45929597427 90909619200) 137 154 = true := tile_row126.h

set_option maxHeartbeats 6400000 in
lemma row127 : scan 19 1 61 45929597427 90909619200 = true := by
  exact many_cert (L:=290) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=76) (n:=154) row125 row126)

set_option maxHeartbeats 6400000 in
def tile_row128 : Tile (scan 19 1 61 2709846248193 5365182693120 = true) := ⟨by decide +kernel⟩
lemma row128 : scan 19 1 61 2709846248193 5365182693120 = true := tile_row128.h

set_option maxHeartbeats 6400000 in
def tile_row129 : Tile (scan 19 1 61 159880928643387 316547294054400 = true) := ⟨by decide +kernel⟩
lemma row129 : scan 19 1 61 159880928643387 316547294054400 = true := tile_row129.h

set_option maxHeartbeats 6400000 in
lemma row130 : nextPrime 19 1 778467753 1515160320 59 = true := by
  unfold nextPrime
  refine next_exp row127 ?_
  refine next_exp row128 ?_
  refine next_exp row129 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row131 : screen (nextPrime 19 1 778467753 1515160320) 59 1 = true := by
  exact window_one row130

set_option maxHeartbeats 6400000 in
def tile_row132 : Tile (screen (nextPrime 19 1 778467753 1515160320) 60 1 = true) := ⟨by decide +kernel⟩
lemma row132 : screen (nextPrime 19 1 778467753 1515160320) 60 1 = true := tile_row132.h

set_option maxHeartbeats 6400000 in
def tile_row133 : Tile (scan 19 1 63 47486532933 93939939840 = true) := ⟨by decide +kernel⟩
lemma row133 : scan 19 1 63 47486532933 93939939840 = true := tile_row133.h

set_option maxHeartbeats 6400000 in
def tile_row134 : Tile (scan 19 1 63 2896678508913 5731851490560 = true) := ⟨by decide +kernel⟩
lemma row134 : scan 19 1 63 2896678508913 5731851490560 = true := tile_row134.h

set_option maxHeartbeats 6400000 in
def tile_row135 : Tile (scan 19 1 63 176697389043693 349644456084480 = true) := ⟨by decide +kernel⟩
lemma row135 : scan 19 1 63 176697389043693 349644456084480 = true := tile_row135.h

set_option maxHeartbeats 6400000 in
lemma row136 : nextPrime 19 1 778467753 1515160320 61 = true := by
  unfold nextPrime
  refine next_exp row133 ?_
  refine next_exp row134 ?_
  refine next_exp row135 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row137 : screen (nextPrime 19 1 778467753 1515160320) 61 1 = true := by
  exact window_one row136

set_option maxHeartbeats 6400000 in
def tile_row138 : Tile (screen (nextPrime 19 1 778467753 1515160320) 62 5 = true) := ⟨by decide +kernel⟩
lemma row138 : screen (nextPrime 19 1 778467753 1515160320) 62 5 = true := tile_row138.h

set_option maxHeartbeats 6400000 in
def tile_row139 : Tile (scan 19 1 69 52157339451 103030901760 = true) := ⟨by decide +kernel⟩
lemma row139 : scan 19 1 69 52157339451 103030901760 = true := tile_row139.h

set_option maxHeartbeats 6400000 in
def tile_row140 : Tile (scan 19 1 69 3494541743217 6904585578240 = true) := ⟨by decide +kernel⟩
lemma row140 : scan 19 1 69 3494541743217 6904585578240 = true := tile_row140.h

set_option maxHeartbeats 6400000 in
def tile_row141 : Tile (scan 19 1 69 234134296795539 462608748902400 = true) := ⟨by decide +kernel⟩
lemma row141 : scan 19 1 69 234134296795539 462608748902400 = true := tile_row141.h

set_option maxHeartbeats 6400000 in
lemma row142 : nextPrime 19 1 778467753 1515160320 67 = true := by
  unfold nextPrime
  refine next_exp row139 ?_
  refine next_exp row140 ?_
  refine next_exp row141 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row143 : screen (nextPrime 19 1 778467753 1515160320) 67 1 = true := by
  exact window_one row142

set_option maxHeartbeats 6400000 in
def tile_row144 : Tile (screen (nextPrime 19 1 778467753 1515160320) 68 5 = true) := ⟨by decide +kernel⟩
lemma row144 : screen (nextPrime 19 1 778467753 1515160320) 68 5 = true := tile_row144.h

set_option maxHeartbeats 6400000 in
def tile_row145 : Tile (screen (nextPrime 19 1 778467753 1515160320) 73 6 = true) := ⟨by decide +kernel⟩
lemma row145 : screen (nextPrime 19 1 778467753 1515160320) 73 6 = true := tile_row145.h

set_option maxHeartbeats 6400000 in
def tile_row146 : Tile (screen (nextPrime 19 1 778467753 1515160320) 79 10 = true) := ⟨by decide +kernel⟩
lemma row146 : screen (nextPrime 19 1 778467753 1515160320) 79 10 = true := tile_row146.h

set_option maxHeartbeats 6400000 in
def tile_row147 : Tile (screen (nextPrime 19 1 778467753 1515160320) 89 61 = true) := ⟨by decide +kernel⟩
lemma row147 : screen (nextPrime 19 1 778467753 1515160320) 89 61 = true := tile_row147.h

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 39 2 [] 778467753 1515160320 = true := by
  rw [slots]
  exact many_cert (L:=149) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=20) (n:=91) (window_cat (m:=5) (n:=15) (window_cat (m:=3) (n:=2) (window_cat (m:=2) (n:=1) row81 row93) (window_cat (m:=1) (n:=1) row94 row105)) (window_cat (m:=4) (n:=11) (window_cat (m:=3) (n:=1) row106 row115) (window_cat (m:=5) (n:=6) row116 (window_cat (m:=1) (n:=5) row123 row124)))) (window_cat (m:=8) (n:=83) (window_cat (m:=2) (n:=6) (window_cat (m:=1) (n:=1) row131 row132) (window_cat (m:=1) (n:=5) row137 row138)) (window_cat (m:=6) (n:=77) (window_cat (m:=1) (n:=5) row143 row144) (window_cat (m:=6) (n:=71) row145 (window_cat (m:=10) (n:=61) row146 row147)))))

set_option maxHeartbeats 6400000 in
def tile_row149 : Tile (screen (nextPrime 19 1 28803306861 56100804480) 39 2 = true) := ⟨by decide +kernel⟩
lemma row149 : screen (nextPrime 19 1 28803306861 56100804480) 39 2 = true := tile_row149.h

set_option maxHeartbeats 6400000 in
def tile_row150 : Tile (screen (nextPrime 19 0 1180935581301 2356233788160) 43 744 = true) := ⟨by decide +kernel⟩
lemma row150 : screen (nextPrime 19 0 1180935581301 2356233788160) 43 744 = true := tile_row150.h

set_option maxHeartbeats 6400000 in
def tile_row151 : Tile (screen (nextPrime 19 0 1180935581301 2356233788160) 787 238 = true) := ⟨by decide +kernel⟩
lemma row151 : screen (nextPrime 19 0 1180935581301 2356233788160) 787 238 = true := tile_row151.h

set_option maxHeartbeats 6400000 in
lemma row152 : scan 19 1 43 1180935581301 2356233788160 = true := by
  exact many_cert (L:=1024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=744) (n:=238) row150 row151)

set_option maxHeartbeats 6400000 in
def tile_row153 : Tile (scan 19 1 43 48418358833341 96661686119040 = true) := ⟨by decide +kernel⟩
lemma row153 : scan 19 1 43 48418358833341 96661686119040 = true := tile_row153.h

set_option maxHeartbeats 6400000 in
def tile_row154 : Tile (scan 19 1 43 1985152712166981 3963185231685120 = true) := ⟨by decide +kernel⟩
lemma row154 : scan 19 1 43 1985152712166981 3963185231685120 = true := tile_row154.h

set_option maxHeartbeats 6400000 in
lemma row155 : nextPrime 19 1 28803306861 56100804480 41 = true := by
  unfold nextPrime
  refine next_exp row152 ?_
  refine next_exp row153 ?_
  refine next_exp row154 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row156 : screen (nextPrime 19 1 28803306861 56100804480) 41 1 = true := by
  exact window_one row155

set_option maxHeartbeats 6400000 in
def tile_row157 : Tile (screen (nextPrime 19 1 28803306861 56100804480) 42 1 = true) := ⟨by decide +kernel⟩
lemma row157 : screen (nextPrime 19 1 28803306861 56100804480) 42 1 = true := tile_row157.h

set_option maxHeartbeats 6400000 in
def tile_row158 : Tile (screen (nextPrime 19 0 1238542195023 2468435397120) 45 478 = true) := ⟨by decide +kernel⟩
lemma row158 : screen (nextPrime 19 0 1238542195023 2468435397120) 45 478 = true := tile_row158.h

set_option maxHeartbeats 6400000 in
def tile_row159 : Tile (screen (nextPrime 19 0 1238542195023 2468435397120) 523 337 = true) := ⟨by decide +kernel⟩
lemma row159 : screen (nextPrime 19 0 1238542195023 2468435397120) 523 337 = true := tile_row159.h

set_option maxHeartbeats 6400000 in
lemma row160 : scan 19 1 45 1238542195023 2468435397120 = true := by
  exact many_cert (L:=859) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=478) (n:=337) row158 row159)

set_option maxHeartbeats 6400000 in
def tile_row161 : Tile (scan 19 1 45 53257314385989 106198822880640 = true) := ⟨by decide +kernel⟩
lemma row161 : scan 19 1 45 53257314385989 106198822880640 = true := tile_row161.h

set_option maxHeartbeats 6400000 in
def tile_row162 : Tile (scan 19 1 45 2290064518597527 4566605484672000 = true) := ⟨by decide +kernel⟩
lemma row162 : scan 19 1 45 2290064518597527 4566605484672000 = true := tile_row162.h

set_option maxHeartbeats 6400000 in
lemma row163 : nextPrime 19 1 28803306861 56100804480 43 = true := by
  unfold nextPrime
  refine next_exp row160 ?_
  refine next_exp row161 ?_
  refine next_exp row162 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row164 : screen (nextPrime 19 1 28803306861 56100804480) 43 1 = true := by
  exact window_one row163

set_option maxHeartbeats 6400000 in
def tile_row165 : Tile (screen (nextPrime 19 1 28803306861 56100804480) 44 9 = true) := ⟨by decide +kernel⟩
lemma row165 : screen (nextPrime 19 1 28803306861 56100804480) 44 9 = true := tile_row165.h

set_option maxHeartbeats 6400000 in
def tile_row166 : Tile (screen (nextPrime 19 1 28803306861 56100804480) 53 6 = true) := ⟨by decide +kernel⟩
lemma row166 : screen (nextPrime 19 1 28803306861 56100804480) 53 6 = true := tile_row166.h

set_option maxHeartbeats 6400000 in
def tile_row167 : Tile (screen (nextPrime 19 1 28803306861 56100804480) 59 2 = true) := ⟨by decide +kernel⟩
lemma row167 : screen (nextPrime 19 1 28803306861 56100804480) 59 2 = true := tile_row167.h

set_option maxHeartbeats 6400000 in
def tile_row168 : Tile (screen (nextPrime 19 1 28803306861 56100804480) 61 10 = true) := ⟨by decide +kernel⟩
lemma row168 : screen (nextPrime 19 1 28803306861 56100804480) 61 10 = true := tile_row168.h

set_option maxHeartbeats 6400000 in
def tile_row169 : Tile (screen (nextPrime 19 1 28803306861 56100804480) 71 8 = true) := ⟨by decide +kernel⟩
lemma row169 : screen (nextPrime 19 1 28803306861 56100804480) 71 8 = true := tile_row169.h

set_option maxHeartbeats 6400000 in
def tile_row170 : Tile (screen (nextPrime 19 1 28803306861 56100804480) 79 75 = true) := ⟨by decide +kernel⟩
lemma row170 : screen (nextPrime 19 1 28803306861 56100804480) 79 75 = true := tile_row170.h

set_option maxHeartbeats 6400000 in
lemma block148 : slots 19 39 2 [] 28803306861 56100804480 = true := by
  rw [slots]
  exact many_cert (L:=153) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=14) (n:=101) (window_cat (m:=3) (n:=11) (window_cat (m:=2) (n:=1) row149 row156) (window_cat (m:=1) (n:=10) row157 (window_cat (m:=1) (n:=9) row164 row165))) (window_cat (m:=8) (n:=93) (window_cat (m:=6) (n:=2) row166 row167) (window_cat (m:=10) (n:=83) row168 (window_cat (m:=8) (n:=75) row169 row170))))

set_option maxHeartbeats 6400000 in
def tile_row172 : Tile (screen (nextPrime 19 1 1065722353857 2075769638400) 39 50 = true) := ⟨by decide +kernel⟩
lemma row172 : screen (nextPrime 19 1 1065722353857 2075769638400) 39 50 = true := tile_row172.h

set_option maxHeartbeats 6400000 in
def tile_row173 : Tile (screen (nextPrime 19 1 1065722353857 2075769638400) 89 65 = true) := ⟨by decide +kernel⟩
lemma row173 : screen (nextPrime 19 1 1065722353857 2075769638400) 89 65 = true := tile_row173.h

set_option maxHeartbeats 6400000 in
lemma block171 : slots 19 39 2 [] 1065722353857 2075769638400 = true := by
  rw [slots]
  exact many_cert (L:=153) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=50) (n:=65) row172 row173)

set_option maxHeartbeats 6400000 in
lemma block174 : slots 19 39 2 [] 39431727092709 76803516493440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 39 2 [(37,1,false)] 21039669 39872640 = true := by
  rw [slots]
  refine next_exp block80 ?_
  refine next_exp block148 ?_
  refine next_exp block171 ?_
  refine next_exp block174 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row177 : Tile (screen (nextPrime 19 1 24132500343 47017318680) 39 2 = true) := ⟨by decide +kernel⟩
lemma row177 : screen (nextPrime 19 1 24132500343 47017318680) 39 2 = true := tile_row177.h

set_option maxHeartbeats 6400000 in
def tile_row178 : Tile (screen (nextPrime 19 0 989432514063 1974727384560) 43 844 = true) := ⟨by decide +kernel⟩
lemma row178 : screen (nextPrime 19 0 989432514063 1974727384560) 43 844 = true := tile_row178.h

set_option maxHeartbeats 6400000 in
def tile_row179 : Tile (screen (nextPrime 19 0 989432514063 1974727384560) 887 138 = true) := ⟨by decide +kernel⟩
lemma row179 : screen (nextPrime 19 0 989432514063 1974727384560) 887 138 = true := tile_row179.h

set_option maxHeartbeats 6400000 in
lemma row180 : scan 19 1 43 989432514063 1974727384560 = true := by
  exact many_cert (L:=1024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=844) (n:=138) row178 row179)

set_option maxHeartbeats 6400000 in
def tile_row181 : Tile (scan 19 1 43 40566733076583 81010840085640 = true) := ⟨by decide +kernel⟩
lemma row181 : scan 19 1 43 40566733076583 81010840085640 = true := tile_row181.h

set_option maxHeartbeats 6400000 in
def tile_row182 : Tile (scan 19 1 43 1663236056139903 3321491460829920 = true) := ⟨by decide +kernel⟩
lemma row182 : scan 19 1 43 1663236056139903 3321491460829920 = true := tile_row182.h

set_option maxHeartbeats 6400000 in
lemma row183 : nextPrime 19 1 24132500343 47017318680 41 = true := by
  unfold nextPrime
  refine next_exp row180 ?_
  refine next_exp row181 ?_
  refine next_exp row182 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row184 : screen (nextPrime 19 1 24132500343 47017318680) 41 1 = true := by
  exact window_one row183

set_option maxHeartbeats 6400000 in
def tile_row185 : Tile (screen (nextPrime 19 1 24132500343 47017318680) 42 1 = true) := ⟨by decide +kernel⟩
lemma row185 : screen (nextPrime 19 1 24132500343 47017318680) 42 1 = true := tile_row185.h

set_option maxHeartbeats 6400000 in
def tile_row186 : Tile (screen (nextPrime 19 0 1037697514749 2068762021920) 45 476 = true) := ⟨by decide +kernel⟩
lemma row186 : screen (nextPrime 19 0 1037697514749 2068762021920) 45 476 = true := tile_row186.h

set_option maxHeartbeats 6400000 in
def tile_row187 : Tile (screen (nextPrime 19 0 1037697514749 2068762021920) 521 418 = true) := ⟨by decide +kernel⟩
lemma row187 : screen (nextPrime 19 0 1037697514749 2068762021920) 521 418 = true := tile_row187.h

set_option maxHeartbeats 6400000 in
lemma row188 : scan 19 1 45 1037697514749 2068762021920 = true := by
  exact many_cert (L:=938) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=476) (n:=418) row186 row187)

set_option maxHeartbeats 6400000 in
def tile_row189 : Tile (scan 19 1 45 44620993134207 89003784261240 = true) := ⟨by decide +kernel⟩
lemma row189 : scan 19 1 45 44620993134207 89003784261240 = true := tile_row189.h

set_option maxHeartbeats 6400000 in
def tile_row190 : Tile (scan 19 1 45 1918702704770901 3827209740552000 = true) := ⟨by decide +kernel⟩
lemma row190 : scan 19 1 45 1918702704770901 3827209740552000 = true := tile_row190.h

set_option maxHeartbeats 6400000 in
lemma row191 : nextPrime 19 1 24132500343 47017318680 43 = true := by
  unfold nextPrime
  refine next_exp row188 ?_
  refine next_exp row189 ?_
  refine next_exp row190 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row192 : screen (nextPrime 19 1 24132500343 47017318680) 43 1 = true := by
  exact window_one row191

set_option maxHeartbeats 6400000 in
def tile_row193 : Tile (screen (nextPrime 19 1 24132500343 47017318680) 44 3 = true) := ⟨by decide +kernel⟩
lemma row193 : screen (nextPrime 19 1 24132500343 47017318680) 44 3 = true := tile_row193.h

set_option maxHeartbeats 6400000 in
def tile_row194 : Tile (screen (nextPrime 19 0 1134227516121 2256831296640) 49 412 = true) := ⟨by decide +kernel⟩
lemma row194 : screen (nextPrime 19 0 1134227516121 2256831296640) 49 412 = true := tile_row194.h

set_option maxHeartbeats 6400000 in
def tile_row195 : Tile (screen (nextPrime 19 0 1134227516121 2256831296640) 461 125 = true) := ⟨by decide +kernel⟩
lemma row195 : screen (nextPrime 19 0 1134227516121 2256831296640) 461 125 = true := tile_row195.h

set_option maxHeartbeats 6400000 in
lemma row196 : scan 19 1 49 1134227516121 2256831296640 = true := by
  exact many_cert (L:=585) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=412) (n:=125) row194 row195)

set_option maxHeartbeats 6400000 in
def tile_row197 : Tile (scan 19 1 49 53308693257687 106118088260760 = true) := ⟨by decide +kernel⟩
lemma row197 : scan 19 1 49 53308693257687 106118088260760 = true := tile_row197.h

set_option maxHeartbeats 6400000 in
def tile_row198 : Tile (scan 19 1 49 2505508583111289 4987597165574400 = true) := ⟨by decide +kernel⟩
lemma row198 : scan 19 1 49 2505508583111289 4987597165574400 = true := tile_row198.h

set_option maxHeartbeats 6400000 in
lemma row199 : nextPrime 19 1 24132500343 47017318680 47 = true := by
  unfold nextPrime
  refine next_exp row196 ?_
  refine next_exp row197 ?_
  refine next_exp row198 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row200 : screen (nextPrime 19 1 24132500343 47017318680) 47 1 = true := by
  exact window_one row199

set_option maxHeartbeats 6400000 in
def tile_row201 : Tile (screen (nextPrime 19 1 24132500343 47017318680) 48 11 = true) := ⟨by decide +kernel⟩
lemma row201 : screen (nextPrime 19 1 24132500343 47017318680) 48 11 = true := tile_row201.h

set_option maxHeartbeats 6400000 in
def tile_row202 : Tile (screen (nextPrime 19 1 24132500343 47017318680) 59 2 = true) := ⟨by decide +kernel⟩
lemma row202 : screen (nextPrime 19 1 24132500343 47017318680) 59 2 = true := tile_row202.h

set_option maxHeartbeats 6400000 in
def tile_row203 : Tile (screen (nextPrime 19 1 24132500343 47017318680) 61 6 = true) := ⟨by decide +kernel⟩
lemma row203 : screen (nextPrime 19 1 24132500343 47017318680) 61 6 = true := tile_row203.h

set_option maxHeartbeats 6400000 in
def tile_row204 : Tile (screen (nextPrime 19 1 24132500343 47017318680) 67 6 = true) := ⟨by decide +kernel⟩
lemma row204 : screen (nextPrime 19 1 24132500343 47017318680) 67 6 = true := tile_row204.h

set_option maxHeartbeats 6400000 in
def tile_row205 : Tile (screen (nextPrime 19 1 24132500343 47017318680) 73 16 = true) := ⟨by decide +kernel⟩
lemma row205 : screen (nextPrime 19 1 24132500343 47017318680) 73 16 = true := tile_row205.h

set_option maxHeartbeats 6400000 in
def tile_row206 : Tile (screen (nextPrime 19 1 24132500343 47017318680) 89 66 = true) := ⟨by decide +kernel⟩
lemma row206 : screen (nextPrime 19 1 24132500343 47017318680) 89 66 = true := tile_row206.h

set_option maxHeartbeats 6400000 in
lemma block176 : slots 19 39 2 [] 24132500343 47017318680 = true := by
  rw [slots]
  exact many_cert (L:=154) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=9) (n:=107) (window_cat (m:=4) (n:=5) (window_cat (m:=2) (n:=2) row177 (window_cat (m:=1) (n:=1) row184 row185)) (window_cat (m:=1) (n:=4) row192 (window_cat (m:=3) (n:=1) row193 row200))) (window_cat (m:=19) (n:=88) (window_cat (m:=11) (n:=8) row201 (window_cat (m:=2) (n:=6) row202 row203)) (window_cat (m:=6) (n:=82) row204 (window_cat (m:=16) (n:=66) row205 row206))))

set_option maxHeartbeats 6400000 in
def tile_row208 : Tile (screen (nextPrime 19 1 892902512691 1740878089020) 39 44 = true) := ⟨by decide +kernel⟩
lemma row208 : screen (nextPrime 19 1 892902512691 1740878089020) 39 44 = true := tile_row208.h

set_option maxHeartbeats 6400000 in
def tile_row209 : Tile (screen (nextPrime 19 1 892902512691 1740878089020) 83 76 = true) := ⟨by decide +kernel⟩
lemma row209 : screen (nextPrime 19 1 892902512691 1740878089020) 83 76 = true := tile_row209.h

set_option maxHeartbeats 6400000 in
lemma block207 : slots 19 39 2 [] 892902512691 1740878089020 = true := by
  rw [slots]
  exact many_cert (L:=158) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=44) (n:=76) row208 row209)

set_option maxHeartbeats 6400000 in
lemma block210 : slots 19 39 2 [] 33037392969567 64413726591600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block175 : slots 19 39 2 [(37,1,false)] 652229739 1237297860 = true := by
  rw [slots]
  refine next_exp block176 ?_
  refine next_exp block207 ?_
  refine next_exp block210 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row213 : Tile (screen (nextPrime 19 1 748107510633 1457584227840) 39 34 = true) := ⟨by decide +kernel⟩
lemma row213 : screen (nextPrime 19 1 748107510633 1457584227840) 39 34 = true := tile_row213.h

set_option maxHeartbeats 6400000 in
def tile_row214 : Tile (screen (nextPrime 19 1 748107510633 1457584227840) 73 82 = true) := ⟨by decide +kernel⟩
lemma row214 : screen (nextPrime 19 1 748107510633 1457584227840) 73 82 = true := tile_row214.h

set_option maxHeartbeats 6400000 in
lemma block212 : slots 19 39 2 [] 748107510633 1457584227840 = true := by
  rw [slots]
  exact many_cert (L:=154) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=34) (n:=82) row213 row214)

set_option maxHeartbeats 6400000 in
lemma block215 : slots 19 39 2 [] 27679977893421 53968973909760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block211 : slots 19 39 2 [(37,1,false)] 20219121909 38357479680 = true := by
  rw [slots]
  refine next_exp block212 ?_
  refine next_exp block215 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block216 : slots 19 39 2 [(37,1,false)] 626792779179 1189083116100 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block217 : slots 19 39 2 [(37,1,false)] 19430576154549 36861577845120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 39 2 [(31,1,false),(37,1,false)] 678699 1246020 = true := by
  rw [slots]
  refine next_exp block79 ?_
  refine next_exp block175 ?_
  refine next_exp block211 ?_
  refine next_exp block216 ?_
  refine next_exp block217 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row221 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 39 4 = true) := ⟨by decide +kernel⟩
lemma row221 : screen (nextPrime 19 1 14790887307 28863804096) 39 4 = true := tile_row221.h

set_option maxHeartbeats 6400000 in
def tile_row222 : Tile (screen (nextPrime 19 0 636008154201 1270007380224) 45 994 = true) := ⟨by decide +kernel⟩
lemma row222 : screen (nextPrime 19 0 636008154201 1270007380224) 45 994 = true := tile_row222.h

set_option maxHeartbeats 6400000 in
def tile_row223 : Tile (screen (nextPrime 19 0 636008154201 1270007380224) 1039 861 = true) := ⟨by decide +kernel⟩
lemma row223 : screen (nextPrime 19 0 636008154201 1270007380224) 1039 861 = true := tile_row223.h

set_option maxHeartbeats 6400000 in
lemma row224 : scan 19 1 45 636008154201 1270007380224 = true := by
  exact many_cert (L:=1899) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=994) (n:=861) row222 row223)

set_option maxHeartbeats 6400000 in
def tile_row225 : Tile (scan 19 1 45 27348350630643 54639181153728 = true) := ⟨by decide +kernel⟩
lemma row225 : scan 19 1 45 27348350630643 54639181153728 = true := tile_row225.h

set_option maxHeartbeats 6400000 in
def tile_row226 : Tile (scan 19 1 45 1175979077117649 2349513653414400 = true) := ⟨by decide +kernel⟩
lemma row226 : scan 19 1 45 1175979077117649 2349513653414400 = true := tile_row226.h

set_option maxHeartbeats 6400000 in
lemma row227 : nextPrime 19 1 14790887307 28863804096 43 = true := by
  unfold nextPrime
  refine next_exp row224 ?_
  refine next_exp row225 ?_
  refine next_exp row226 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row228 : screen (nextPrime 19 1 14790887307 28863804096) 43 1 = true := by
  exact window_one row227

set_option maxHeartbeats 6400000 in
def tile_row229 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 44 3 = true) := ⟨by decide +kernel⟩
lemma row229 : screen (nextPrime 19 1 14790887307 28863804096) 44 3 = true := tile_row229.h

set_option maxHeartbeats 6400000 in
def tile_row230 : Tile (screen (nextPrime 19 0 695171703429 1385462596608) 49 394 = true) := ⟨by decide +kernel⟩
lemma row230 : screen (nextPrime 19 0 695171703429 1385462596608) 49 394 = true := tile_row230.h

set_option maxHeartbeats 6400000 in
def tile_row231 : Tile (screen (nextPrime 19 0 695171703429 1385462596608) 443 412 = true) := ⟨by decide +kernel⟩
lemma row231 : screen (nextPrime 19 0 695171703429 1385462596608) 443 412 = true := tile_row231.h

set_option maxHeartbeats 6400000 in
lemma row232 : scan 19 1 49 695171703429 1385462596608 = true := by
  exact many_cert (L:=854) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=394) (n:=412) row230 row231)

set_option maxHeartbeats 6400000 in
def tile_row233 : Tile (scan 19 1 49 32673070061163 65145605844672 = true) := ⟨by decide +kernel⟩
lemma row233 : scan 19 1 49 32673070061163 65145605844672 = true := tile_row233.h

set_option maxHeartbeats 6400000 in
def tile_row234 : Tile (scan 19 1 49 1535634292874661 3061872338503680 = true) := ⟨by decide +kernel⟩
lemma row234 : scan 19 1 49 1535634292874661 3061872338503680 = true := tile_row234.h

set_option maxHeartbeats 6400000 in
lemma row235 : nextPrime 19 1 14790887307 28863804096 47 = true := by
  unfold nextPrime
  refine next_exp row232 ?_
  refine next_exp row233 ?_
  refine next_exp row234 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row236 : screen (nextPrime 19 1 14790887307 28863804096) 47 1 = true := by
  exact window_one row235

set_option maxHeartbeats 6400000 in
def tile_row237 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 48 5 = true) := ⟨by decide +kernel⟩
lemma row237 : screen (nextPrime 19 1 14790887307 28863804096) 48 5 = true := tile_row237.h

set_option maxHeartbeats 6400000 in
def tile_row238 : Tile (screen (nextPrime 19 0 783917027271 1558645421184) 55 444 = true) := ⟨by decide +kernel⟩
lemma row238 : screen (nextPrime 19 0 783917027271 1558645421184) 55 444 = true := tile_row238.h

set_option maxHeartbeats 6400000 in
def tile_row239 : Tile (screen (nextPrime 19 0 783917027271 1558645421184) 499 13 = true) := ⟨by decide +kernel⟩
lemma row239 : screen (nextPrime 19 0 783917027271 1558645421184) 499 13 = true := tile_row239.h

set_option maxHeartbeats 6400000 in
lemma row240 : scan 19 1 55 783917027271 1558645421184 = true := by
  exact many_cert (L:=511) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=444) (n:=13) row238 row239)

set_option maxHeartbeats 6400000 in
def tile_row241 : Tile (scan 19 1 55 41547602445363 82637071126848 = true) := ⟨by decide +kernel⟩
lemma row241 : scan 19 1 55 41547602445363 82637071126848 = true := tile_row241.h

set_option maxHeartbeats 6400000 in
def tile_row242 : Tile (scan 19 1 55 2202022929604239 4379793633527040 = true) := ⟨by decide +kernel⟩
lemma row242 : scan 19 1 55 2202022929604239 4379793633527040 = true := tile_row242.h

set_option maxHeartbeats 6400000 in
lemma row243 : nextPrime 19 1 14790887307 28863804096 53 = true := by
  unfold nextPrime
  refine next_exp row240 ?_
  refine next_exp row241 ?_
  refine next_exp row242 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row244 : screen (nextPrime 19 1 14790887307 28863804096) 53 1 = true := by
  exact window_one row243

set_option maxHeartbeats 6400000 in
def tile_row245 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 54 7 = true) := ⟨by decide +kernel⟩
lemma row245 : screen (nextPrime 19 1 14790887307 28863804096) 54 7 = true := tile_row245.h

set_option maxHeartbeats 6400000 in
def tile_row246 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 61 6 = true) := ⟨by decide +kernel⟩
lemma row246 : screen (nextPrime 19 1 14790887307 28863804096) 61 6 = true := tile_row246.h

set_option maxHeartbeats 6400000 in
def tile_row247 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 67 4 = true) := ⟨by decide +kernel⟩
lemma row247 : screen (nextPrime 19 1 14790887307 28863804096) 67 4 = true := tile_row247.h

set_option maxHeartbeats 6400000 in
def tile_row248 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 71 2 = true) := ⟨by decide +kernel⟩
lemma row248 : screen (nextPrime 19 1 14790887307 28863804096) 71 2 = true := tile_row248.h

set_option maxHeartbeats 6400000 in
def tile_row249 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 73 6 = true) := ⟨by decide +kernel⟩
lemma row249 : screen (nextPrime 19 1 14790887307 28863804096) 73 6 = true := tile_row249.h

set_option maxHeartbeats 6400000 in
def tile_row250 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 79 10 = true) := ⟨by decide +kernel⟩
lemma row250 : screen (nextPrime 19 1 14790887307 28863804096) 79 10 = true := tile_row250.h

set_option maxHeartbeats 6400000 in
def tile_row251 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 89 38 = true) := ⟨by decide +kernel⟩
lemma row251 : screen (nextPrime 19 1 14790887307 28863804096) 89 38 = true := tile_row251.h

set_option maxHeartbeats 6400000 in
def tile_row252 : Tile (screen (nextPrime 19 1 14790887307 28863804096) 127 38 = true) := ⟨by decide +kernel⟩
lemma row252 : screen (nextPrime 19 1 14790887307 28863804096) 127 38 = true := tile_row252.h

set_option maxHeartbeats 6400000 in
lemma block220 : slots 19 39 2 [] 14790887307 28863804096 = true := by
  rw [slots]
  exact many_cert (L:=164) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=22) (n:=104) (window_cat (m:=8) (n:=14) (window_cat (m:=4) (n:=4) row221 (window_cat (m:=1) (n:=3) row228 row229)) (window_cat (m:=6) (n:=8) (window_cat (m:=1) (n:=5) row236 row237) (window_cat (m:=1) (n:=7) row244 row245))) (window_cat (m:=12) (n:=92) (window_cat (m:=6) (n:=6) row246 (window_cat (m:=4) (n:=2) row247 row248)) (window_cat (m:=16) (n:=76) (window_cat (m:=6) (n:=10) row249 row250) (window_cat (m:=38) (n:=38) row251 row252))))

set_option maxHeartbeats 6400000 in
def tile_row254 : Tile (screen (nextPrime 19 1 547262830359 1068720325344) 39 40 = true) := ⟨by decide +kernel⟩
lemma row254 : screen (nextPrime 19 1 547262830359 1068720325344) 39 40 = true := tile_row254.h

set_option maxHeartbeats 6400000 in
def tile_row255 : Tile (screen (nextPrime 19 1 547262830359 1068720325344) 79 72 = true) := ⟨by decide +kernel⟩
lemma row255 : screen (nextPrime 19 1 547262830359 1068720325344) 79 72 = true := tile_row255.h

set_option maxHeartbeats 6400000 in
def tile_row256 : Tile (screen (nextPrime 19 1 547262830359 1068720325344) 151 19 = true) := ⟨by decide +kernel⟩
lemma row256 : screen (nextPrime 19 1 547262830359 1068720325344) 151 19 = true := tile_row256.h

set_option maxHeartbeats 6400000 in
lemma block253 : slots 19 39 2 [] 547262830359 1068720325344 = true := by
  rw [slots]
  exact many_cert (L:=169) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=40) (n:=91) row254 (window_cat (m:=72) (n:=19) row255 row256))

set_option maxHeartbeats 6400000 in
lemma block257 : slots 19 39 2 [] 20248724723283 39543411611520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block219 : slots 19 39 2 [(37,1,false)] 399753711 759573792 = true := by
  rw [slots]
  refine next_exp block220 ?_
  refine next_exp block253 ?_
  refine next_exp block257 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row260 : Tile (screen (nextPrime 19 1 458517506517 895679920854) 39 34 = true) := ⟨by decide +kernel⟩
lemma row260 : screen (nextPrime 19 1 458517506517 895679920854) 39 34 = true := tile_row260.h

set_option maxHeartbeats 6400000 in
def tile_row261 : Tile (screen (nextPrime 19 1 458517506517 895679920854) 73 30 = true) := ⟨by decide +kernel⟩
lemma row261 : screen (nextPrime 19 1 458517506517 895679920854) 73 30 = true := tile_row261.h

set_option maxHeartbeats 6400000 in
def tile_row262 : Tile (screen (nextPrime 19 1 458517506517 895679920854) 103 69 = true) := ⟨by decide +kernel⟩
lemma row262 : screen (nextPrime 19 1 458517506517 895679920854) 103 69 = true := tile_row262.h

set_option maxHeartbeats 6400000 in
lemma block259 : slots 19 39 2 [] 458517506517 895679920854 = true := by
  rw [slots]
  exact many_cert (L:=171) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=34) (n:=99) row260 (window_cat (m:=30) (n:=69) row261 row262))

set_option maxHeartbeats 6400000 in
lemma block263 : slots 19 39 2 [] 16965147741129 33163727595831 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block258 : slots 19 39 2 [(37,1,false)] 12392365041 23570524233 = true := by
  rw [slots]
  refine next_exp block259 ?_
  refine next_exp block263 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block264 : slots 19 39 2 [(37,1,false)] 384163316271 730709987904 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block265 : slots 19 39 2 [(37,1,false)] 11909062804401 22652033361705 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block266 : slots 19 39 2 [(37,1,false)] 369180946936431 702213057949536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block218 : slots 19 39 2 [(31,1,false),(37,1,false)] 12895281 23736681 = true := by
  rw [slots]
  refine next_exp block219 ?_
  refine next_exp block258 ?_
  refine next_exp block264 ?_
  refine next_exp block265 ?_
  refine next_exp block266 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row270 : Tile (screen (nextPrime 19 1 281026858833 548488035840) 39 28 = true) := ⟨by decide +kernel⟩
lemma row270 : screen (nextPrime 19 1 281026858833 548488035840) 39 28 = true := tile_row270.h

set_option maxHeartbeats 6400000 in
def tile_row271 : Tile (screen (nextPrime 19 1 281026858833 548488035840) 67 12 = true) := ⟨by decide +kernel⟩
lemma row271 : screen (nextPrime 19 1 281026858833 548488035840) 67 12 = true := tile_row271.h

set_option maxHeartbeats 6400000 in
def tile_row272 : Tile (screen (nextPrime 19 1 281026858833 548488035840) 79 87 = true) := ⟨by decide +kernel⟩
lemma row272 : screen (nextPrime 19 1 281026858833 548488035840) 79 87 = true := tile_row272.h

set_option maxHeartbeats 6400000 in
lemma block269 : slots 19 39 2 [] 281026858833 548488035840 = true := by
  rw [slots]
  exact many_cert (L:=165) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=99) row270 (window_cat (m:=12) (n:=87) row271 row272))

set_option maxHeartbeats 6400000 in
lemma block273 : slots 19 39 2 [] 10397993776821 20308491221760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block274 : slots 19 39 2 [] 384725769742377 751428609100800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block268 : slots 19 39 2 [(37,1,false)] 7595320509 14433895680 = true := by
  rw [slots]
  refine next_exp block269 ?_
  refine next_exp block273 ?_
  refine next_exp block274 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block275 : slots 19 39 2 [(37,1,false)] 235454935779 447901825320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block276 : slots 19 39 2 [(37,1,false)] 7299103009149 13885407644160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block277 : slots 19 39 2 [(37,1,false)] 226272193283619 430448088028200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block267 : slots 19 39 2 [(31,1,false),(37,1,false)] 245010339 451059240 = true := by
  rw [slots]
  refine next_exp block268 ?_
  refine next_exp block275 ?_
  refine next_exp block276 ?_
  refine next_exp block277 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block278 : slots 19 39 2 [(31,1,false),(37,1,false)] 4655196441 8570187861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block279 : slots 19 39 2 [(31,1,false),(37,1,false)] 88448732379 162833631660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block280 : slots 19 39 2 [(31,1,false),(37,1,false)] 1680525915201 3093839063841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block281 : slots 19 39 2 [(31,1,false),(37,1,false)] 31929992388819 58782942275280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 35721 62301 = true := by
  rw [slots]
  refine next_exp block78 ?_
  refine next_exp block218 ?_
  refine next_exp block267 ?_
  refine next_exp block278 ?_
  refine next_exp block279 ?_
  refine next_exp block280 ?_
  refine next_exp block281 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row286 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 39 4 = true) := ⟨by decide +kernel⟩
lemma row286 : screen (nextPrime 19 1 5449274271 10632704000) 39 4 = true := tile_row286.h

set_option maxHeartbeats 6400000 in
def tile_row287 : Tile (screen (nextPrime 19 0 234318793653 467838976000) 45 646 = true) := ⟨by decide +kernel⟩
lemma row287 : screen (nextPrime 19 0 234318793653 467838976000) 45 646 = true := tile_row287.h

set_option maxHeartbeats 6400000 in
def tile_row288 : Tile (screen (nextPrime 19 0 234318793653 467838976000) 691 160 = true) := ⟨by decide +kernel⟩
lemma row288 : screen (nextPrime 19 0 234318793653 467838976000) 691 160 = true := tile_row288.h

set_option maxHeartbeats 6400000 in
def tile_row289 : Tile (screen (nextPrime 19 0 234318793653 467838976000) 851 180 = true) := ⟨by decide +kernel⟩
lemma row289 : screen (nextPrime 19 0 234318793653 467838976000) 851 180 = true := tile_row289.h

set_option maxHeartbeats 6400000 in
def tile_row290 : Tile (screen (nextPrime 19 0 234318793653 467838976000) 1031 296 = true) := ⟨by decide +kernel⟩
lemma row290 : screen (nextPrime 19 0 234318793653 467838976000) 1031 296 = true := tile_row290.h

set_option maxHeartbeats 6400000 in
def tile_row291 : Tile (screen (nextPrime 19 0 234318793653 467838976000) 1327 434 = true) := ⟨by decide +kernel⟩
lemma row291 : screen (nextPrime 19 0 234318793653 467838976000) 1327 434 = true := tile_row291.h

set_option maxHeartbeats 6400000 in
lemma row292 : scan 19 1 45 234318793653 467838976000 = true := by
  exact many_cert (L:=1760) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=806) (n:=910) (window_cat (m:=646) (n:=160) row287 row288) (window_cat (m:=180) (n:=730) row289 (window_cat (m:=296) (n:=434) row290 row291)))

set_option maxHeartbeats 6400000 in
def tile_row293 : Tile (scan 19 1 45 10075708127079 20127708672000 = true) := ⟨by decide +kernel⟩
lemma row293 : scan 19 1 45 10075708127079 20127708672000 = true := tile_row293.h

set_option maxHeartbeats 6400000 in
def tile_row294 : Tile (scan 19 1 45 433255449464397 865502105600000 = true) := ⟨by decide +kernel⟩
lemma row294 : scan 19 1 45 433255449464397 865502105600000 = true := tile_row294.h

set_option maxHeartbeats 6400000 in
lemma row295 : nextPrime 19 1 5449274271 10632704000 43 = true := by
  unfold nextPrime
  refine next_exp row292 ?_
  refine next_exp row293 ?_
  refine next_exp row294 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row296 : screen (nextPrime 19 1 5449274271 10632704000) 43 1 = true := by
  exact window_one row295

set_option maxHeartbeats 6400000 in
def tile_row297 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 44 3 = true) := ⟨by decide +kernel⟩
lemma row297 : screen (nextPrime 19 1 5449274271 10632704000) 44 3 = true := tile_row297.h

set_option maxHeartbeats 6400000 in
def tile_row298 : Tile (screen (nextPrime 19 0 256115890737 510369792000) 49 304 = true) := ⟨by decide +kernel⟩
lemma row298 : screen (nextPrime 19 0 256115890737 510369792000) 49 304 = true := tile_row298.h

set_option maxHeartbeats 6400000 in
def tile_row299 : Tile (screen (nextPrime 19 0 256115890737 510369792000) 353 240 = true) := ⟨by decide +kernel⟩
lemma row299 : screen (nextPrime 19 0 256115890737 510369792000) 353 240 = true := tile_row299.h

set_option maxHeartbeats 6400000 in
def tile_row300 : Tile (screen (nextPrime 19 0 256115890737 510369792000) 593 233 = true) := ⟨by decide +kernel⟩
lemma row300 : screen (nextPrime 19 0 256115890737 510369792000) 593 233 = true := tile_row300.h

set_option maxHeartbeats 6400000 in
lemma row301 : scan 19 1 49 256115890737 510369792000 = true := by
  exact many_cert (L:=825) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=304) (n:=473) row298 (window_cat (m:=240) (n:=233) row299 row300))

set_option maxHeartbeats 6400000 in
def tile_row302 : Tile (scan 19 1 49 12037446864639 23998012928000 = true) := ⟨by decide +kernel⟩
lemma row302 : scan 19 1 49 12037446864639 23998012928000 = true := tile_row302.h

set_option maxHeartbeats 6400000 in
def tile_row303 : Tile (scan 19 1 49 565760002638033 1127917240320000 = true) := ⟨by decide +kernel⟩
lemma row303 : scan 19 1 49 565760002638033 1127917240320000 = true := tile_row303.h

set_option maxHeartbeats 6400000 in
lemma row304 : nextPrime 19 1 5449274271 10632704000 47 = true := by
  unfold nextPrime
  refine next_exp row301 ?_
  refine next_exp row302 ?_
  refine next_exp row303 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row305 : screen (nextPrime 19 1 5449274271 10632704000) 47 1 = true := by
  exact window_one row304

set_option maxHeartbeats 6400000 in
def tile_row306 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 48 5 = true) := ⟨by decide +kernel⟩
lemma row306 : screen (nextPrime 19 1 5449274271 10632704000) 48 5 = true := tile_row306.h

set_option maxHeartbeats 6400000 in
def tile_row307 : Tile (screen (nextPrime 19 0 288811536363 574166016000) 55 226 = true) := ⟨by decide +kernel⟩
lemma row307 : screen (nextPrime 19 0 288811536363 574166016000) 55 226 = true := tile_row307.h

set_option maxHeartbeats 6400000 in
def tile_row308 : Tile (screen (nextPrime 19 0 288811536363 574166016000) 281 221 = true) := ⟨by decide +kernel⟩
lemma row308 : screen (nextPrime 19 0 288811536363 574166016000) 281 221 = true := tile_row308.h

set_option maxHeartbeats 6400000 in
lemma row309 : scan 19 1 55 288811536363 574166016000 = true := by
  exact many_cert (L:=501) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=226) (n:=221) row307 row308)

set_option maxHeartbeats 6400000 in
def tile_row310 : Tile (scan 19 1 55 15307011427239 30441431552000 = true) := ⟨by decide +kernel⟩
lemma row310 : scan 19 1 55 15307011427239 30441431552000 = true := tile_row310.h

set_option maxHeartbeats 6400000 in
def tile_row311 : Tile (scan 19 1 55 811271605643667 1613406504960000 = true) := ⟨by decide +kernel⟩
lemma row311 : scan 19 1 55 811271605643667 1613406504960000 = true := tile_row311.h

set_option maxHeartbeats 6400000 in
lemma row312 : nextPrime 19 1 5449274271 10632704000 53 = true := by
  unfold nextPrime
  refine next_exp row309 ?_
  refine next_exp row310 ?_
  refine next_exp row311 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row313 : screen (nextPrime 19 1 5449274271 10632704000) 53 1 = true := by
  exact window_one row312

set_option maxHeartbeats 6400000 in
def tile_row314 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 54 5 = true) := ⟨by decide +kernel⟩
lemma row314 : screen (nextPrime 19 1 5449274271 10632704000) 54 5 = true := tile_row314.h

set_option maxHeartbeats 6400000 in
def tile_row315 : Tile (scan 19 1 61 321507181989 637962240000 = true) := ⟨by decide +kernel⟩
lemma row315 : scan 19 1 61 321507181989 637962240000 = true := tile_row315.h

set_option maxHeartbeats 6400000 in
def tile_row316 : Tile (scan 19 1 61 18968923737351 37650404864000 = true) := ⟨by decide +kernel⟩
lemma row316 : scan 19 1 61 18968923737351 37650404864000 = true := tile_row316.h

set_option maxHeartbeats 6400000 in
def tile_row317 : Tile (scan 19 1 61 1119166500503709 2221384519680000 = true) := ⟨by decide +kernel⟩
lemma row317 : scan 19 1 61 1119166500503709 2221384519680000 = true := tile_row317.h

set_option maxHeartbeats 6400000 in
lemma row318 : nextPrime 19 1 5449274271 10632704000 59 = true := by
  unfold nextPrime
  refine next_exp row315 ?_
  refine next_exp row316 ?_
  refine next_exp row317 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row319 : screen (nextPrime 19 1 5449274271 10632704000) 59 1 = true := by
  exact window_one row318

set_option maxHeartbeats 6400000 in
def tile_row320 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 60 7 = true) := ⟨by decide +kernel⟩
lemma row320 : screen (nextPrime 19 1 5449274271 10632704000) 60 7 = true := tile_row320.h

set_option maxHeartbeats 6400000 in
def tile_row321 : Tile (scan 19 1 69 365101376157 723023872000 = true) := ⟨by decide +kernel⟩
lemma row321 : scan 19 1 69 365101376157 723023872000 = true := tile_row321.h

set_option maxHeartbeats 6400000 in
def tile_row322 : Tile (scan 19 1 69 24461792202519 48453232128000 = true) := ⟨by decide +kernel⟩
lemma row322 : scan 19 1 69 24461792202519 48453232128000 = true := tile_row322.h

set_option maxHeartbeats 6400000 in
def tile_row323 : Tile (scan 19 1 69 1638940077568773 3246377185280000 = true) := ⟨by decide +kernel⟩
lemma row323 : scan 19 1 69 1638940077568773 3246377185280000 = true := tile_row323.h

set_option maxHeartbeats 6400000 in
lemma row324 : nextPrime 19 1 5449274271 10632704000 67 = true := by
  unfold nextPrime
  refine next_exp row321 ?_
  refine next_exp row322 ?_
  refine next_exp row323 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row325 : screen (nextPrime 19 1 5449274271 10632704000) 67 1 = true := by
  exact window_one row324

set_option maxHeartbeats 6400000 in
def tile_row326 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 68 5 = true) := ⟨by decide +kernel⟩
lemma row326 : screen (nextPrime 19 1 5449274271 10632704000) 68 5 = true := tile_row326.h

set_option maxHeartbeats 6400000 in
def tile_row327 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 73 6 = true) := ⟨by decide +kernel⟩
lemma row327 : screen (nextPrime 19 1 5449274271 10632704000) 73 6 = true := tile_row327.h

set_option maxHeartbeats 6400000 in
def tile_row328 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 79 4 = true) := ⟨by decide +kernel⟩
lemma row328 : screen (nextPrime 19 1 5449274271 10632704000) 79 4 = true := tile_row328.h

set_option maxHeartbeats 6400000 in
def tile_row329 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 83 14 = true) := ⟨by decide +kernel⟩
lemma row329 : screen (nextPrime 19 1 5449274271 10632704000) 83 14 = true := tile_row329.h

set_option maxHeartbeats 6400000 in
def tile_row330 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 97 12 = true) := ⟨by decide +kernel⟩
lemma row330 : screen (nextPrime 19 1 5449274271 10632704000) 97 12 = true := tile_row330.h

set_option maxHeartbeats 6400000 in
def tile_row331 : Tile (screen (nextPrime 19 1 5449274271 10632704000) 109 55 = true) := ⟨by decide +kernel⟩
lemma row331 : screen (nextPrime 19 1 5449274271 10632704000) 109 55 = true := tile_row331.h

set_option maxHeartbeats 6400000 in
lemma block285 : slots 19 39 2 [] 5449274271 10632704000 = true := by
  rw [slots]
  exact many_cert (L:=163) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=21) (n:=104) (window_cat (m:=9) (n:=12) (window_cat (m:=5) (n:=4) (window_cat (m:=4) (n:=1) row286 row296) (window_cat (m:=3) (n:=1) row297 row305)) (window_cat (m:=6) (n:=6) (window_cat (m:=5) (n:=1) row306 row313) (window_cat (m:=5) (n:=1) row314 row319))) (window_cat (m:=19) (n:=85) (window_cat (m:=8) (n:=11) (window_cat (m:=7) (n:=1) row320 row325) (window_cat (m:=5) (n:=6) row326 row327)) (window_cat (m:=18) (n:=67) (window_cat (m:=4) (n:=14) row328 row329) (window_cat (m:=12) (n:=55) row330 row331))))

set_option maxHeartbeats 6400000 in
def tile_row333 : Tile (screen (nextPrime 19 1 201623148027 393689856000) 39 22 = true) := ⟨by decide +kernel⟩
lemma row333 : screen (nextPrime 19 1 201623148027 393689856000) 39 22 = true := tile_row333.h

set_option maxHeartbeats 6400000 in
def tile_row334 : Tile (screen (nextPrime 19 1 201623148027 393689856000) 61 10 = true) := ⟨by decide +kernel⟩
lemma row334 : screen (nextPrime 19 1 201623148027 393689856000) 61 10 = true := tile_row334.h

set_option maxHeartbeats 6400000 in
def tile_row335 : Tile (screen (nextPrime 19 1 201623148027 393689856000) 71 12 = true) := ⟨by decide +kernel⟩
lemma row335 : screen (nextPrime 19 1 201623148027 393689856000) 71 12 = true := tile_row335.h

set_option maxHeartbeats 6400000 in
def tile_row336 : Tile (screen (nextPrime 19 1 201623148027 393689856000) 83 86 = true) := ⟨by decide +kernel⟩
lemma row336 : screen (nextPrime 19 1 201623148027 393689856000) 83 86 = true := tile_row336.h

set_option maxHeartbeats 6400000 in
lemma block332 : slots 19 39 2 [] 201623148027 393689856000 = true := by
  rw [slots]
  exact many_cert (L:=168) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=32) (n:=98) (window_cat (m:=22) (n:=10) row333 row334) (window_cat (m:=12) (n:=86) row335 row336))

set_option maxHeartbeats 6400000 in
lemma block337 : slots 19 39 2 [] 7460056476999 14566804480000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block338 : slots 19 39 2 [] 276022089648963 538972045568000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block284 : slots 19 39 2 [(37,1,false)] 147277683 279808000 = true := by
  rw [slots]
  refine next_exp block285 ?_
  refine next_exp block332 ?_
  refine next_exp block337 ?_
  refine next_exp block338 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row341 : Tile (screen (nextPrime 19 1 168927502401 329946096000) 39 22 = true) := ⟨by decide +kernel⟩
lemma row341 : screen (nextPrime 19 1 168927502401 329946096000) 39 22 = true := tile_row341.h

set_option maxHeartbeats 6400000 in
def tile_row342 : Tile (screen (nextPrime 19 1 168927502401 329946096000) 61 10 = true) := ⟨by decide +kernel⟩
lemma row342 : screen (nextPrime 19 1 168927502401 329946096000) 61 10 = true := tile_row342.h

set_option maxHeartbeats 6400000 in
def tile_row343 : Tile (screen (nextPrime 19 1 168927502401 329946096000) 71 12 = true) := ⟨by decide +kernel⟩
lemma row343 : screen (nextPrime 19 1 168927502401 329946096000) 71 12 = true := tile_row343.h

set_option maxHeartbeats 6400000 in
def tile_row344 : Tile (screen (nextPrime 19 1 168927502401 329946096000) 83 88 = true) := ⟨by decide +kernel⟩
lemma row344 : screen (nextPrime 19 1 168927502401 329946096000) 83 88 = true := tile_row344.h

set_option maxHeartbeats 6400000 in
lemma block340 : slots 19 39 2 [] 168927502401 329946096000 = true := by
  rw [slots]
  exact many_cert (L:=170) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=32) (n:=100) (window_cat (m:=22) (n:=10) row341 row342) (window_cat (m:=12) (n:=88) row343 row344))

set_option maxHeartbeats 6400000 in
lemma block345 : slots 19 39 2 [] 6250317588837 12216688344000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block346 : slots 19 39 2 [] 231261750786969 452026151520000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block339 : slots 19 39 2 [(37,1,false)] 4565608173 8682792000 = true := by
  rw [slots]
  refine next_exp block340 ?_
  refine next_exp block345 ?_
  refine next_exp block346 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block347 : slots 19 39 2 [(37,1,false)] 141533853363 269175296000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block348 : slots 19 39 2 [(37,1,false)] 4387549454253 8344442920000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block349 : slots 19 39 2 [(37,1,false)] 136014033081843 258677739264000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block283 : slots 19 39 2 [(31,1,false),(37,1,false)] 4750893 8744000 = true := by
  rw [slots]
  refine next_exp block284 ?_
  refine next_exp block339 ?_
  refine next_exp block347 ?_
  refine next_exp block348 ?_
  refine next_exp block349 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row353 : Tile (screen (nextPrime 19 1 103536211149 202553011200) 39 22 = true) := ⟨by decide +kernel⟩
lemma row353 : screen (nextPrime 19 1 103536211149 202553011200) 39 22 = true := tile_row353.h

set_option maxHeartbeats 6400000 in
def tile_row354 : Tile (screen (nextPrime 19 1 103536211149 202553011200) 61 6 = true) := ⟨by decide +kernel⟩
lemma row354 : screen (nextPrime 19 1 103536211149 202553011200) 61 6 = true := tile_row354.h

set_option maxHeartbeats 6400000 in
def tile_row355 : Tile (screen (nextPrime 19 1 103536211149 202553011200) 67 6 = true) := ⟨by decide +kernel⟩
lemma row355 : screen (nextPrime 19 1 103536211149 202553011200) 67 6 = true := tile_row355.h

set_option maxHeartbeats 6400000 in
def tile_row356 : Tile (screen (nextPrime 19 1 103536211149 202553011200) 73 10 = true) := ⟨by decide +kernel⟩
lemma row356 : screen (nextPrime 19 1 103536211149 202553011200) 73 10 = true := tile_row356.h

set_option maxHeartbeats 6400000 in
def tile_row357 : Tile (screen (nextPrime 19 1 103536211149 202553011200) 83 18 = true) := ⟨by decide +kernel⟩
lemma row357 : screen (nextPrime 19 1 103536211149 202553011200) 83 18 = true := tile_row357.h

set_option maxHeartbeats 6400000 in
def tile_row358 : Tile (screen (nextPrime 19 1 103536211149 202553011200) 101 83 = true) := ⟨by decide +kernel⟩
lemma row358 : screen (nextPrime 19 1 103536211149 202553011200) 101 83 = true := tile_row358.h

set_option maxHeartbeats 6400000 in
lemma block352 : slots 19 39 2 [] 103536211149 202553011200 = true := by
  rw [slots]
  exact many_cert (L:=183) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=34) (n:=111) (window_cat (m:=22) (n:=12) row353 (window_cat (m:=6) (n:=6) row354 row355)) (window_cat (m:=10) (n:=101) row356 (window_cat (m:=18) (n:=83) row357 row358)))

set_option maxHeartbeats 6400000 in
lemma block359 : slots 19 39 2 [] 3830839812513 7499791756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block360 : slots 19 39 2 [] 141741073062981 277497625344000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block351 : slots 19 39 2 [(37,1,false)] 2798275977 5330342400 = true := by
  rw [slots]
  refine next_exp block352 ?_
  refine next_exp block359 ?_
  refine next_exp block360 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block361 : slots 19 39 2 [(37,1,false)] 86746555287 165407187600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block362 : slots 19 39 2 [(37,1,false)] 2689143213897 5127789388800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block363 : slots 19 39 2 [(37,1,false)] 83363439630807 158961637626000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block350 : slots 19 39 2 [(31,1,false),(37,1,false)] 90266967 166573200 = true := by
  rw [slots]
  refine next_exp block351 ?_
  refine next_exp block361 ?_
  refine next_exp block362 ?_
  refine next_exp block363 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block364 : slots 19 39 2 [(31,1,false),(37,1,false)] 1715072373 3165328000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block365 : slots 19 39 2 [(31,1,false),(37,1,false)] 32586375087 60141669200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block366 : slots 19 39 2 [(31,1,false),(37,1,false)] 619141126653 1142692152000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block367 : slots 19 39 2 [(31,1,false),(37,1,false)] 11763681406407 21711151325200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block368 : slots 19 39 2 [(31,1,false),(37,1,false)] 223509946721733 412511875616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block282 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 250047 437200 = true := by
  rw [slots]
  refine next_exp block283 ?_
  refine next_exp block350 ?_
  refine next_exp block364 ?_
  refine next_exp block365 ?_
  refine next_exp block366 ?_
  refine next_exp block367 ?_
  refine next_exp block368 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row373 : Tile (screen (nextPrime 19 1 38144919897 74455509760) 39 8 = true) := ⟨by decide +kernel⟩
lemma row373 : screen (nextPrime 19 1 38144919897 74455509760) 39 8 = true := tile_row373.h

set_option maxHeartbeats 6400000 in
def tile_row374 : Tile (screen (nextPrime 19 0 1792811235159 3573864468480) 49 628 = true) := ⟨by decide +kernel⟩
lemma row374 : screen (nextPrime 19 0 1792811235159 3573864468480) 49 628 = true := tile_row374.h

set_option maxHeartbeats 6400000 in
def tile_row375 : Tile (screen (nextPrime 19 0 1792811235159 3573864468480) 677 238 = true) := ⟨by decide +kernel⟩
lemma row375 : screen (nextPrime 19 0 1792811235159 3573864468480) 677 238 = true := tile_row375.h

set_option maxHeartbeats 6400000 in
lemma row376 : scan 19 1 49 1792811235159 3573864468480 = true := by
  exact many_cert (L:=914) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=628) (n:=238) row374 row375)

set_option maxHeartbeats 6400000 in
def tile_row377 : Tile (scan 19 1 49 84262128052473 168046085528320 = true) := ⟨by decide +kernel⟩
lemma row377 : scan 19 1 49 84262128052473 168046085528320 = true := tile_row377.h

set_option maxHeartbeats 6400000 in
def tile_row378 : Tile (scan 19 1 49 3960320018466231 7898240475340800 = true) := ⟨by decide +kernel⟩
lemma row378 : scan 19 1 49 3960320018466231 7898240475340800 = true := tile_row378.h

set_option maxHeartbeats 6400000 in
lemma row379 : nextPrime 19 1 38144919897 74455509760 47 = true := by
  unfold nextPrime
  refine next_exp row376 ?_
  refine next_exp row377 ?_
  refine next_exp row378 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row380 : screen (nextPrime 19 1 38144919897 74455509760) 47 1 = true := by
  exact window_one row379

set_option maxHeartbeats 6400000 in
def tile_row381 : Tile (screen (nextPrime 19 1 38144919897 74455509760) 48 11 = true) := ⟨by decide +kernel⟩
lemma row381 : screen (nextPrime 19 1 38144919897 74455509760) 48 11 = true := tile_row381.h

set_option maxHeartbeats 6400000 in
def tile_row382 : Tile (screen (nextPrime 19 1 38144919897 74455509760) 59 2 = true) := ⟨by decide +kernel⟩
lemma row382 : screen (nextPrime 19 1 38144919897 74455509760) 59 2 = true := tile_row382.h

set_option maxHeartbeats 6400000 in
def tile_row383 : Tile (screen (nextPrime 19 1 38144919897 74455509760) 61 6 = true) := ⟨by decide +kernel⟩
lemma row383 : screen (nextPrime 19 1 38144919897 74455509760) 61 6 = true := tile_row383.h

set_option maxHeartbeats 6400000 in
def tile_row384 : Tile (screen (nextPrime 19 1 38144919897 74455509760) 67 6 = true) := ⟨by decide +kernel⟩
lemma row384 : screen (nextPrime 19 1 38144919897 74455509760) 67 6 = true := tile_row384.h

set_option maxHeartbeats 6400000 in
def tile_row385 : Tile (screen (nextPrime 19 1 38144919897 74455509760) 73 10 = true) := ⟨by decide +kernel⟩
lemma row385 : screen (nextPrime 19 1 38144919897 74455509760) 73 10 = true := tile_row385.h

set_option maxHeartbeats 6400000 in
def tile_row386 : Tile (screen (nextPrime 19 1 38144919897 74455509760) 83 84 = true) := ⟨by decide +kernel⟩
lemma row386 : screen (nextPrime 19 1 38144919897 74455509760) 83 84 = true := tile_row386.h

set_option maxHeartbeats 6400000 in
lemma block372 : slots 19 39 2 [] 38144919897 74455509760 = true := by
  rw [slots]
  exact many_cert (L:=166) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=22) (n:=106) (window_cat (m:=9) (n:=13) (window_cat (m:=8) (n:=1) row373 row380) (window_cat (m:=11) (n:=2) row381 row382)) (window_cat (m:=12) (n:=94) (window_cat (m:=6) (n:=6) row383 row384) (window_cat (m:=10) (n:=84) row385 row386)))

set_option maxHeartbeats 6400000 in
lemma block387 : slots 19 39 2 [] 1411362036189 2756813216640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block388 : slots 19 39 2 [] 52220395338993 102004048371200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block371 : slots 19 39 2 [(37,1,false)] 1030943781 1959355520 = true := by
  rw [slots]
  refine next_exp block372 ?_
  refine next_exp block387 ?_
  refine next_exp block388 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row391 : Tile (screen (nextPrime 19 1 1182492516807 2310447537240) 39 100 = true) := ⟨by decide +kernel⟩
lemma row391 : screen (nextPrime 19 1 1182492516807 2310447537240) 39 100 = true := tile_row391.h

set_option maxHeartbeats 6400000 in
def tile_row392 : Tile (screen (nextPrime 19 1 1182492516807 2310447537240) 139 35 = true) := ⟨by decide +kernel⟩
lemma row392 : screen (nextPrime 19 1 1182492516807 2310447537240) 139 35 = true := tile_row392.h

set_option maxHeartbeats 6400000 in
lemma block390 : slots 19 39 2 [] 1182492516807 2310447537240 = true := by
  rw [slots]
  exact many_cert (L:=173) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=100) (n:=35) row391 row392)

set_option maxHeartbeats 6400000 in
lemma block393 : slots 19 39 2 [] 43752223121859 85547360128860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block389 : slots 19 39 2 [(37,1,false)] 31959257211 60801250980 = true := by
  rw [slots]
  refine next_exp block390 ?_
  refine next_exp block393 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block394 : slots 19 39 2 [(37,1,false)] 990736973541 1884900010240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block395 : slots 19 39 2 [(37,1,false)] 30712846179771 58431961547300 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block370 : slots 19 39 2 [(31,1,false),(37,1,false)] 33256251 61229860 = true := by
  rw [slots]
  refine next_exp block371 ?_
  refine next_exp block389 ?_
  refine next_exp block394 ?_
  refine next_exp block395 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row399 : Tile (screen (nextPrime 19 1 724753478043 1418377460928) 39 64 = true) := ⟨by decide +kernel⟩
lemma row399 : screen (nextPrime 19 1 724753478043 1418377460928) 39 64 = true := tile_row399.h

set_option maxHeartbeats 6400000 in
def tile_row400 : Tile (screen (nextPrime 19 1 724753478043 1418377460928) 103 84 = true) := ⟨by decide +kernel⟩
lemma row400 : screen (nextPrime 19 1 724753478043 1418377460928) 103 84 = true := tile_row400.h

set_option maxHeartbeats 6400000 in
lemma block398 : slots 19 39 2 [] 724753478043 1418377460928 = true := by
  rw [slots]
  exact many_cert (L:=186) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=64) (n:=84) row399 row400)

set_option maxHeartbeats 6400000 in
lemma block401 : slots 19 39 2 [] 26815878687591 52517291776992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block397 : slots 19 39 2 [(37,1,false)] 19587931839 37325722656 = true := by
  rw [slots]
  refine next_exp block398 ?_
  refine next_exp block401 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block402 : slots 19 39 2 [(37,1,false)] 607225887009 1158263831169 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block403 : slots 19 39 2 [(37,1,false)] 18824002497279 35907345195072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block396 : slots 19 39 2 [(31,1,false),(37,1,false)] 631868769 1166428833 = true := by
  rw [slots]
  refine next_exp block397 ?_
  refine next_exp block402 ?_
  refine next_exp block403 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block404 : slots 19 39 2 [(31,1,false),(37,1,false)] 12005506611 22165209320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block405 : slots 19 39 2 [(31,1,false),(37,1,false)] 228104625609 421142038573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block406 : slots 19 39 2 [(31,1,false),(37,1,false)] 4333987886571 8001701794380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block407 : slots 19 39 2 [(31,1,false),(37,1,false)] 82345769844849 152032337154713 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block369 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 1750329 3061493 = true := by
  rw [slots]
  refine next_exp block370 ?_
  refine next_exp block396 ?_
  refine next_exp block404 ?_
  refine next_exp block405 ?_
  refine next_exp block406 ?_
  refine next_exp block407 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row412 : Tile (screen (nextPrime 19 1 267014439279 521215150080) 39 22 = true) := ⟨by decide +kernel⟩
lemma row412 : screen (nextPrime 19 1 267014439279 521215150080) 39 22 = true := tile_row412.h

set_option maxHeartbeats 6400000 in
def tile_row413 : Tile (screen (nextPrime 19 1 267014439279 521215150080) 61 12 = true) := ⟨by decide +kernel⟩
lemma row413 : screen (nextPrime 19 1 267014439279 521215150080) 61 12 = true := tile_row413.h

set_option maxHeartbeats 6400000 in
def tile_row414 : Tile (screen (nextPrime 19 1 267014439279 521215150080) 73 28 = true) := ⟨by decide +kernel⟩
lemma row414 : screen (nextPrime 19 1 267014439279 521215150080) 73 28 = true := tile_row414.h

set_option maxHeartbeats 6400000 in
def tile_row415 : Tile (screen (nextPrime 19 1 267014439279 521215150080) 101 66 = true) := ⟨by decide +kernel⟩
lemma row415 : screen (nextPrime 19 1 267014439279 521215150080) 101 66 = true := tile_row415.h

set_option maxHeartbeats 6400000 in
lemma block411 : slots 19 39 2 [] 267014439279 521215150080 = true := by
  rw [slots]
  exact many_cert (L:=166) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=34) (n:=94) (window_cat (m:=22) (n:=12) row412 row413) (window_cat (m:=28) (n:=66) row414 row415))

set_option maxHeartbeats 6400000 in
lemma block416 : slots 19 39 2 [] 9879534253323 19298676741120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block417 : slots 19 39 2 [] 365542767372951 714064755609600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block410 : slots 19 39 2 [(37,1,false)] 7216606467 13716188160 = true := by
  rw [slots]
  refine next_exp block411 ?_
  refine next_exp block416 ?_
  refine next_exp block417 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block418 : slots 19 39 2 [(37,1,false)] 223714800477 425630463840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block419 : slots 19 39 2 [(37,1,false)] 6935158814787 13194973009920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block420 : slots 19 39 2 [(37,1,false)] 214989923258397 409044591938400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block409 : slots 19 39 2 [(31,1,false),(37,1,false)] 232793757 428630880 = true := by
  rw [slots]
  refine next_exp block410 ?_
  refine next_exp block418 ?_
  refine next_exp block419 ?_
  refine next_exp block420 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block421 : slots 19 39 2 [(31,1,false),(37,1,false)] 4423081383 8165418264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block422 : slots 19 39 2 [(31,1,false),(37,1,false)] 84038546277 155164378560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block423 : slots 19 39 2 [(31,1,false),(37,1,false)] 1596732379263 2948144624184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block424 : slots 19 39 2 [(31,1,false),(37,1,false)] 30337915205997 56014769291040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block408 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 12252303 21431544 = true := by
  rw [slots]
  refine next_exp block409 ?_
  refine next_exp block421 ?_
  refine next_exp block422 ?_
  refine next_exp block423 ?_
  refine next_exp block424 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block425 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 85766121 150021901 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block426 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block427 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block428 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block429 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block430 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block431 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 10090298369529 17649948062293 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block432 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 70632088586703 123549636437144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 39 2 [(7,1,false),(19,1,false),(31,1,false),(37,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block77 ?_
  refine next_exp block282 ?_
  refine next_exp block369 ?_
  refine next_exp block408 ?_
  refine next_exp block425 ?_
  refine next_exp block426 ?_
  refine next_exp block427 ?_
  refine next_exp block428 ?_
  refine next_exp block429 ?_
  refine next_exp block430 ?_
  refine next_exp block431 ?_
  refine next_exp block432 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all747 : slots 19 39 2 [(3,6,true),(7,1,false),(19,1,false),(31,1,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,1,false),(19,1,false),(31,1,false),(37,1,false)] 39 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^t1 * (19:ℕ)^t2 * (31:ℕ)^t3 * (37:ℕ)^t4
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
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all747 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=31) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=37) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 31 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 37 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=31) t3 hx (by decide) (by omega))).mul_left (cp (p:=37) t4 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 111209679) res7 (by decide : 0 < (111209679:ℕ)) (by decide +kernel) (t1-1)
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

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 31, 43]
def middle : List ℕ := [47, 57, 63, 81, 93, 129, 133, 141, 171, 189, 217, 243, 279, 301, 329, 387, 399, 423, 513, 567, 589, 651, 729, 817, 837, 893, 903, 987, 1161, 1197, 1269, 1333, 1457, 1539, 1701, 1767, 1953, 2021, 2451, 2511, 2679, 2709, 2961, 3483, 3591, 3807, 3999, 4123, 4371, 4617, 5103, 5301, 5719, 5859, 6063, 6251, 7353, 7533, 8037, 8127, 8883, 9331, 10199, 10449, 10773, 11421, 11997, 12369, 13113, 13851, 14147, 15903, 17157, 17577, 18189, 18753, 22059, 22599, 24111, 24381, 25327, 26649, 27683, 27993, 30597, 31347, 32319, 34263, 35991, 37107, 38399, 39339, 42441, 47709, 51471, 52731, 54567, 56259, 62651, 66177, 72333, 73143, 75981, 79947, 83049, 83979, 91791, 96957, 107973, 111321, 115197, 118017, 127323, 143127, 154413, 158193, 163701, 168777, 177289, 187953, 193781, 198531, 216999, 219429, 227943, 239841, 249147, 251937, 268793, 275373, 323919, 333963, 345591, 354051, 381969, 429381, 438557, 463239, 491103, 506331, 531867, 563859, 581343, 595593, 650997, 683829, 747441, 755811, 806379, 826119, 971757, 1001889, 1036773, 1062153, 1145907, 1190369, 1315671, 1389717, 1473309, 1518993, 1595601, 1691577, 1744029, 2051487, 2242323, 2267433, 2419137, 2478357, 3005667, 3110319, 3437721, 3571107, 3947013, 4169151, 4556979, 4786803, 5074731, 5232087, 6154461, 6726969, 6802299, 7257411, 7435071, 8332583, 9330957, 10313163, 10713321, 11841039, 14360409, 15224193, 15696261, 18463383, 20180907, 21772233, 24997749, 27992871, 32139963, 35523117, 43081227, 45672579, 47088783, 65316699, 74993247, 96419889, 106569351, 129243681, 141266349, 195950097, 224979741, 289259667, 319708053, 674939223, 867779001, 2024817669]

set_option maxHeartbeats 1600000 in
lemma start : Dense 46 6074453007 :=
  checked small middle 46 (6074453007/2) 70 6074453007 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 6074453007 7 13 :=
  rep_checked 6074453007 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 6074453007 19 37 :=
  rep_checked 6074453007 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 6074453007 31 76 :=
  rep_checked 6074453007 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 6074453007 43 88 :=
  rep_checked 6074453007 43 88 [1, 3, 7, 9, 19, 21, 27, 31] (fun i => ([0, 1, 88, 3, 4, 48, 49, 7, 8, 9, 10, 11, 12, 13, 57, 58, 16, 17, 61, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res47 : Rep 6074453007 47 92 :=
  rep_checked 6074453007 47 92 [1, 3, 7, 9, 19, 21, 27, 31] (fun i => ([0, 1, 49, 3, 4, 52, 53, 7, 8, 9, 10, 11, 12, 13, 61, 62, 16, 17, 65, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 92, 46] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block4 : slots 46 49 1 [(43,1,false),(47,1,false)] 3005667 5596160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 46 49 1 [(43,1,false),(47,1,false)] 93175677 173655840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 46 49 1 [(43,1,false),(47,1,false)] 2888445987 5383505920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 46 49 1 [(43,1,false),(47,1,false)] 89541825597 166888858400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 46 49 1 [(43,1,false),(47,1,false)] 2775796593507 5173554785280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 46 49 1 [(43,1,false),(47,1,false)] 86049694398717 160380198518560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 46 49 1 [(43,1,false),(47,1,false)] 2667540526360227 4971786154250240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 96957 174880 = true := by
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
lemma block11 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 1842183 3331464 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 35001477 63306560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 665028063 1202833384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 12635533197 22853843040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 240075130743 434223026504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 4561427484117 8250237512320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 86667122198223 156754512742824 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 1646675321766237 2978335742122400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 5103 8744 = true := by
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
def tile_row24 : Tile (screen (nextPrime 46 0 42521171049 84211015680) 49 114 = true) := ⟨by decide +kernel⟩
lemma row24 : screen (nextPrime 46 0 42521171049 84211015680) 49 114 = true := tile_row24.h

set_option maxHeartbeats 6400000 in
def tile_row25 : Tile (screen (nextPrime 46 0 42521171049 84211015680) 163 144 = true) := ⟨by decide +kernel⟩
lemma row25 : screen (nextPrime 46 0 42521171049 84211015680) 163 144 = true := tile_row25.h

set_option maxHeartbeats 6400000 in
lemma block23 : slots 46 49 1 [] 42521171049 84211015680 = true := by
  rw [slots]
  exact many_cert (L:=306) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=114) (n:=144) row24 row25)

set_option maxHeartbeats 6400000 in
lemma block26 : slots 46 49 1 [] 1998495039303 3959672133120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 46 49 1 [] 93929266847241 186106344652800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 46 49 1 [] 4414675541820327 8746999953077760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 46 49 1 [(47,1,false)] 904705767 1754396160 = true := by
  rw [slots]
  refine next_exp block23 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block29 : slots 46 49 1 [(47,1,false)] 38902347981 75478907520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 46 49 1 [(47,1,false)] 1672800963183 3245632896000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 46 49 1 [(47,1,false)] 71930441416869 139562254400640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 46 49 1 [(47,1,false)] 3093008980925367 6001176979100160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 46 49 1 [(43,1,false),(47,1,false)] 21039669 39872640 = true := by
  rw [slots]
  refine next_exp block22 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block33 : slots 46 49 1 [(43,1,false),(47,1,false)] 652229739 1237297860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 46 49 1 [(43,1,false),(47,1,false)] 20219121909 38357479680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 46 49 1 [(43,1,false),(47,1,false)] 626792779179 1189083116100 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 46 49 1 [(43,1,false),(47,1,false)] 19430576154549 36861577845120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 46 49 1 [(43,1,false),(47,1,false)] 602347860791019 1142708914444740 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 678699 1246020 = true := by
  rw [slots]
  refine next_exp block21 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block40 : slots 46 49 1 [(47,1,false)] 17189409573 33421246848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 46 49 1 [(47,1,false)] 739144611639 1437873188256 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 46 49 1 [(47,1,false)] 31783218300477 61829306668800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 46 49 1 [(47,1,false)] 1366678386920511 2658660946332192 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 46 49 1 [(43,1,false),(47,1,false)] 399753711 759573792 = true := by
  rw [slots]
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block44 : slots 46 49 1 [(43,1,false),(47,1,false)] 12392365041 23570524233 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 46 49 1 [(43,1,false),(47,1,false)] 384163316271 730709987904 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 46 49 1 [(43,1,false),(47,1,false)] 11909062804401 22652033361705 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 46 49 1 [(43,1,false),(47,1,false)] 369180946936431 702213057949536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 12895281 23736681 = true := by
  rw [slots]
  refine next_exp block39 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block48 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 245010339 451059240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 4655196441 8570187861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 88448732379 162833631660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 1680525915201 3093839063841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 31929992388819 58782942275280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 606669855387561 1116875903292621 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 35721 62301 = true := by
  rw [slots]
  refine next_exp block20 ?_
  refine next_exp block38 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block58 : slots 46 49 1 [] 297648197343 590954496000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 46 49 1 [] 13989465275121 27787172864000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 46 49 1 [] 657504867930687 1306009436160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 46 49 1 [(47,1,false)] 6332940369 12311552000 = true := by
  rw [slots]
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block61 : slots 46 49 1 [(47,1,false)] 272316435867 529676544000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 46 49 1 [(47,1,false)] 11709606742281 22776371200000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 46 49 1 [(47,1,false)] 503513089918083 979384241408000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 46 49 1 [(43,1,false),(47,1,false)] 147277683 279808000 = true := by
  rw [slots]
  refine next_exp block57 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block64 : slots 46 49 1 [(43,1,false),(47,1,false)] 4565608173 8682792000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 46 49 1 [(43,1,false),(47,1,false)] 141533853363 269175296000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 46 49 1 [(43,1,false),(47,1,false)] 4387549454253 8344442920000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 46 49 1 [(43,1,false),(47,1,false)] 136014033081843 258677739264000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 46 49 1 [(43,1,false),(47,1,false)] 4216435025537133 8019009925928000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 4750893 8744000 = true := by
  rw [slots]
  refine next_exp block56 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block69 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 90266967 166573200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 1715072373 3165328000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 32586375087 60141669200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 619141126653 1142692152000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 11763681406407 21711151325200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 223509946721733 412511875616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 46 49 1 [(31,1,false),(43,1,false),(47,1,false)] 4246688987712927 7837725637141200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 250047 437200 = true := by
  rw [slots]
  refine next_exp block55 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block76 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 1750329 3061493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 12252303 21431544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 85766121 150021901 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 10090298369529 17649948062293 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 70632088586703 123549636437144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 494424620106921 864847455061101 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 46 49 1 [(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 3460972340748447 6053932185428800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 46 49 1 [(7,1,false),(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block19 ?_
  refine next_exp block54 ?_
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
lemma all747 : slots 46 49 1 [(3,6,true),(7,1,false),(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,1,false),(19,1,false),(31,1,false),(43,1,false),(47,1,false)] 49 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 49 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^t1 * (19:ℕ)^t2 * (31:ℕ)^t3 * (43:ℕ)^t4 * (47:ℕ)^t5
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
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all747 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=31) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=43) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=47) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 31 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 43 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 47 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 49 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=31) t3 hx (by decide) (by omega))).mul_left (cp (p:=43) t4 hx (by decide) (by omega))).mul_left (cp (p:=47) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 6074453007) res7 (by decide : 0 < (6074453007:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 31) dm2 res31 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 43) dm3 res43 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 47) dm4 res47 po4 (by decide +kernel) (t5-1)
  have full : Dense 46 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 19 1 t2 le2,factor 31 1 t3 le3,factor 43 1 t4 le4,factor 47 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 49) (by decide : 0 < 46) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part1

namespace Part2

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 31, 57]
def middle : List ℕ := [63, 81, 93, 133, 171, 189, 217, 243, 279, 399, 513, 567, 589, 651, 729, 837, 1197, 1539, 1701, 1767, 1953, 2511, 3591, 4123, 4617, 5103, 5301, 5859, 7533, 10773, 12369, 13851, 15903, 17577, 22599, 32319, 37107, 47709, 52731, 96957, 111321, 143127, 158193, 333963, 429381, 1001889]

set_option maxHeartbeats 1600000 in
lemma start : Dense 46 3005667 :=
  checked small middle 46 (3005667/2) 84 3005667 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 3005667 7 13 :=
  rep_checked 3005667 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 3005667 19 37 :=
  rep_checked 3005667 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 3005667 31 76 :=
  rep_checked 3005667 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block4 : slots 46 49 3 [] 3005667 5596160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 46 49 3 [] 93175677 173655840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 46 49 3 [] 2888445987 5383505920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 46 49 3 [] 89541825597 166888858400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 46 49 3 [] 2775796593507 5173554785280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 46 49 3 [(31,1,false)] 96957 174880 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block9 : slots 46 49 3 [(31,1,false)] 1842183 3331464 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 46 49 3 [(31,1,false)] 35001477 63306560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 46 49 3 [(31,1,false)] 665028063 1202833384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 46 49 3 [(31,1,false)] 12635533197 22853843040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 46 49 3 [(31,1,false)] 240075130743 434223026504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 46 49 3 [(19,1,false),(31,1,false)] 5103 8744 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 46 2 21039669 39872640) 49 4 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 46 2 21039669 39872640) 49 4 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 46 1 1115102457 2153122560) 55 12 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 46 1 1115102457 2153122560) 55 12 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
def tile_row19 : Tile (screen (nextPrime 46 1 1115102457 2153122560) 67 49 = true) := ⟨by decide +kernel⟩
lemma row19 : screen (nextPrime 46 1 1115102457 2153122560) 67 49 = true := tile_row19.h

set_option maxHeartbeats 6400000 in
lemma row20 : scan 46 2 55 1115102457 2153122560 = true := by
  exact many_cert (L:=115) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=49) row18 row19)

set_option maxHeartbeats 6400000 in
def tile_row21 : Tile (screen (nextPrime 46 1 59100430221 114155368320) 55 46 = true) := ⟨by decide +kernel⟩
lemma row21 : screen (nextPrime 46 1 59100430221 114155368320) 55 46 = true := tile_row21.h

set_option maxHeartbeats 6400000 in
def tile_row22 : Tile (screen (nextPrime 46 1 59100430221 114155368320) 101 16 = true) := ⟨by decide +kernel⟩
lemma row22 : screen (nextPrime 46 1 59100430221 114155368320) 101 16 = true := tile_row22.h

set_option maxHeartbeats 6400000 in
lemma row23 : scan 46 2 55 59100430221 114155368320 = true := by
  exact many_cert (L:=116) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=46) (n:=16) row21 row22)

set_option maxHeartbeats 6400000 in
def tile_row24 : Tile (scan 46 2 55 3132322801713 6050274393600 = true) := ⟨by decide +kernel⟩
lemma row24 : scan 46 2 55 3132322801713 6050274393600 = true := tile_row24.h

set_option maxHeartbeats 6400000 in
lemma row25 : nextPrime 46 2 21039669 39872640 53 = true := by
  unfold nextPrime
  refine next_exp row20 ?_
  refine next_exp row23 ?_
  refine next_exp row24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 46 2 21039669 39872640) 53 1 = true := by
  exact window_one row25

set_option maxHeartbeats 6400000 in
def tile_row27 : Tile (screen (nextPrime 46 2 21039669 39872640) 54 5 = true) := ⟨by decide +kernel⟩
lemma row27 : screen (nextPrime 46 2 21039669 39872640) 54 5 = true := tile_row27.h

set_option maxHeartbeats 6400000 in
def tile_row28 : Tile (scan 46 2 61 1241340471 2392358400 = true) := ⟨by decide +kernel⟩
lemma row28 : scan 46 2 61 1241340471 2392358400 = true := tile_row28.h

set_option maxHeartbeats 6400000 in
def tile_row29 : Tile (scan 46 2 61 73239087789 141189018240 = true) := ⟨by decide +kernel⟩
lemma row29 : scan 46 2 61 73239087789 141189018240 = true := tile_row29.h

set_option maxHeartbeats 6400000 in
def tile_row30 : Tile (scan 46 2 61 4321106179551 8330191948800 = true) := ⟨by decide +kernel⟩
lemma row30 : scan 46 2 61 4321106179551 8330191948800 = true := tile_row30.h

set_option maxHeartbeats 6400000 in
lemma row31 : nextPrime 46 2 21039669 39872640 59 = true := by
  unfold nextPrime
  refine next_exp row28 ?_
  refine next_exp row29 ?_
  refine next_exp row30 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row32 : screen (nextPrime 46 2 21039669 39872640) 59 1 = true := by
  exact window_one row31

set_option maxHeartbeats 6400000 in
def tile_row33 : Tile (screen (nextPrime 46 2 21039669 39872640) 60 1 = true) := ⟨by decide +kernel⟩
lemma row33 : screen (nextPrime 46 2 21039669 39872640) 60 1 = true := tile_row33.h

set_option maxHeartbeats 6400000 in
def tile_row34 : Tile (scan 46 2 63 1283419809 2472103680 = true) := ⟨by decide +kernel⟩
lemma row34 : scan 46 2 63 1283419809 2472103680 = true := tile_row34.h

set_option maxHeartbeats 6400000 in
def tile_row35 : Tile (scan 46 2 63 78288608349 150838197120 = true) := ⟨by decide +kernel⟩
lemma row35 : scan 46 2 63 78288608349 150838197120 = true := tile_row35.h

set_option maxHeartbeats 6400000 in
def tile_row36 : Tile (scan 46 2 63 4775605109289 9201169896960 = true) := ⟨by decide +kernel⟩
lemma row36 : scan 46 2 63 4775605109289 9201169896960 = true := tile_row36.h

set_option maxHeartbeats 6400000 in
lemma row37 : nextPrime 46 2 21039669 39872640 61 = true := by
  unfold nextPrime
  refine next_exp row34 ?_
  refine next_exp row35 ?_
  refine next_exp row36 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row38 : screen (nextPrime 46 2 21039669 39872640) 61 1 = true := by
  exact window_one row37

set_option maxHeartbeats 6400000 in
def tile_row39 : Tile (screen (nextPrime 46 2 21039669 39872640) 62 11 = true) := ⟨by decide +kernel⟩
lemma row39 : screen (nextPrime 46 2 21039669 39872640) 62 11 = true := tile_row39.h

set_option maxHeartbeats 6400000 in
def tile_row40 : Tile (screen (nextPrime 46 2 21039669 39872640) 73 23 = true) := ⟨by decide +kernel⟩
lemma row40 : screen (nextPrime 46 2 21039669 39872640) 73 23 = true := tile_row40.h

set_option maxHeartbeats 6400000 in
lemma block16 : slots 46 49 3 [] 21039669 39872640 = true := by
  rw [slots]
  exact many_cert (L:=95) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=11) (n:=36) (window_cat (m:=5) (n:=6) (window_cat (m:=4) (n:=1) row17 row26) (window_cat (m:=5) (n:=1) row27 row32)) (window_cat (m:=2) (n:=34) (window_cat (m:=1) (n:=1) row33 row38) (window_cat (m:=11) (n:=23) row39 row40)))

set_option maxHeartbeats 6400000 in
def tile_row42 : Tile (screen (nextPrime 46 2 652229739 1237297860) 49 4 = true) := ⟨by decide +kernel⟩
lemma row42 : screen (nextPrime 46 2 652229739 1237297860) 49 4 = true := tile_row42.h

set_option maxHeartbeats 6400000 in
def tile_row43 : Tile (screen (nextPrime 46 1 34568176167 66814084440) 55 18 = true) := ⟨by decide +kernel⟩
lemma row43 : screen (nextPrime 46 1 34568176167 66814084440) 55 18 = true := tile_row43.h

set_option maxHeartbeats 6400000 in
def tile_row44 : Tile (screen (nextPrime 46 1 34568176167 66814084440) 73 47 = true) := ⟨by decide +kernel⟩
lemma row44 : screen (nextPrime 46 1 34568176167 66814084440) 73 47 = true := tile_row44.h

set_option maxHeartbeats 6400000 in
lemma row45 : scan 46 2 55 34568176167 66814084440 = true := by
  exact many_cert (L:=119) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=47) row43 row44)

set_option maxHeartbeats 6400000 in
def tile_row46 : Tile (scan 46 2 55 1832113336851 3542383773180 = true) := ⟨by decide +kernel⟩
lemma row46 : scan 46 2 55 1832113336851 3542383773180 = true := tile_row46.h

set_option maxHeartbeats 6400000 in
def tile_row47 : Tile (scan 46 2 55 97102006853103 187747577276400 = true) := ⟨by decide +kernel⟩
lemma row47 : scan 46 2 55 97102006853103 187747577276400 = true := tile_row47.h

set_option maxHeartbeats 6400000 in
lemma row48 : nextPrime 46 2 652229739 1237297860 53 = true := by
  unfold nextPrime
  refine next_exp row45 ?_
  refine next_exp row46 ?_
  refine next_exp row47 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row49 : screen (nextPrime 46 2 652229739 1237297860) 53 1 = true := by
  exact window_one row48

set_option maxHeartbeats 6400000 in
def tile_row50 : Tile (screen (nextPrime 46 2 652229739 1237297860) 54 7 = true) := ⟨by decide +kernel⟩
lemma row50 : screen (nextPrime 46 2 652229739 1237297860) 54 7 = true := tile_row50.h

set_option maxHeartbeats 6400000 in
def tile_row51 : Tile (screen (nextPrime 46 2 652229739 1237297860) 61 10 = true) := ⟨by decide +kernel⟩
lemma row51 : screen (nextPrime 46 2 652229739 1237297860) 61 10 = true := tile_row51.h

set_option maxHeartbeats 6400000 in
def tile_row52 : Tile (screen (nextPrime 46 2 652229739 1237297860) 71 27 = true) := ⟨by decide +kernel⟩
lemma row52 : screen (nextPrime 46 2 652229739 1237297860) 71 27 = true := tile_row52.h

set_option maxHeartbeats 6400000 in
lemma block41 : slots 46 49 3 [] 652229739 1237297860 = true := by
  rw [slots]
  exact many_cert (L:=97) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=5) (n:=44) (window_cat (m:=4) (n:=1) row42 row49) (window_cat (m:=7) (n:=37) row50 (window_cat (m:=10) (n:=27) row51 row52)))

set_option maxHeartbeats 6400000 in
def tile_row54 : Tile (screen (nextPrime 46 2 20219121909 38357479680) 49 24 = true) := ⟨by decide +kernel⟩
lemma row54 : screen (nextPrime 46 2 20219121909 38357479680) 49 24 = true := tile_row54.h

set_option maxHeartbeats 6400000 in
def tile_row55 : Tile (screen (nextPrime 46 2 20219121909 38357479680) 73 25 = true) := ⟨by decide +kernel⟩
lemma row55 : screen (nextPrime 46 2 20219121909 38357479680) 73 25 = true := tile_row55.h

set_option maxHeartbeats 6400000 in
lemma block53 : slots 46 49 3 [] 20219121909 38357479680 = true := by
  rw [slots]
  exact many_cert (L:=97) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=25) row54 row55)

set_option maxHeartbeats 6400000 in
lemma block56 : slots 46 49 3 [] 626792779179 1189083116100 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 46 49 3 [(31,1,false)] 678699 1246020 = true := by
  rw [slots]
  refine next_exp block16 ?_
  refine next_exp block41 ?_
  refine next_exp block53 ?_
  refine next_exp block56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row59 : Tile (screen (nextPrime 46 2 399753711 759573792) 49 4 = true) := ⟨by decide +kernel⟩
lemma row59 : screen (nextPrime 46 2 399753711 759573792) 49 4 = true := tile_row59.h

set_option maxHeartbeats 6400000 in
def tile_row60 : Tile (screen (nextPrime 46 1 21186946683 41016984768) 55 12 = true) := ⟨by decide +kernel⟩
lemma row60 : screen (nextPrime 46 1 21186946683 41016984768) 55 12 = true := tile_row60.h

set_option maxHeartbeats 6400000 in
def tile_row61 : Tile (screen (nextPrime 46 1 21186946683 41016984768) 67 34 = true) := ⟨by decide +kernel⟩
lemma row61 : screen (nextPrime 46 1 21186946683 41016984768) 67 34 = true := tile_row61.h

set_option maxHeartbeats 6400000 in
def tile_row62 : Tile (screen (nextPrime 46 1 21186946683 41016984768) 101 24 = true) := ⟨by decide +kernel⟩
lemma row62 : screen (nextPrime 46 1 21186946683 41016984768) 101 24 = true := tile_row62.h

set_option maxHeartbeats 6400000 in
lemma row63 : scan 46 2 55 21186946683 41016984768 = true := by
  exact many_cert (L:=124) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=58) row60 (window_cat (m:=34) (n:=24) row61 row62))

set_option maxHeartbeats 6400000 in
def tile_row64 : Tile (scan 46 2 55 1122908174199 2174659766496 = true) := ⟨by decide +kernel⟩
lemma row64 : scan 46 2 55 1122908174199 2174659766496 = true := tile_row64.h

set_option maxHeartbeats 6400000 in
def tile_row65 : Tile (scan 46 2 55 59514133232547 115257727198080 = true) := ⟨by decide +kernel⟩
lemma row65 : scan 46 2 55 59514133232547 115257727198080 = true := tile_row65.h

set_option maxHeartbeats 6400000 in
lemma row66 : nextPrime 46 2 399753711 759573792 53 = true := by
  unfold nextPrime
  refine next_exp row63 ?_
  refine next_exp row64 ?_
  refine next_exp row65 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 46 2 399753711 759573792) 53 1 = true := by
  exact window_one row66

set_option maxHeartbeats 6400000 in
def tile_row68 : Tile (screen (nextPrime 46 2 399753711 759573792) 54 5 = true) := ⟨by decide +kernel⟩
lemma row68 : screen (nextPrime 46 2 399753711 759573792) 54 5 = true := tile_row68.h

set_option maxHeartbeats 6400000 in
def tile_row69 : Tile (screen (nextPrime 46 1 23585468949 45574427520) 61 42 = true) := ⟨by decide +kernel⟩
lemma row69 : screen (nextPrime 46 1 23585468949 45574427520) 61 42 = true := tile_row69.h

set_option maxHeartbeats 6400000 in
def tile_row70 : Tile (screen (nextPrime 46 1 23585468949 45574427520) 103 16 = true) := ⟨by decide +kernel⟩
lemma row70 : screen (nextPrime 46 1 23585468949 45574427520) 103 16 = true := tile_row70.h

set_option maxHeartbeats 6400000 in
lemma row71 : scan 46 2 61 23585468949 45574427520 = true := by
  exact many_cert (L:=118) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=42) (n:=16) row69 row70)

set_option maxHeartbeats 6400000 in
def tile_row72 : Tile (scan 46 2 61 1391542667991 2689650797472 = true) := ⟨by decide +kernel⟩
lemma row72 : scan 46 2 61 1391542667991 2689650797472 = true := tile_row72.h

set_option maxHeartbeats 6400000 in
lemma row73 : nextPrime 46 2 399753711 759573792 59 = true := by
  unfold nextPrime
  refine next_exp row71 ?_
  refine next_exp row72 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row74 : screen (nextPrime 46 2 399753711 759573792) 59 1 = true := by
  exact window_one row73

set_option maxHeartbeats 6400000 in
def tile_row75 : Tile (screen (nextPrime 46 2 399753711 759573792) 60 7 = true) := ⟨by decide +kernel⟩
lemma row75 : screen (nextPrime 46 2 399753711 759573792) 60 7 = true := tile_row75.h

set_option maxHeartbeats 6400000 in
def tile_row76 : Tile (screen (nextPrime 46 2 399753711 759573792) 67 12 = true) := ⟨by decide +kernel⟩
lemma row76 : screen (nextPrime 46 2 399753711 759573792) 67 12 = true := tile_row76.h

set_option maxHeartbeats 6400000 in
def tile_row77 : Tile (screen (nextPrime 46 2 399753711 759573792) 79 22 = true) := ⟨by decide +kernel⟩
lemma row77 : screen (nextPrime 46 2 399753711 759573792) 79 22 = true := tile_row77.h

set_option maxHeartbeats 6400000 in
lemma block58 : slots 46 49 3 [] 399753711 759573792 = true := by
  rw [slots]
  exact many_cert (L:=100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=42) (window_cat (m:=4) (n:=6) row59 (window_cat (m:=1) (n:=5) row67 row68)) (window_cat (m:=8) (n:=34) (window_cat (m:=1) (n:=7) row74 row75) (window_cat (m:=12) (n:=22) row76 row77)))

set_option maxHeartbeats 6400000 in
def tile_row79 : Tile (screen (nextPrime 46 2 12392365041 23570524233) 49 10 = true) := ⟨by decide +kernel⟩
lemma row79 : screen (nextPrime 46 2 12392365041 23570524233) 49 10 = true := tile_row79.h

set_option maxHeartbeats 6400000 in
def tile_row80 : Tile (screen (nextPrime 46 2 12392365041 23570524233) 59 44 = true) := ⟨by decide +kernel⟩
lemma row80 : screen (nextPrime 46 2 12392365041 23570524233) 59 44 = true := tile_row80.h

set_option maxHeartbeats 6400000 in
lemma block78 : slots 46 49 3 [] 12392365041 23570524233 = true := by
  rw [slots]
  exact many_cert (L:=102) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=44) row79 row80)

set_option maxHeartbeats 6400000 in
lemma block81 : slots 46 49 3 [] 384163316271 730709987904 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 46 49 3 [(31,1,false)] 12895281 23736681 = true := by
  rw [slots]
  refine next_exp block58 ?_
  refine next_exp block78 ?_
  refine next_exp block81 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row84 : Tile (screen (nextPrime 46 2 7595320509 14433895680) 49 10 = true) := ⟨by decide +kernel⟩
lemma row84 : screen (nextPrime 46 2 7595320509 14433895680) 49 10 = true := tile_row84.h

set_option maxHeartbeats 6400000 in
def tile_row85 : Tile (screen (nextPrime 46 2 7595320509 14433895680) 59 42 = true) := ⟨by decide +kernel⟩
lemma row85 : screen (nextPrime 46 2 7595320509 14433895680) 59 42 = true := tile_row85.h

set_option maxHeartbeats 6400000 in
lemma block83 : slots 46 49 3 [] 7595320509 14433895680 = true := by
  rw [slots]
  exact many_cert (L:=100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=42) row84 row85)

set_option maxHeartbeats 6400000 in
lemma block86 : slots 46 49 3 [] 235454935779 447901825320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 46 49 3 [(31,1,false)] 245010339 451059240 = true := by
  rw [slots]
  refine next_exp block83 ?_
  refine next_exp block86 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block87 : slots 46 49 3 [(31,1,false)] 4655196441 8570187861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 46 49 3 [(31,1,false)] 88448732379 162833631660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 46 49 3 [(31,1,false)] 1680525915201 3093839063841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 46 49 3 [(19,1,false),(31,1,false)] 35721 62301 = true := by
  rw [slots]
  refine next_exp block15 ?_
  refine next_exp block57 ?_
  refine next_exp block82 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row93 : Tile (screen (nextPrime 46 2 147277683 279808000) 49 4 = true) := ⟨by decide +kernel⟩
lemma row93 : screen (nextPrime 46 2 147277683 279808000) 49 4 = true := tile_row93.h

set_option maxHeartbeats 6400000 in
def tile_row94 : Tile (screen (nextPrime 46 1 7805717199 15109632000) 55 6 = true) := ⟨by decide +kernel⟩
lemma row94 : screen (nextPrime 46 1 7805717199 15109632000) 55 6 = true := tile_row94.h

set_option maxHeartbeats 6400000 in
def tile_row95 : Tile (screen (nextPrime 46 1 7805717199 15109632000) 61 10 = true) := ⟨by decide +kernel⟩
lemma row95 : screen (nextPrime 46 1 7805717199 15109632000) 61 10 = true := tile_row95.h

set_option maxHeartbeats 6400000 in
def tile_row96 : Tile (screen (nextPrime 46 1 7805717199 15109632000) 71 54 = true) := ⟨by decide +kernel⟩
lemma row96 : screen (nextPrime 46 1 7805717199 15109632000) 71 54 = true := tile_row96.h

set_option maxHeartbeats 6400000 in
lemma row97 : scan 46 2 55 7805717199 15109632000 = true := by
  exact many_cert (L:=124) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=6) (n:=64) row94 (window_cat (m:=10) (n:=54) row95 row96))

set_option maxHeartbeats 6400000 in
def tile_row98 : Tile (scan 46 2 55 413703011547 801090304000 = true) := ⟨by decide +kernel⟩
lemma row98 : scan 46 2 55 413703011547 801090304000 = true := tile_row98.h

set_option maxHeartbeats 6400000 in
def tile_row99 : Tile (scan 46 2 55 21926259611991 42458065920000 = true) := ⟨by decide +kernel⟩
lemma row99 : scan 46 2 55 21926259611991 42458065920000 = true := tile_row99.h

set_option maxHeartbeats 6400000 in
lemma row100 : nextPrime 46 2 147277683 279808000 53 = true := by
  unfold nextPrime
  refine next_exp row97 ?_
  refine next_exp row98 ?_
  refine next_exp row99 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row101 : screen (nextPrime 46 2 147277683 279808000) 53 1 = true := by
  exact window_one row100

set_option maxHeartbeats 6400000 in
def tile_row102 : Tile (screen (nextPrime 46 2 147277683 279808000) 54 5 = true) := ⟨by decide +kernel⟩
lemma row102 : screen (nextPrime 46 2 147277683 279808000) 54 5 = true := tile_row102.h

set_option maxHeartbeats 6400000 in
def tile_row103 : Tile (screen (nextPrime 46 1 8689383297 16788480000) 61 36 = true) := ⟨by decide +kernel⟩
lemma row103 : screen (nextPrime 46 1 8689383297 16788480000) 61 36 = true := tile_row103.h

set_option maxHeartbeats 6400000 in
def tile_row104 : Tile (screen (nextPrime 46 1 8689383297 16788480000) 97 21 = true) := ⟨by decide +kernel⟩
lemma row104 : screen (nextPrime 46 1 8689383297 16788480000) 97 21 = true := tile_row104.h

set_option maxHeartbeats 6400000 in
lemma row105 : scan 46 2 61 8689383297 16788480000 = true := by
  exact many_cert (L:=117) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=36) (n:=21) row103 row104)

set_option maxHeartbeats 6400000 in
def tile_row106 : Tile (scan 46 2 61 512673614523 990800128000 = true) := ⟨by decide +kernel⟩
lemma row106 : scan 46 2 61 512673614523 990800128000 = true := tile_row106.h

set_option maxHeartbeats 6400000 in
def tile_row107 : Tile (scan 46 2 61 30247743256857 58457487360000 = true) := ⟨by decide +kernel⟩
lemma row107 : scan 46 2 61 30247743256857 58457487360000 = true := tile_row107.h

set_option maxHeartbeats 6400000 in
lemma row108 : nextPrime 46 2 147277683 279808000 59 = true := by
  unfold nextPrime
  refine next_exp row105 ?_
  refine next_exp row106 ?_
  refine next_exp row107 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row109 : screen (nextPrime 46 2 147277683 279808000) 59 1 = true := by
  exact window_one row108

set_option maxHeartbeats 6400000 in
def tile_row110 : Tile (screen (nextPrime 46 2 147277683 279808000) 60 7 = true) := ⟨by decide +kernel⟩
lemma row110 : screen (nextPrime 46 2 147277683 279808000) 60 7 = true := tile_row110.h

set_option maxHeartbeats 6400000 in
def tile_row111 : Tile (screen (nextPrime 46 2 147277683 279808000) 67 12 = true) := ⟨by decide +kernel⟩
lemma row111 : screen (nextPrime 46 2 147277683 279808000) 67 12 = true := tile_row111.h

set_option maxHeartbeats 6400000 in
def tile_row112 : Tile (screen (nextPrime 46 2 147277683 279808000) 79 21 = true) := ⟨by decide +kernel⟩
lemma row112 : screen (nextPrime 46 2 147277683 279808000) 79 21 = true := tile_row112.h

set_option maxHeartbeats 6400000 in
lemma block92 : slots 46 49 3 [] 147277683 279808000 = true := by
  rw [slots]
  exact many_cert (L:=99) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=41) (window_cat (m:=4) (n:=6) row93 (window_cat (m:=1) (n:=5) row101 row102)) (window_cat (m:=8) (n:=33) (window_cat (m:=1) (n:=7) row109 row110) (window_cat (m:=12) (n:=21) row111 row112)))

set_option maxHeartbeats 6400000 in
def tile_row114 : Tile (screen (nextPrime 46 2 4565608173 8682792000) 49 10 = true) := ⟨by decide +kernel⟩
lemma row114 : screen (nextPrime 46 2 4565608173 8682792000) 49 10 = true := tile_row114.h

set_option maxHeartbeats 6400000 in
def tile_row115 : Tile (screen (nextPrime 46 2 4565608173 8682792000) 59 12 = true) := ⟨by decide +kernel⟩
lemma row115 : screen (nextPrime 46 2 4565608173 8682792000) 59 12 = true := tile_row115.h

set_option maxHeartbeats 6400000 in
def tile_row116 : Tile (screen (nextPrime 46 2 4565608173 8682792000) 71 31 = true) := ⟨by decide +kernel⟩
lemma row116 : screen (nextPrime 46 2 4565608173 8682792000) 71 31 = true := tile_row116.h

set_option maxHeartbeats 6400000 in
lemma block113 : slots 46 49 3 [] 4565608173 8682792000 = true := by
  rw [slots]
  exact many_cert (L:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=43) row114 (window_cat (m:=12) (n:=31) row115 row116))

set_option maxHeartbeats 6400000 in
lemma block117 : slots 46 49 3 [] 141533853363 269175296000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 46 49 3 [(31,1,false)] 4750893 8744000 = true := by
  rw [slots]
  refine next_exp block92 ?_
  refine next_exp block113 ?_
  refine next_exp block117 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row120 : Tile (screen (nextPrime 46 2 2798275977 5330342400) 49 4 = true) := ⟨by decide +kernel⟩
lemma row120 : screen (nextPrime 46 2 2798275977 5330342400) 49 4 = true := tile_row120.h

set_option maxHeartbeats 6400000 in
def tile_row121 : Tile (screen (nextPrime 46 1 148308626781 287838489600) 55 24 = true) := ⟨by decide +kernel⟩
lemma row121 : screen (nextPrime 46 1 148308626781 287838489600) 55 24 = true := tile_row121.h

set_option maxHeartbeats 6400000 in
def tile_row122 : Tile (screen (nextPrime 46 1 148308626781 287838489600) 79 57 = true) := ⟨by decide +kernel⟩
lemma row122 : screen (nextPrime 46 1 148308626781 287838489600) 79 57 = true := tile_row122.h

set_option maxHeartbeats 6400000 in
lemma row123 : scan 46 2 55 148308626781 287838489600 = true := by
  exact many_cert (L:=135) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=57) row121 row122)

set_option maxHeartbeats 6400000 in
def tile_row124 : Tile (scan 46 2 55 7860357219393 15260770291200 = true) := ⟨by decide +kernel⟩
lemma row124 : scan 46 2 55 7860357219393 15260770291200 = true := tile_row124.h

set_option maxHeartbeats 6400000 in
lemma row125 : nextPrime 46 2 2798275977 5330342400 53 = true := by
  unfold nextPrime
  refine next_exp row123 ?_
  refine next_exp row124 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row126 : screen (nextPrime 46 2 2798275977 5330342400) 53 1 = true := by
  exact window_one row125

set_option maxHeartbeats 6400000 in
def tile_row127 : Tile (screen (nextPrime 46 2 2798275977 5330342400) 54 7 = true) := ⟨by decide +kernel⟩
lemma row127 : screen (nextPrime 46 2 2798275977 5330342400) 54 7 = true := tile_row127.h

set_option maxHeartbeats 6400000 in
def tile_row128 : Tile (screen (nextPrime 46 2 2798275977 5330342400) 61 28 = true) := ⟨by decide +kernel⟩
lemma row128 : screen (nextPrime 46 2 2798275977 5330342400) 61 28 = true := tile_row128.h

set_option maxHeartbeats 6400000 in
def tile_row129 : Tile (screen (nextPrime 46 2 2798275977 5330342400) 89 17 = true) := ⟨by decide +kernel⟩
lemma row129 : screen (nextPrime 46 2 2798275977 5330342400) 89 17 = true := tile_row129.h

set_option maxHeartbeats 6400000 in
lemma block119 : slots 46 49 3 [] 2798275977 5330342400 = true := by
  rw [slots]
  exact many_cert (L:=105) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=5) (n:=52) (window_cat (m:=4) (n:=1) row120 row126) (window_cat (m:=7) (n:=45) row127 (window_cat (m:=28) (n:=17) row128 row129)))

set_option maxHeartbeats 6400000 in
lemma block130 : slots 46 49 3 [] 86746555287 165407187600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 46 49 3 [] 2689143213897 5127789388800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 46 49 3 [(31,1,false)] 90266967 166573200 = true := by
  rw [slots]
  refine next_exp block119 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row134 : Tile (screen (nextPrime 46 2 53167243563 101290496000) 49 12 = true) := ⟨by decide +kernel⟩
lemma row134 : screen (nextPrime 46 2 53167243563 101290496000) 49 12 = true := tile_row134.h

set_option maxHeartbeats 6400000 in
def tile_row135 : Tile (screen (nextPrime 46 2 53167243563 101290496000) 61 45 = true) := ⟨by decide +kernel⟩
lemma row135 : screen (nextPrime 46 2 53167243563 101290496000) 61 45 = true := tile_row135.h

set_option maxHeartbeats 6400000 in
lemma block133 : slots 46 49 3 [] 53167243563 101290496000 = true := by
  rw [slots]
  exact many_cert (L:=105) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=45) row134 row135)

set_option maxHeartbeats 6400000 in
lemma block136 : slots 46 49 3 [] 1648184550453 3143170704000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 46 49 3 [(31,1,false)] 1715072373 3165328000 = true := by
  rw [slots]
  refine next_exp block133 ?_
  refine next_exp block136 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block137 : slots 46 49 3 [(31,1,false)] 32586375087 60141669200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block138 : slots 46 49 3 [(31,1,false)] 619141126653 1142692152000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 46 49 3 [(19,1,false),(31,1,false)] 250047 437200 = true := by
  rw [slots]
  refine next_exp block91 ?_
  refine next_exp block118 ?_
  refine next_exp block132 ?_
  refine next_exp block137 ?_
  refine next_exp block138 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row142 : Tile (screen (nextPrime 46 2 1030943781 1959355520) 49 4 = true) := ⟨by decide +kernel⟩
lemma row142 : screen (nextPrime 46 2 1030943781 1959355520) 49 4 = true := tile_row142.h

set_option maxHeartbeats 6400000 in
def tile_row143 : Tile (screen (nextPrime 46 1 54640020393 105805198080) 55 16 = true) := ⟨by decide +kernel⟩
lemma row143 : screen (nextPrime 46 1 54640020393 105805198080) 55 16 = true := tile_row143.h

set_option maxHeartbeats 6400000 in
def tile_row144 : Tile (screen (nextPrime 46 1 54640020393 105805198080) 71 55 = true) := ⟨by decide +kernel⟩
lemma row144 : screen (nextPrime 46 1 54640020393 105805198080) 71 55 = true := tile_row144.h

set_option maxHeartbeats 6400000 in
lemma row145 : scan 46 2 55 54640020393 105805198080 = true := by
  exact many_cert (L:=125) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=55) row143 row144)

set_option maxHeartbeats 6400000 in
def tile_row146 : Tile (scan 46 2 55 2895921080829 5609634853760 = true) := ⟨by decide +kernel⟩
lemma row146 : scan 46 2 55 2895921080829 5609634853760 = true := tile_row146.h

set_option maxHeartbeats 6400000 in
lemma row147 : nextPrime 46 2 1030943781 1959355520 53 = true := by
  unfold nextPrime
  refine next_exp row145 ?_
  refine next_exp row146 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row148 : screen (nextPrime 46 2 1030943781 1959355520) 53 1 = true := by
  exact window_one row147

set_option maxHeartbeats 6400000 in
def tile_row149 : Tile (screen (nextPrime 46 2 1030943781 1959355520) 54 5 = true) := ⟨by decide +kernel⟩
lemma row149 : screen (nextPrime 46 2 1030943781 1959355520) 54 5 = true := tile_row149.h

set_option maxHeartbeats 6400000 in
def tile_row150 : Tile (scan 46 2 61 60825683079 117561331200 = true) := ⟨by decide +kernel⟩
lemma row150 : scan 46 2 61 60825683079 117561331200 = true := tile_row150.h

set_option maxHeartbeats 6400000 in
def tile_row151 : Tile (scan 46 2 61 3588715301661 6938077896320 = true) := ⟨by decide +kernel⟩
lemma row151 : scan 46 2 61 3588715301661 6938077896320 = true := tile_row151.h

set_option maxHeartbeats 6400000 in
lemma row152 : nextPrime 46 2 1030943781 1959355520 59 = true := by
  unfold nextPrime
  refine next_exp row150 ?_
  refine next_exp row151 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row153 : screen (nextPrime 46 2 1030943781 1959355520) 59 1 = true := by
  exact window_one row152

set_option maxHeartbeats 6400000 in
def tile_row154 : Tile (screen (nextPrime 46 2 1030943781 1959355520) 60 7 = true) := ⟨by decide +kernel⟩
lemma row154 : screen (nextPrime 46 2 1030943781 1959355520) 60 7 = true := tile_row154.h

set_option maxHeartbeats 6400000 in
def tile_row155 : Tile (screen (nextPrime 46 2 1030943781 1959355520) 67 16 = true) := ⟨by decide +kernel⟩
lemma row155 : screen (nextPrime 46 2 1030943781 1959355520) 67 16 = true := tile_row155.h

set_option maxHeartbeats 6400000 in
def tile_row156 : Tile (screen (nextPrime 46 2 1030943781 1959355520) 83 18 = true) := ⟨by decide +kernel⟩
lemma row156 : screen (nextPrime 46 2 1030943781 1959355520) 83 18 = true := tile_row156.h

set_option maxHeartbeats 6400000 in
lemma block141 : slots 46 49 3 [] 1030943781 1959355520 = true := by
  rw [slots]
  exact many_cert (L:=100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=42) (window_cat (m:=4) (n:=6) row142 (window_cat (m:=1) (n:=5) row148 row149)) (window_cat (m:=8) (n:=34) (window_cat (m:=1) (n:=7) row153 row154) (window_cat (m:=16) (n:=18) row155 row156)))

set_option maxHeartbeats 6400000 in
def tile_row158 : Tile (screen (nextPrime 46 2 31959257211 60801250980) 49 10 = true) := ⟨by decide +kernel⟩
lemma row158 : screen (nextPrime 46 2 31959257211 60801250980) 49 10 = true := tile_row158.h

set_option maxHeartbeats 6400000 in
def tile_row159 : Tile (screen (nextPrime 46 2 31959257211 60801250980) 59 44 = true) := ⟨by decide +kernel⟩
lemma row159 : screen (nextPrime 46 2 31959257211 60801250980) 59 44 = true := tile_row159.h

set_option maxHeartbeats 6400000 in
lemma block157 : slots 46 49 3 [] 31959257211 60801250980 = true := by
  rw [slots]
  exact many_cert (L:=102) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=44) row158 row159)

set_option maxHeartbeats 6400000 in
lemma block160 : slots 46 49 3 [] 990736973541 1884900010240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block140 : slots 46 49 3 [(31,1,false)] 33256251 61229860 = true := by
  rw [slots]
  refine next_exp block141 ?_
  refine next_exp block157 ?_
  refine next_exp block160 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row163 : Tile (screen (nextPrime 46 2 19587931839 37325722656) 49 10 = true) := ⟨by decide +kernel⟩
lemma row163 : screen (nextPrime 46 2 19587931839 37325722656) 49 10 = true := tile_row163.h

set_option maxHeartbeats 6400000 in
def tile_row164 : Tile (screen (nextPrime 46 2 19587931839 37325722656) 59 8 = true) := ⟨by decide +kernel⟩
lemma row164 : screen (nextPrime 46 2 19587931839 37325722656) 59 8 = true := tile_row164.h

set_option maxHeartbeats 6400000 in
def tile_row165 : Tile (screen (nextPrime 46 2 19587931839 37325722656) 67 39 = true) := ⟨by decide +kernel⟩
lemma row165 : screen (nextPrime 46 2 19587931839 37325722656) 67 39 = true := tile_row165.h

set_option maxHeartbeats 6400000 in
lemma block162 : slots 46 49 3 [] 19587931839 37325722656 = true := by
  rw [slots]
  exact many_cert (L:=105) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=47) row163 (window_cat (m:=8) (n:=39) row164 row165))

set_option maxHeartbeats 6400000 in
lemma block166 : slots 46 49 3 [] 607225887009 1158263831169 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 46 49 3 [(31,1,false)] 631868769 1166428833 = true := by
  rw [slots]
  refine next_exp block162 ?_
  refine next_exp block166 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block167 : slots 46 49 3 [(31,1,false)] 12005506611 22165209320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block168 : slots 46 49 3 [(31,1,false)] 228104625609 421142038573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 46 49 3 [(19,1,false),(31,1,false)] 1750329 3061493 = true := by
  rw [slots]
  refine next_exp block140 ?_
  refine next_exp block161 ?_
  refine next_exp block167 ?_
  refine next_exp block168 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row172 : Tile (screen (nextPrime 46 2 7216606467 13716188160) 49 10 = true) := ⟨by decide +kernel⟩
lemma row172 : screen (nextPrime 46 2 7216606467 13716188160) 49 10 = true := tile_row172.h

set_option maxHeartbeats 6400000 in
def tile_row173 : Tile (screen (nextPrime 46 2 7216606467 13716188160) 59 42 = true) := ⟨by decide +kernel⟩
lemma row173 : screen (nextPrime 46 2 7216606467 13716188160) 59 42 = true := tile_row173.h

set_option maxHeartbeats 6400000 in
lemma block171 : slots 46 49 3 [] 7216606467 13716188160 = true := by
  rw [slots]
  exact many_cert (L:=100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=42) row172 row173)

set_option maxHeartbeats 6400000 in
lemma block174 : slots 46 49 3 [] 223714800477 425630463840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block170 : slots 46 49 3 [(31,1,false)] 232793757 428630880 = true := by
  rw [slots]
  refine next_exp block171 ?_
  refine next_exp block174 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block175 : slots 46 49 3 [(31,1,false)] 4423081383 8165418264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block176 : slots 46 49 3 [(31,1,false)] 84038546277 155164378560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block177 : slots 46 49 3 [(31,1,false)] 1596732379263 2948144624184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block169 : slots 46 49 3 [(19,1,false),(31,1,false)] 12252303 21431544 = true := by
  rw [slots]
  refine next_exp block170 ?_
  refine next_exp block175 ?_
  refine next_exp block176 ?_
  refine next_exp block177 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row181 : Tile (screen (nextPrime 46 2 50516245269 96014016640) 49 18 = true) := ⟨by decide +kernel⟩
lemma row181 : screen (nextPrime 46 2 50516245269 96014016640) 49 18 = true := tile_row181.h

set_option maxHeartbeats 6400000 in
def tile_row182 : Tile (screen (nextPrime 46 2 50516245269 96014016640) 67 34 = true) := ⟨by decide +kernel⟩
lemma row182 : screen (nextPrime 46 2 50516245269 96014016640) 67 34 = true := tile_row182.h

set_option maxHeartbeats 6400000 in
lemma block180 : slots 46 49 3 [] 50516245269 96014016640 = true := by
  rw [slots]
  exact many_cert (L:=100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=34) row181 row182)

set_option maxHeartbeats 6400000 in
lemma block183 : slots 46 49 3 [] 1566003603339 2979434953860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block179 : slots 46 49 3 [(31,1,false)] 1629556299 3000438020 = true := by
  rw [slots]
  refine next_exp block180 ?_
  refine next_exp block183 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block184 : slots 46 49 3 [(31,1,false)] 30961569681 57158344281 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block185 : slots 46 49 3 [(31,1,false)] 588269823939 1086158563240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block178 : slots 46 49 3 [(19,1,false),(31,1,false)] 85766121 150021901 = true := by
  rw [slots]
  refine next_exp block179 ?_
  refine next_exp block184 ?_
  refine next_exp block185 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block186 : slots 46 49 3 [(19,1,false),(31,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block187 : slots 46 49 3 [(19,1,false),(31,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block188 : slots 46 49 3 [(19,1,false),(31,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block189 : slots 46 49 3 [(19,1,false),(31,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block190 : slots 46 49 3 [(19,1,false),(31,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 46 49 3 [(7,1,false),(19,1,false),(31,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block14 ?_
  refine next_exp block90 ?_
  refine next_exp block139 ?_
  refine next_exp block169 ?_
  refine next_exp block178 ?_
  refine next_exp block186 ?_
  refine next_exp block187 ?_
  refine next_exp block188 ?_
  refine next_exp block189 ?_
  refine next_exp block190 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all747 : slots 46 49 3 [(3,6,true),(7,1,false),(19,1,false),(31,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,1,false),(19,1,false),(31,1,false)] 49 5 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 49 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^t1 * (19:ℕ)^t2 * (31:ℕ)^t3
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b4 : X*(49^5) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b4
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all747 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=31) (r:=1) (by decide) tab3 le3 (by simp) b4
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 31 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have cop (x : ℕ) (hx : x.Prime) (kx : 49 ≤ x) : Nat.Coprime X x := by
    exact (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=31) t3 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 3005667) res7 (by decide : 0 < (3005667:ℕ)) (by decide +kernel) (t1-1)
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
  exact remainder (r:=3) (by decide : 20 ≤ 49) (by decide : 0 < 46) (by unfold X; positivity)
    tail sep hl su4 full tab4 hn hw hd

end Part2

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  change (Close [(3,6,true),(7,1,false),(19,1,false),(31,1,false),(41,1,false)] 43 4 ∧
    Close [(3,6,true),(7,1,false),(19,1,false),(31,1,false),(47,1,false)] 49 4 ∧
    Close [(3,6,true),(7,1,false),(19,1,false),(31,1,false),(43,1,false)] 49 4) → Close [(3,6,true),(7,1,false),(19,1,false),(31,1,false)] 33 5
  rintro ⟨h0,h1,h2⟩
  exact (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=4) (D:=[(3,6,true),(7,1,false),(19,1,false),(31,1,false)]) (by decide) Part0.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=4) (D:=[(3,6,true),(7,1,false),(19,1,false),(31,1,false)]) (by decide) h0 (firstCut (p:=43) (r:=4) (D:=[(3,6,true),(7,1,false),(19,1,false),(31,1,false)]) (by decide) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=3) (D:=[(3,6,true),(7,1,false),(19,1,false),(31,1,false),(43,1,false)]) (by decide) Part1.result h2)) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=4) (D:=[(3,6,true),(7,1,false),(19,1,false),(31,1,false)]) (by decide) h1 Part2.result)))))))
