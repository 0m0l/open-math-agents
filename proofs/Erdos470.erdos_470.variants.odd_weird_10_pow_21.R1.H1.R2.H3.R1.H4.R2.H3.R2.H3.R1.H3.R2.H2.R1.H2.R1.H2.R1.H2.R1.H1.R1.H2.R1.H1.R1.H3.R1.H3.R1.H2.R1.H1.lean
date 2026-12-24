import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 37, 61, 75, 105, 107, 111, 175, 183, 185, 259, 305, 321, 427, 525, 535, 555, 749, 777, 915, 925, 1281, 1295, 1525, 1605, 2135, 2247, 2257, 2675, 2775, 3745, 3885, 3959, 4575, 6405, 6475, 6527, 6771, 8025, 10675, 11235, 11285, 11877, 15799, 18725, 19425, 19581, 19795, 27713, 32025, 32635, 33855, 45689, 47397, 56175, 56425, 59385, 78995, 83139, 97905, 98975, 137067, 138565, 163175, 169275, 228445, 236985, 241499, 296925, 394975, 415695, 489525, 685335, 692825, 724497, 1142225, 1184925, 1207495, 1690493, 2078475, 3426675, 3622485, 5071479, 6037475, 8452465, 18112425, 25357395, 42262325]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 126786975 :=
  checked small middle 18 (126786975/2) 42 126786975 (by decide +kernel) (by decide +kernel)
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


lemma res37 : Rep 126786975 37 54 :=
  rep_checked 126786975 37 54 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 39, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 15, 16, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 126786975 61 78 :=
  rep_checked 126786975 61 78 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 63, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 75, 15, 16, 78, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res107 : Rep 126786975 107 124 :=
  rep_checked 126786975 107 124 [1, 3, 5, 7, 15, 21, 25, 35, 37] (fun i => ([0, 1, 109, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 121, 15, 16, 124, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 18 0 126786975 252412416) 109 118 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 18 0 126786975 252412416) 109 118 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 18 0 126786975 252412416) 227 2 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 18 0 126786975 252412416) 227 2 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (nextPrime 18 0 126786975 252412416) 229 10 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (nextPrime 18 0 126786975 252412416) 229 10 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (screen (nextPrime 18 0 126786975 252412416) 239 24 = true) := ⟨by decide +kernel⟩
lemma row10 : screen (nextPrime 18 0 126786975 252412416) 239 24 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (screen (nextPrime 18 0 126786975 252412416) 263 44 = true) := ⟨by decide +kernel⟩
lemma row11 : screen (nextPrime 18 0 126786975 252412416) 263 44 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
def tile_row12 : Tile (screen (nextPrime 18 0 126786975 252412416) 307 94 = true) := ⟨by decide +kernel⟩
lemma row12 : screen (nextPrime 18 0 126786975 252412416) 307 94 = true := tile_row12.h

set_option maxHeartbeats 6400000 in
def tile_row13 : Tile (screen (nextPrime 18 0 126786975 252412416) 401 254 = true) := ⟨by decide +kernel⟩
lemma row13 : screen (nextPrime 18 0 126786975 252412416) 401 254 = true := tile_row13.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 109 1 [] 126786975 252412416 = true := by
  rw [slots]
  exact many_cert (L:=654) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=130) (n:=416) (window_cat (m:=118) (n:=12) row7 (window_cat (m:=2) (n:=10) row8 row9)) (window_cat (m:=68) (n:=348) (window_cat (m:=24) (n:=44) row10 row11) (window_cat (m:=94) (n:=254) row12 row13)))

set_option maxHeartbeats 6400000 in
def tile_row15 : Tile (screen (nextPrime 18 0 13566206325 27010465664) 109 120 = true) := ⟨by decide +kernel⟩
lemma row15 : screen (nextPrime 18 0 13566206325 27010465664) 109 120 = true := tile_row15.h

set_option maxHeartbeats 6400000 in
def tile_row16 : Tile (screen (nextPrime 18 0 13566206325 27010465664) 229 22 = true) := ⟨by decide +kernel⟩
lemma row16 : screen (nextPrime 18 0 13566206325 27010465664) 229 22 = true := tile_row16.h

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 18 0 13566206325 27010465664) 251 80 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 18 0 13566206325 27010465664) 251 80 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 18 0 13566206325 27010465664) 331 337 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 18 0 13566206325 27010465664) 331 337 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
lemma block14 : slots 18 109 1 [] 13566206325 27010465664 = true := by
  rw [slots]
  exact many_cert (L:=667) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=142) (n:=417) (window_cat (m:=120) (n:=22) row15 row16) (window_cat (m:=80) (n:=337) row17 row18))

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (screen (nextPrime 18 0 1451584076775 2890122163200) 109 324 = true) := ⟨by decide +kernel⟩
lemma row20 : screen (nextPrime 18 0 1451584076775 2890122163200) 109 324 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
def tile_row21 : Tile (screen (nextPrime 18 0 1451584076775 2890122163200) 433 235 = true) := ⟨by decide +kernel⟩
lemma row21 : screen (nextPrime 18 0 1451584076775 2890122163200) 433 235 = true := tile_row21.h

set_option maxHeartbeats 6400000 in
lemma block19 : slots 18 109 1 [] 1451584076775 2890122163200 = true := by
  rw [slots]
  exact many_cert (L:=667) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=324) (n:=235) row20 row21)

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 18 109 1 [] 155319496214925 309243073799552 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 18 109 1 [] 155319496214925 309243073799552 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 109 1 [(107,1,false)] 1184925 2337152 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block14 ?_
  refine next_exp block19 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row25 : Tile (screen (nextPrime 18 0 7734005475 15401228544) 109 130 = true) := ⟨by decide +kernel⟩
lemma row25 : screen (nextPrime 18 0 7734005475 15401228544) 109 130 = true := tile_row25.h

set_option maxHeartbeats 6400000 in
def tile_row26 : Tile (screen (nextPrime 18 0 7734005475 15401228544) 239 18 = true) := ⟨by decide +kernel⟩
lemma row26 : screen (nextPrime 18 0 7734005475 15401228544) 239 18 = true := tile_row26.h

set_option maxHeartbeats 6400000 in
def tile_row27 : Tile (screen (nextPrime 18 0 7734005475 15401228544) 257 56 = true) := ⟨by decide +kernel⟩
lemma row27 : screen (nextPrime 18 0 7734005475 15401228544) 257 56 = true := tile_row27.h

set_option maxHeartbeats 6400000 in
def tile_row28 : Tile (screen (nextPrime 18 0 7734005475 15401228544) 313 148 = true) := ⟨by decide +kernel⟩
lemma row28 : screen (nextPrime 18 0 7734005475 15401228544) 313 148 = true := tile_row28.h

set_option maxHeartbeats 6400000 in
def tile_row29 : Tile (screen (nextPrime 18 0 7734005475 15401228544) 461 234 = true) := ⟨by decide +kernel⟩
lemma row29 : screen (nextPrime 18 0 7734005475 15401228544) 461 234 = true := tile_row29.h

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 109 1 [] 7734005475 15401228544 = true := by
  rw [slots]
  exact many_cert (L:=694) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=148) (n:=438) (window_cat (m:=130) (n:=18) row25 row26) (window_cat (m:=56) (n:=382) row27 (window_cat (m:=148) (n:=234) row28 row29)))

set_option maxHeartbeats 6400000 in
def tile_row31 : Tile (screen (nextPrime 18 0 827538585825 1648074058176) 109 288 = true) := ⟨by decide +kernel⟩
lemma row31 : screen (nextPrime 18 0 827538585825 1648074058176) 109 288 = true := tile_row31.h

set_option maxHeartbeats 6400000 in
def tile_row32 : Tile (screen (nextPrime 18 0 827538585825 1648074058176) 397 313 = true) := ⟨by decide +kernel⟩
lemma row32 : screen (nextPrime 18 0 827538585825 1648074058176) 397 313 = true := tile_row32.h

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 109 1 [] 827538585825 1648074058176 = true := by
  rw [slots]
  exact many_cert (L:=709) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=288) (n:=313) row31 row32)

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 18 109 1 [] 88546628683275 176344066828800 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 18 109 1 [] 88546628683275 176344066828800 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 109 1 [(107,1,false)] 72280425 142603968 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block30 ?_
  refine next_exp block33 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row36 : Tile (screen (nextPrime 18 0 471774333975 939479012352) 109 238 = true) := ⟨by decide +kernel⟩
lemma row36 : screen (nextPrime 18 0 471774333975 939479012352) 109 238 = true := tile_row36.h

set_option maxHeartbeats 6400000 in
def tile_row37 : Tile (screen (nextPrime 18 0 471774333975 939479012352) 347 349 = true) := ⟨by decide +kernel⟩
lemma row37 : screen (nextPrime 18 0 471774333975 939479012352) 347 349 = true := tile_row37.h

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 109 1 [] 471774333975 939479012352 = true := by
  rw [slots]
  exact many_cert (L:=695) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=238) (n:=349) row36 row37)

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 18 109 1 [] 50479853735325 100532953201408 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 18 109 1 [] 50479853735325 100532953201408 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 109 1 [(107,1,false)] 4409105925 8698879744 = true := by
  rw [slots]
  refine next_exp block35 ?_
  refine next_exp block38 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 18 109 1 [(107,1,false)] 268955461425 530631702080 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 18 109 1 [(107,1,false)] 268955461425 530631702080 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 18 109 1 [(107,1,false)] 16406283146925 32368533864576 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 18 109 1 [(107,1,false)] 16406283146925 32368533864576 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 109 1 [(61,1,false),(107,1,false)] 19425 37696 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block23 ?_
  refine next_exp block34 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row44 : Tile (screen (nextPrime 18 0 4691118075 9345901824) 109 162 = true) := ⟨by decide +kernel⟩
lemma row44 : screen (nextPrime 18 0 4691118075 9345901824) 109 162 = true := tile_row44.h

set_option maxHeartbeats 6400000 in
def tile_row45 : Tile (screen (nextPrime 18 0 4691118075 9345901824) 271 22 = true) := ⟨by decide +kernel⟩
lemma row45 : screen (nextPrime 18 0 4691118075 9345901824) 271 22 = true := tile_row45.h

set_option maxHeartbeats 6400000 in
def tile_row46 : Tile (screen (nextPrime 18 0 4691118075 9345901824) 293 66 = true) := ⟨by decide +kernel⟩
lemma row46 : screen (nextPrime 18 0 4691118075 9345901824) 293 66 = true := tile_row46.h

set_option maxHeartbeats 6400000 in
def tile_row47 : Tile (screen (nextPrime 18 0 4691118075 9345901824) 359 108 = true) := ⟨by decide +kernel⟩
lemma row47 : screen (nextPrime 18 0 4691118075 9345901824) 359 108 = true := tile_row47.h

set_option maxHeartbeats 6400000 in
def tile_row48 : Tile (screen (nextPrime 18 0 4691118075 9345901824) 467 308 = true) := ⟨by decide +kernel⟩
lemma row48 : screen (nextPrime 18 0 4691118075 9345901824) 467 308 = true := tile_row48.h

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 109 1 [] 4691118075 9345901824 = true := by
  rw [slots]
  exact many_cert (L:=774) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=184) (n:=482) (window_cat (m:=162) (n:=22) row44 row45) (window_cat (m:=66) (n:=416) row46 (window_cat (m:=108) (n:=308) row47 row48)))

set_option maxHeartbeats 6400000 in
def tile_row50 : Tile (screen (nextPrime 18 0 501949634025 1000098031296) 109 270 = true) := ⟨by decide +kernel⟩
lemma row50 : screen (nextPrime 18 0 501949634025 1000098031296) 109 270 = true := tile_row50.h

set_option maxHeartbeats 6400000 in
def tile_row51 : Tile (screen (nextPrime 18 0 501949634025 1000098031296) 379 414 = true) := ⟨by decide +kernel⟩
lemma row51 : screen (nextPrime 18 0 501949634025 1000098031296) 379 414 = true := tile_row51.h

set_option maxHeartbeats 6400000 in
lemma block49 : slots 18 109 1 [] 501949634025 1000098031296 = true := by
  rw [slots]
  exact many_cert (L:=792) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=270) (n:=414) row50 row51)

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 18 109 1 [] 53708610840675 107010575884800 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 18 109 1 [] 53708610840675 107010575884800 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
lemma block42 : slots 18 109 1 [(107,1,false)] 43842225 86536128 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block49 ?_
  refine next_exp block52 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row55 : Tile (screen (nextPrime 18 0 286158202575 570250751616) 109 250 = true) := ⟨by decide +kernel⟩
lemma row55 : screen (nextPrime 18 0 286158202575 570250751616) 109 250 = true := tile_row55.h

set_option maxHeartbeats 6400000 in
def tile_row56 : Tile (screen (nextPrime 18 0 286158202575 570250751616) 359 248 = true) := ⟨by decide +kernel⟩
lemma row56 : screen (nextPrime 18 0 286158202575 570250751616) 359 248 = true := tile_row56.h

set_option maxHeartbeats 6400000 in
def tile_row57 : Tile (screen (nextPrime 18 0 286158202575 570250751616) 607 225 = true) := ⟨by decide +kernel⟩
lemma row57 : screen (nextPrime 18 0 286158202575 570250751616) 607 225 = true := tile_row57.h

set_option maxHeartbeats 6400000 in
lemma block54 : slots 18 109 1 [] 286158202575 570250751616 = true := by
  rw [slots]
  exact many_cert (L:=831) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=250) (n:=473) row55 (window_cat (m:=248) (n:=225) row56 row57))

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 18 109 1 [] 30618927675525 61022110522464 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 18 109 1 [] 30618927675525 61022110522464 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
lemma block53 : slots 18 109 1 [(107,1,false)] 2674375725 5280099552 = true := by
  rw [slots]
  refine next_exp block54 ?_
  refine next_exp block58 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 18 109 1 [(107,1,false)] 163136919225 322087468416 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 18 109 1 [(107,1,false)] 163136919225 322087468416 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 18 109 1 [(107,1,false)] 9951352072725 19647336969120 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 18 109 1 [(107,1,false)] 9951352072725 19647336969120 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 18 109 1 [(107,1,false)] 607032476436225 1198487556512064 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 18 109 1 [(107,1,false)] 607032476436225 1198487556512064 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
lemma block41 : slots 18 109 1 [(61,1,false),(107,1,false)] 718725 1395744 = true := by
  rw [slots]
  refine next_exp block42 ?_
  refine next_exp block53 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row65 : Tile (screen (nextPrime 18 0 173571368775 345805009920) 109 208 = true) := ⟨by decide +kernel⟩
lemma row65 : screen (nextPrime 18 0 173571368775 345805009920) 109 208 = true := tile_row65.h

set_option maxHeartbeats 6400000 in
def tile_row66 : Tile (screen (nextPrime 18 0 173571368775 345805009920) 317 252 = true) := ⟨by decide +kernel⟩
lemma row66 : screen (nextPrime 18 0 173571368775 345805009920) 317 252 = true := tile_row66.h

set_option maxHeartbeats 6400000 in
def tile_row67 : Tile (screen (nextPrime 18 0 173571368775 345805009920) 569 210 = true) := ⟨by decide +kernel⟩
lemma row67 : screen (nextPrime 18 0 173571368775 345805009920) 569 210 = true := tile_row67.h

set_option maxHeartbeats 6400000 in
lemma block64 : slots 18 109 1 [] 173571368775 345805009920 = true := by
  rw [slots]
  exact many_cert (L:=778) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=208) (n:=462) row65 (window_cat (m:=252) (n:=210) row66 row67))

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 18 109 1 [] 18572136458925 37004337959680 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 18 109 1 [] 18572136458925 37004337959680 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
lemma block63 : slots 18 109 1 [(107,1,false)] 1622162325 3201898240 = true := by
  rw [slots]
  refine next_exp block64 ?_
  refine next_exp block68 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 18 109 1 [(107,1,false)] 98951901825 195367436160 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 18 109 1 [(107,1,false)] 98951901825 195367436160 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 18 109 1 [(107,1,false)] 6036066011325 11917465249280 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 18 109 1 [(107,1,false)] 6036066011325 11917465249280 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 18 109 1 [(107,1,false)] 368200026690825 726965431849600 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 18 109 1 [(107,1,false)] 368200026690825 726965431849600 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
lemma block62 : slots 18 109 1 [(61,1,false),(107,1,false)] 26592825 51643520 = true := by
  rw [slots]
  refine next_exp block63 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 18 109 1 [(61,1,false),(107,1,false)] 983934525 1910811232 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 18 109 1 [(61,1,false),(107,1,false)] 983934525 1910811232 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 18 109 1 [(61,1,false),(107,1,false)] 36405577425 70700016576 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 18 109 1 [(61,1,false),(107,1,false)] 36405577425 70700016576 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 18 109 1 [(61,1,false),(107,1,false)] 1347006364725 2615900614304 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 18 109 1 [(61,1,false),(107,1,false)] 1347006364725 2615900614304 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 18 109 1 [(61,1,false),(107,1,false)] 49839235494825 96788322730240 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 18 109 1 [(61,1,false),(107,1,false)] 49839235494825 96788322730240 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 109 1 [(37,1,false),(61,1,false),(107,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block41 ?_
  refine next_exp block62 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 109 1 [(7,1,true),(37,1,false),(61,1,false),(107,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 109 1 [(5,2,true),(7,1,true),(37,1,false),(61,1,false),(107,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all490 : slots 18 109 1 [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(107,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(107,1,false)] 109 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 109 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (37:ℕ)^t3 * (61:ℕ)^t4 * (107:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(109^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (107:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all490 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=107) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 107 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=61) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 109 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega))).mul_left (cp (p:=107) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 37) (dvd_refl 126786975) res37 (by decide : 0 < (126786975:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 107) dm4 res107 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 37 1 t3 le3,factor 61 1 t4 le4,factor 107 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 109) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part0

namespace Part1

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 37, 61, 75, 105, 109, 111, 175, 183, 185, 259, 305, 327, 427, 525, 545, 555, 763, 777, 915, 925, 1281, 1295, 1525, 1635, 2135, 2257, 2289, 2725, 2775, 3815, 3885, 4033, 4575, 6405, 6475, 6649, 6771, 8175, 10675, 11285, 11445, 12099, 15799, 19075, 19425, 19947, 20165, 28231, 32025, 33245, 33855, 46543, 47397, 56425, 57225, 60495, 78995, 84693, 99735, 100825, 139629, 141155, 166225, 169275, 232715, 236985, 246013, 302475, 394975, 423465, 498675, 698145, 705775, 738039, 1163575, 1184925, 1230065, 1722091, 2117325, 3490725, 3690195, 5166273, 6150325, 8610455, 18450975, 25831365, 43052275]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 129156825 :=
  checked small middle 18 (129156825/2) 42 129156825 (by decide +kernel) (by decide +kernel)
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


lemma res37 : Rep 129156825 37 54 :=
  rep_checked 129156825 37 54 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 39, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 15, 16, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 129156825 61 78 :=
  rep_checked 129156825 61 78 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 63, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 75, 15, 16, 78, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res109 : Rep 129156825 109 126 :=
  rep_checked 129156825 109 126 [1, 3, 5, 7, 15, 21, 25, 35, 37] (fun i => ([0, 1, 111, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 123, 15, 16, 126, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 18 0 129156825 257086720) 111 100 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 18 0 129156825 257086720) 111 100 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (checkP 18 27252090075 54502384640) 213 30600 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (checkP 18 27252090075 54502384640) 213 30600 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (checkP 18 27252090075 54502384640) 30813 29898 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (checkP 18 27252090075 54502384640) 30813 29898 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
lemma row10 : scan 18 0 213 27252090075 54502384640 = true := by
  exact pair_cert (L:=60710) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=29898) row8 row9)

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (scan 18 0 213 5750191005825 11500260245760 = true) := ⟨by decide +kernel⟩
lemma row11 : scan 18 0 213 5750191005825 11500260245760 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
def tile_row12 : Tile (scan 18 0 213 1213290302229075 2426555168942080 = true) := ⟨by decide +kernel⟩
lemma row12 : scan 18 0 213 1213290302229075 2426555168942080 = true := tile_row12.h

set_option maxHeartbeats 6400000 in
lemma row13 : nextPrime 18 0 129156825 257086720 211 = true := by
  unfold nextPrime
  refine next_exp row10 ?_
  refine next_exp row11 ?_
  refine next_exp row12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row14 : screen (nextPrime 18 0 129156825 257086720) 211 1 = true := by
  exact window_one row13

set_option maxHeartbeats 6400000 in
def tile_row15 : Tile (screen (nextPrime 18 0 129156825 257086720) 212 17 = true) := ⟨by decide +kernel⟩
lemma row15 : screen (nextPrime 18 0 129156825 257086720) 212 17 = true := tile_row15.h

set_option maxHeartbeats 6400000 in
def tile_row16 : Tile (screen (nextPrime 18 0 129156825 257086720) 229 12 = true) := ⟨by decide +kernel⟩
lemma row16 : screen (nextPrime 18 0 129156825 257086720) 229 12 = true := tile_row16.h

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 18 0 129156825 257086720) 241 36 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 18 0 129156825 257086720) 241 36 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 18 0 129156825 257086720) 277 82 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 18 0 129156825 257086720) 277 82 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
def tile_row19 : Tile (screen (nextPrime 18 0 129156825 257086720) 359 273 = true) := ⟨by decide +kernel⟩
lemma row19 : screen (nextPrime 18 0 129156825 257086720) 359 273 = true := tile_row19.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 111 1 [] 129156825 257086720 = true := by
  rw [slots]
  exact many_cert (L:=631) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=118) (n:=403) (window_cat (m:=100) (n:=18) row7 (window_cat (m:=1) (n:=17) row14 row15)) (window_cat (m:=48) (n:=355) (window_cat (m:=12) (n:=36) row16 row17) (window_cat (m:=82) (n:=273) row18 row19)))

set_option maxHeartbeats 6400000 in
def tile_row21 : Tile (screen (nextPrime 18 0 14078093925 28024789632) 111 130 = true) := ⟨by decide +kernel⟩
lemma row21 : screen (nextPrime 18 0 14078093925 28024789632) 111 130 = true := tile_row21.h

set_option maxHeartbeats 6400000 in
def tile_row22 : Tile (screen (nextPrime 18 0 14078093925 28024789632) 241 96 = true) := ⟨by decide +kernel⟩
lemma row22 : screen (nextPrime 18 0 14078093925 28024789632) 241 96 = true := tile_row22.h

set_option maxHeartbeats 6400000 in
def tile_row23 : Tile (screen (nextPrime 18 0 14078093925 28024789632) 337 306 = true) := ⟨by decide +kernel⟩
lemma row23 : screen (nextPrime 18 0 14078093925 28024789632) 337 306 = true := tile_row23.h

set_option maxHeartbeats 6400000 in
lemma block20 : slots 18 111 1 [] 14078093925 28024789632 = true := by
  rw [slots]
  exact many_cert (L:=642) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=130) (n:=402) row21 (window_cat (m:=96) (n:=306) row22 row23))

set_option maxHeartbeats 6400000 in
def tile_row25 : Tile (screen (nextPrime 18 0 1534512237825 3054704407040) 111 356 = true) := ⟨by decide +kernel⟩
lemma row25 : screen (nextPrime 18 0 1534512237825 3054704407040) 111 356 = true := tile_row25.h

set_option maxHeartbeats 6400000 in
def tile_row26 : Tile (screen (nextPrime 18 0 1534512237825 3054704407040) 467 176 = true) := ⟨by decide +kernel⟩
lemma row26 : screen (nextPrime 18 0 1534512237825 3054704407040) 467 176 = true := tile_row26.h

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 111 1 [] 1534512237825 3054704407040 = true := by
  rw [slots]
  exact many_cert (L:=642) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=356) (n:=176) row25 row26)

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 18 111 1 [] 167261833922925 332962782704512 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 18 111 1 [] 167261833922925 332962782704512 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 111 1 [(109,1,false)] 1184925 2337152 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block20 ?_
  refine next_exp block24 ?_
  refine next_exp block27 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row30 : Tile (screen (nextPrime 18 0 7878566325 15686436480) 111 116 = true) := ⟨by decide +kernel⟩
lemma row30 : screen (nextPrime 18 0 7878566325 15686436480) 111 116 = true := tile_row30.h

set_option maxHeartbeats 6400000 in
def tile_row31 : Tile (screen (nextPrime 18 0 7878566325 15686436480) 227 6 = true) := ⟨by decide +kernel⟩
lemma row31 : screen (nextPrime 18 0 7878566325 15686436480) 227 6 = true := tile_row31.h

set_option maxHeartbeats 6400000 in
def tile_row32 : Tile (screen (nextPrime 18 0 7878566325 15686436480) 233 30 = true) := ⟨by decide +kernel⟩
lemma row32 : screen (nextPrime 18 0 7878566325 15686436480) 233 30 = true := tile_row32.h

set_option maxHeartbeats 6400000 in
def tile_row33 : Tile (screen (nextPrime 18 0 7878566325 15686436480) 263 84 = true) := ⟨by decide +kernel⟩
lemma row33 : screen (nextPrime 18 0 7878566325 15686436480) 263 84 = true := tile_row33.h

set_option maxHeartbeats 6400000 in
def tile_row34 : Tile (screen (nextPrime 18 0 7878566325 15686436480) 347 294 = true) := ⟨by decide +kernel⟩
lemma row34 : screen (nextPrime 18 0 7878566325 15686436480) 347 294 = true := tile_row34.h

set_option maxHeartbeats 6400000 in
def tile_row35 : Tile (screen (nextPrime 18 0 7878566325 15686436480) 641 28 = true) := ⟨by decide +kernel⟩
lemma row35 : screen (nextPrime 18 0 7878566325 15686436480) 641 28 = true := tile_row35.h

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 111 1 [] 7878566325 15686436480 = true := by
  rw [slots]
  exact many_cert (L:=668) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=152) (n:=406) (window_cat (m:=116) (n:=36) row30 (window_cat (m:=6) (n:=30) row31 row32)) (window_cat (m:=84) (n:=322) row33 (window_cat (m:=294) (n:=28) row34 row35)))

set_option maxHeartbeats 6400000 in
def tile_row37 : Tile (screen (nextPrime 18 0 858763729425 1709964180288) 111 262 = true) := ⟨by decide +kernel⟩
lemma row37 : screen (nextPrime 18 0 858763729425 1709964180288) 111 262 = true := tile_row37.h

set_option maxHeartbeats 6400000 in
def tile_row38 : Tile (screen (nextPrime 18 0 858763729425 1709964180288) 373 309 = true) := ⟨by decide +kernel⟩
lemma row38 : screen (nextPrime 18 0 858763729425 1709964180288) 373 309 = true := tile_row38.h

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 111 1 [] 858763729425 1709964180288 = true := by
  rw [slots]
  exact many_cert (L:=681) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=262) (n:=309) row37 row38)

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 18 111 1 [] 93605246507325 186386238255360 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 18 111 1 [] 93605246507325 186386238255360 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
lemma block28 : slots 18 111 1 [(109,1,false)] 72280425 142603968 = true := by
  rw [slots]
  refine next_exp block29 ?_
  refine next_exp block36 ?_
  refine next_exp block39 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row42 : Tile (screen (nextPrime 18 0 480592545825 956876771840) 111 200 = true) := ⟨by decide +kernel⟩
lemma row42 : screen (nextPrime 18 0 480592545825 956876771840) 111 200 = true := tile_row42.h

set_option maxHeartbeats 6400000 in
def tile_row43 : Tile (screen (nextPrime 18 0 480592545825 956876771840) 311 359 = true) := ⟨by decide +kernel⟩
lemma row43 : screen (nextPrime 18 0 480592545825 956876771840) 311 359 = true := tile_row43.h

set_option maxHeartbeats 6400000 in
lemma block41 : slots 18 111 1 [] 480592545825 956876771840 = true := by
  rw [slots]
  exact many_cert (L:=669) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=200) (n:=359) row42 row43)

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 18 111 1 [] 52384587494925 104308267010304 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 18 111 1 [] 52384587494925 104308267010304 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 111 1 [(109,1,false)] 4409105925 8698879744 = true := by
  rw [slots]
  refine next_exp block41 ?_
  refine next_exp block44 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 18 111 1 [(109,1,false)] 268955461425 530631702080 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 18 111 1 [(109,1,false)] 268955461425 530631702080 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 18 111 1 [(109,1,false)] 16406283146925 32368533864576 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 18 111 1 [(109,1,false)] 16406283146925 32368533864576 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 111 1 [(61,1,false),(109,1,false)] 19425 37696 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block28 ?_
  refine next_exp block40 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row50 : Tile (screen (nextPrime 18 0 4778802525 9518974080) 111 146 = true) := ⟨by decide +kernel⟩
lemma row50 : screen (nextPrime 18 0 4778802525 9518974080) 111 146 = true := tile_row50.h

set_option maxHeartbeats 6400000 in
def tile_row51 : Tile (screen (nextPrime 18 0 4778802525 9518974080) 257 20 = true) := ⟨by decide +kernel⟩
lemma row51 : screen (nextPrime 18 0 4778802525 9518974080) 257 20 = true := tile_row51.h

set_option maxHeartbeats 6400000 in
def tile_row52 : Tile (screen (nextPrime 18 0 4778802525 9518974080) 277 60 = true) := ⟨by decide +kernel⟩
lemma row52 : screen (nextPrime 18 0 4778802525 9518974080) 277 60 = true := tile_row52.h

set_option maxHeartbeats 6400000 in
def tile_row53 : Tile (screen (nextPrime 18 0 4778802525 9518974080) 337 106 = true) := ⟨by decide +kernel⟩
lemma row53 : screen (nextPrime 18 0 4778802525 9518974080) 337 106 = true := tile_row53.h

set_option maxHeartbeats 6400000 in
def tile_row54 : Tile (screen (nextPrime 18 0 4778802525 9518974080) 443 300 = true) := ⟨by decide +kernel⟩
lemma row54 : screen (nextPrime 18 0 4778802525 9518974080) 443 300 = true := tile_row54.h

set_option maxHeartbeats 6400000 in
lemma block49 : slots 18 111 1 [] 4778802525 9518974080 = true := by
  rw [slots]
  exact many_cert (L:=742) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=166) (n:=466) (window_cat (m:=146) (n:=20) row50 row51) (window_cat (m:=60) (n:=406) row52 (window_cat (m:=106) (n:=300) row53 row54)))

set_option maxHeartbeats 6400000 in
def tile_row56 : Tile (screen (nextPrime 18 0 520889475225 1037654710848) 111 262 = true) := ⟨by decide +kernel⟩
lemma row56 : screen (nextPrime 18 0 520889475225 1037654710848) 111 262 = true := tile_row56.h

set_option maxHeartbeats 6400000 in
def tile_row57 : Tile (screen (nextPrime 18 0 520889475225 1037654710848) 373 385 = true) := ⟨by decide +kernel⟩
lemma row57 : screen (nextPrime 18 0 520889475225 1037654710848) 373 385 = true := tile_row57.h

set_option maxHeartbeats 6400000 in
lemma block55 : slots 18 111 1 [] 520889475225 1037654710848 = true := by
  rw [slots]
  exact many_cert (L:=757) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=262) (n:=385) row56 row57)

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 18 111 1 [] 56776952799525 113104450018560 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 18 111 1 [] 56776952799525 113104450018560 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 111 1 [(109,1,false)] 43842225 86536128 = true := by
  rw [slots]
  refine next_exp block49 ?_
  refine next_exp block55 ?_
  refine next_exp block58 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row61 : Tile (screen (nextPrime 18 0 291506954025 580810950720) 111 238 = true) := ⟨by decide +kernel⟩
lemma row61 : screen (nextPrime 18 0 291506954025 580810950720) 111 238 = true := tile_row61.h

set_option maxHeartbeats 6400000 in
def tile_row62 : Tile (screen (nextPrime 18 0 291506954025 580810950720) 349 310 = true) := ⟨by decide +kernel⟩
lemma row62 : screen (nextPrime 18 0 291506954025 580810950720) 349 310 = true := tile_row62.h

set_option maxHeartbeats 6400000 in
def tile_row63 : Tile (screen (nextPrime 18 0 291506954025 580810950720) 659 135 = true) := ⟨by decide +kernel⟩
lemma row63 : screen (nextPrime 18 0 291506954025 580810950720) 659 135 = true := tile_row63.h

set_option maxHeartbeats 6400000 in
lemma block60 : slots 18 111 1 [] 291506954025 580810950720 = true := by
  rw [slots]
  exact many_cert (L:=793) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=238) (n:=445) row61 (window_cat (m:=310) (n:=135) row62 row63))

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 18 111 1 [] 31774257988725 63313673728032 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 18 111 1 [] 31774257988725 63313673728032 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
lemma block59 : slots 18 111 1 [(109,1,false)] 2674375725 5280099552 = true := by
  rw [slots]
  refine next_exp block60 ?_
  refine next_exp block64 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 18 111 1 [(109,1,false)] 163136919225 322087468416 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 18 111 1 [(109,1,false)] 163136919225 322087468416 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 18 111 1 [(109,1,false)] 9951352072725 19647336969120 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 18 111 1 [(109,1,false)] 9951352072725 19647336969120 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 18 111 1 [(109,1,false)] 607032476436225 1198487556512064 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 18 111 1 [(109,1,false)] 607032476436225 1198487556512064 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
lemma block47 : slots 18 111 1 [(61,1,false),(109,1,false)] 718725 1395744 = true := by
  rw [slots]
  refine next_exp block48 ?_
  refine next_exp block59 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row71 : Tile (screen (nextPrime 18 0 176815693425 352208806400) 111 196 = true) := ⟨by decide +kernel⟩
lemma row71 : screen (nextPrime 18 0 176815693425 352208806400) 111 196 = true := tile_row71.h

set_option maxHeartbeats 6400000 in
def tile_row72 : Tile (screen (nextPrime 18 0 176815693425 352208806400) 307 256 = true) := ⟨by decide +kernel⟩
lemma row72 : screen (nextPrime 18 0 176815693425 352208806400) 307 256 = true := tile_row72.h

set_option maxHeartbeats 6400000 in
def tile_row73 : Tile (screen (nextPrime 18 0 176815693425 352208806400) 563 183 = true) := ⟨by decide +kernel⟩
lemma row73 : screen (nextPrime 18 0 176815693425 352208806400) 563 183 = true := tile_row73.h

set_option maxHeartbeats 6400000 in
lemma block70 : slots 18 111 1 [] 176815693425 352208806400 = true := by
  rw [slots]
  exact many_cert (L:=745) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=196) (n:=439) row71 (window_cat (m:=256) (n:=183) row72 row73))

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 18 111 1 [] 19272910583325 38393961795840 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 18 111 1 [] 19272910583325 38393961795840 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
lemma block69 : slots 18 111 1 [(109,1,false)] 1622162325 3201898240 = true := by
  rw [slots]
  refine next_exp block70 ?_
  refine next_exp block74 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 18 111 1 [(109,1,false)] 98951901825 195367436160 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 18 111 1 [(109,1,false)] 98951901825 195367436160 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 18 111 1 [(109,1,false)] 6036066011325 11917465249280 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 18 111 1 [(109,1,false)] 6036066011325 11917465249280 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 18 111 1 [(109,1,false)] 368200026690825 726965431849600 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 18 111 1 [(109,1,false)] 368200026690825 726965431849600 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
lemma block68 : slots 18 111 1 [(61,1,false),(109,1,false)] 26592825 51643520 = true := by
  rw [slots]
  refine next_exp block69 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 18 111 1 [(61,1,false),(109,1,false)] 983934525 1910811232 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 18 111 1 [(61,1,false),(109,1,false)] 983934525 1910811232 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
def tile_block79 : Tile (slots 18 111 1 [(61,1,false),(109,1,false)] 36405577425 70700016576 = true) := ⟨by decide +kernel⟩
lemma block79 : slots 18 111 1 [(61,1,false),(109,1,false)] 36405577425 70700016576 = true := tile_block79.h

set_option maxHeartbeats 6400000 in
def tile_block80 : Tile (slots 18 111 1 [(61,1,false),(109,1,false)] 1347006364725 2615900614304 = true) := ⟨by decide +kernel⟩
lemma block80 : slots 18 111 1 [(61,1,false),(109,1,false)] 1347006364725 2615900614304 = true := tile_block80.h

set_option maxHeartbeats 6400000 in
def tile_block81 : Tile (slots 18 111 1 [(61,1,false),(109,1,false)] 49839235494825 96788322730240 = true) := ⟨by decide +kernel⟩
lemma block81 : slots 18 111 1 [(61,1,false),(109,1,false)] 49839235494825 96788322730240 = true := tile_block81.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 111 1 [(37,1,false),(61,1,false),(109,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block47 ?_
  refine next_exp block68 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 111 1 [(7,1,true),(37,1,false),(61,1,false),(109,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 111 1 [(5,2,true),(7,1,true),(37,1,false),(61,1,false),(109,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all490 : slots 18 111 1 [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(109,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(109,1,false)] 111 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 111 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (37:ℕ)^t3 * (61:ℕ)^t4 * (109:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(111^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (109:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all490 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=109) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 109 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=61) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 111 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega))).mul_left (cp (p:=109) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 37) (dvd_refl 129156825) res37 (by decide : 0 < (129156825:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 109) dm4 res109 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 37 1 t3 le3,factor 61 1 t4 le4,factor 109 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 111) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part1

namespace Part2

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 37, 61, 75, 105, 111, 113, 175, 183, 185, 259, 305, 339, 427, 525, 555, 565, 777, 791, 915, 925, 1281, 1295, 1525, 1695, 2135, 2257, 2373, 2775, 2825, 3885, 3955, 4181, 4575, 6405, 6475, 6771, 6893, 8475, 10675, 11285, 11865, 12543, 15799, 19425, 19775, 20679, 20905, 29267, 32025, 33855, 34465, 47397, 48251, 56425, 59325, 62715, 78995, 87801, 103395, 104525, 144753, 146335, 169275, 172325, 236985, 241255, 255041, 313575, 394975, 439005, 516975, 723765, 731675, 765123, 1184925, 1206275, 1275205, 1785287, 2195025, 3618825, 3825615, 5355861, 6376025, 8926435, 19128075, 26779305, 44632175]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 133896525 :=
  checked small middle 18 (133896525/2) 42 133896525 (by decide +kernel) (by decide +kernel)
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


lemma res37 : Rep 133896525 37 54 :=
  rep_checked 133896525 37 54 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 39, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 15, 16, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 133896525 61 78 :=
  rep_checked 133896525 61 78 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 63, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 75, 15, 16, 78, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res113 : Rep 133896525 113 130 :=
  rep_checked 133896525 113 130 [1, 3, 5, 7, 15, 21, 25, 35, 37] (fun i => ([0, 1, 115, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 127, 15, 16, 130, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 18 0 133896525 266435328) 115 82 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 18 0 133896525 266435328) 115 82 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (checkP 18 26377615425 52754194944) 199 30600 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (checkP 18 26377615425 52754194944) 199 30600 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (checkP 18 26377615425 52754194944) 30799 30600 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (checkP 18 26377615425 52754194944) 30799 30600 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (screen (checkP 18 26377615425 52754194944) 61399 30600 = true) := ⟨by decide +kernel⟩
lemma row10 : screen (checkP 18 26377615425 52754194944) 61399 30600 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (screen (checkP 18 26377615425 52754194944) 91999 9854 = true) := ⟨by decide +kernel⟩
lemma row11 : screen (checkP 18 26377615425 52754194944) 91999 9854 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
lemma row12 : scan 18 0 199 26377615425 52754194944 = true := by
  exact pair_cert (L:=101852) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=61200) (n:=40454) (window_cat (m:=30600) (n:=30600) row8 row9) (window_cat (m:=30600) (n:=9854) row10 row11))

set_option maxHeartbeats 6400000 in
def tile_row13 : Tile (scan 18 0 199 5196390238725 10392842839296 = true) := ⟨by decide +kernel⟩
lemma row13 : scan 18 0 199 5196390238725 10392842839296 = true := tile_row13.h

set_option maxHeartbeats 6400000 in
def tile_row14 : Tile (scan 18 0 199 1023688877028825 2047390305776640 = true) := ⟨by decide +kernel⟩
lemma row14 : scan 18 0 199 1023688877028825 2047390305776640 = true := tile_row14.h

set_option maxHeartbeats 6400000 in
lemma row15 : nextPrime 18 0 133896525 266435328 197 = true := by
  unfold nextPrime
  refine next_exp row12 ?_
  refine next_exp row13 ?_
  refine next_exp row14 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row16 : screen (nextPrime 18 0 133896525 266435328) 197 1 = true := by
  exact window_one row15

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 18 0 133896525 266435328) 198 1 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 18 0 133896525 266435328) 198 1 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (scan 18 0 201 26645408475 53287065600 = true) := ⟨by decide +kernel⟩
lemma row18 : scan 18 0 201 26645408475 53287065600 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
def tile_row19 : Tile (scan 18 0 201 5302436286525 10604392489728 = true) := ⟨by decide +kernel⟩
lemma row19 : scan 18 0 201 5302436286525 10604392489728 = true := tile_row19.h

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (scan 18 0 201 1055184821018475 2110274371891200 = true) := ⟨by decide +kernel⟩
lemma row20 : scan 18 0 201 1055184821018475 2110274371891200 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
lemma row21 : nextPrime 18 0 133896525 266435328 199 = true := by
  unfold nextPrime
  refine next_exp row18 ?_
  refine next_exp row19 ?_
  refine next_exp row20 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row22 : screen (nextPrime 18 0 133896525 266435328) 199 1 = true := by
  exact window_one row21

set_option maxHeartbeats 6400000 in
def tile_row23 : Tile (screen (nextPrime 18 0 133896525 266435328) 200 33 = true) := ⟨by decide +kernel⟩
lemma row23 : screen (nextPrime 18 0 133896525 266435328) 200 33 = true := tile_row23.h

set_option maxHeartbeats 6400000 in
def tile_row24 : Tile (screen (nextPrime 18 0 133896525 266435328) 233 44 = true) := ⟨by decide +kernel⟩
lemma row24 : screen (nextPrime 18 0 133896525 266435328) 233 44 = true := tile_row24.h

set_option maxHeartbeats 6400000 in
def tile_row25 : Tile (screen (nextPrime 18 0 133896525 266435328) 277 124 = true) := ⟨by decide +kernel⟩
lemma row25 : screen (nextPrime 18 0 133896525 266435328) 277 124 = true := tile_row25.h

set_option maxHeartbeats 6400000 in
def tile_row26 : Tile (screen (nextPrime 18 0 133896525 266435328) 401 191 = true) := ⟨by decide +kernel⟩
lemma row26 : screen (nextPrime 18 0 133896525 266435328) 401 191 = true := tile_row26.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 115 1 [] 133896525 266435328 = true := by
  rw [slots]
  exact many_cert (L:=591) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=85) (n:=392) (window_cat (m:=83) (n:=2) (window_cat (m:=82) (n:=1) row7 row16) (window_cat (m:=1) (n:=1) row17 row22)) (window_cat (m:=77) (n:=315) (window_cat (m:=33) (n:=44) row23 row24) (window_cat (m:=124) (n:=191) row25 row26)))

set_option maxHeartbeats 6400000 in
def tile_row28 : Tile (screen (nextPrime 18 0 15130307325 30109529216) 115 148 = true) := ⟨by decide +kernel⟩
lemma row28 : screen (nextPrime 18 0 15130307325 30109529216) 115 148 = true := tile_row28.h

set_option maxHeartbeats 6400000 in
def tile_row29 : Tile (screen (nextPrime 18 0 15130307325 30109529216) 263 186 = true) := ⟨by decide +kernel⟩
lemma row29 : screen (nextPrime 18 0 15130307325 30109529216) 263 186 = true := tile_row29.h

set_option maxHeartbeats 6400000 in
def tile_row30 : Tile (screen (nextPrime 18 0 15130307325 30109529216) 449 152 = true) := ⟨by decide +kernel⟩
lemma row30 : screen (nextPrime 18 0 15130307325 30109529216) 449 152 = true := tile_row30.h

set_option maxHeartbeats 6400000 in
lemma block27 : slots 18 115 1 [] 15130307325 30109529216 = true := by
  rw [slots]
  exact many_cert (L:=600) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=148) (n:=338) row28 (window_cat (m:=186) (n:=152) row29 row30))

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 18 115 1 [] 1709724727725 3402379138560 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 18 115 1 [] 1709724727725 3402379138560 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 18 115 1 [] 193198894232925 384468844994432 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 18 115 1 [] 193198894232925 384468844994432 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 115 1 [(113,1,false)] 1184925 2337152 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block27 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row35 : Tile (screen (nextPrime 18 0 8167688025 16256852352) 115 114 = true) := ⟨by decide +kernel⟩
lemma row35 : screen (nextPrime 18 0 8167688025 16256852352) 115 114 = true := tile_row35.h

set_option maxHeartbeats 6400000 in
def tile_row36 : Tile (screen (nextPrime 18 0 8167688025 16256852352) 229 52 = true) := ⟨by decide +kernel⟩
lemma row36 : screen (nextPrime 18 0 8167688025 16256852352) 229 52 = true := tile_row36.h

set_option maxHeartbeats 6400000 in
def tile_row37 : Tile (screen (nextPrime 18 0 8167688025 16256852352) 281 152 = true) := ⟨by decide +kernel⟩
lemma row37 : screen (nextPrime 18 0 8167688025 16256852352) 281 152 = true := tile_row37.h

set_option maxHeartbeats 6400000 in
def tile_row38 : Tile (screen (nextPrime 18 0 8167688025 16256852352) 433 192 = true) := ⟨by decide +kernel⟩
lemma row38 : screen (nextPrime 18 0 8167688025 16256852352) 433 192 = true := tile_row38.h

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 115 1 [] 8167688025 16256852352 = true := by
  rw [slots]
  exact many_cert (L:=624) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=166) (n:=344) (window_cat (m:=114) (n:=52) row35 row36) (window_cat (m:=152) (n:=192) row37 row38))

set_option maxHeartbeats 6400000 in
def tile_row40 : Tile (screen (nextPrime 18 0 922948746825 1837166919744) 115 268 = true) := ⟨by decide +kernel⟩
lemma row40 : screen (nextPrime 18 0 922948746825 1837166919744) 115 268 = true := tile_row40.h

set_option maxHeartbeats 6400000 in
def tile_row41 : Tile (screen (nextPrime 18 0 922948746825 1837166919744) 383 252 = true) := ⟨by decide +kernel⟩
lemma row41 : screen (nextPrime 18 0 922948746825 1837166919744) 383 252 = true := tile_row41.h

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 115 1 [] 922948746825 1837166919744 = true := by
  rw [slots]
  exact many_cert (L:=634) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=268) (n:=252) row40 row41)

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 18 115 1 [] 104293208391225 207600004535040 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 18 115 1 [] 104293208391225 207600004535040 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
lemma block33 : slots 18 115 1 [(113,1,false)] 72280425 142603968 = true := by
  rw [slots]
  refine next_exp block34 ?_
  refine next_exp block39 ?_
  refine next_exp block42 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row45 : Tile (screen (nextPrime 18 0 498228969525 991672290816) 115 232 = true) := ⟨by decide +kernel⟩
lemma row45 : screen (nextPrime 18 0 498228969525 991672290816) 115 232 = true := tile_row45.h

set_option maxHeartbeats 6400000 in
def tile_row46 : Tile (screen (nextPrime 18 0 498228969525 991672290816) 347 278 = true) := ⟨by decide +kernel⟩
lemma row46 : screen (nextPrime 18 0 498228969525 991672290816) 347 278 = true := tile_row46.h

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 115 1 [] 498228969525 991672290816 = true := by
  rw [slots]
  exact many_cert (L:=624) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=232) (n:=278) row45 row46)

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 18 115 1 [] 56299873556325 112067667741952 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 18 115 1 [] 56299873556325 112067667741952 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 115 1 [(113,1,false)] 4409105925 8698879744 = true := by
  rw [slots]
  refine next_exp block44 ?_
  refine next_exp block47 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 18 115 1 [(113,1,false)] 268955461425 530631702080 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 18 115 1 [(113,1,false)] 268955461425 530631702080 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 18 115 1 [(113,1,false)] 16406283146925 32368533864576 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 18 115 1 [(113,1,false)] 16406283146925 32368533864576 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 115 1 [(61,1,false),(113,1,false)] 19425 37696 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block33 ?_
  refine next_exp block43 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row53 : Tile (screen (nextPrime 18 0 4954171425 9865118592) 115 118 = true) := ⟨by decide +kernel⟩
lemma row53 : screen (nextPrime 18 0 4954171425 9865118592) 115 118 = true := tile_row53.h

set_option maxHeartbeats 6400000 in
def tile_row54 : Tile (screen (nextPrime 18 0 4954171425 9865118592) 233 8 = true) := ⟨by decide +kernel⟩
lemma row54 : screen (nextPrime 18 0 4954171425 9865118592) 233 8 = true := tile_row54.h

set_option maxHeartbeats 6400000 in
def tile_row55 : Tile (screen (nextPrime 18 0 4954171425 9865118592) 241 36 = true) := ⟨by decide +kernel⟩
lemma row55 : screen (nextPrime 18 0 4954171425 9865118592) 241 36 = true := tile_row55.h

set_option maxHeartbeats 6400000 in
def tile_row56 : Tile (screen (nextPrime 18 0 4954171425 9865118592) 277 82 = true) := ⟨by decide +kernel⟩
lemma row56 : screen (nextPrime 18 0 4954171425 9865118592) 277 82 = true := tile_row56.h

set_option maxHeartbeats 6400000 in
def tile_row57 : Tile (screen (nextPrime 18 0 4954171425 9865118592) 359 188 = true) := ⟨by decide +kernel⟩
lemma row57 : screen (nextPrime 18 0 4954171425 9865118592) 359 188 = true := tile_row57.h

set_option maxHeartbeats 6400000 in
def tile_row58 : Tile (screen (nextPrime 18 0 4954171425 9865118592) 547 141 = true) := ⟨by decide +kernel⟩
lemma row58 : screen (nextPrime 18 0 4954171425 9865118592) 547 141 = true := tile_row58.h

set_option maxHeartbeats 6400000 in
lemma block52 : slots 18 115 1 [] 4954171425 9865118592 = true := by
  rw [slots]
  exact many_cert (L:=687) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=162) (n:=411) (window_cat (m:=118) (n:=44) row53 (window_cat (m:=8) (n:=36) row54 row55)) (window_cat (m:=82) (n:=329) row56 (window_cat (m:=188) (n:=141) row57 row58)))

set_option maxHeartbeats 6400000 in
def tile_row60 : Tile (screen (nextPrime 18 0 559821371025 1114844937024) 115 234 = true) := ⟨by decide +kernel⟩
lemma row60 : screen (nextPrime 18 0 559821371025 1114844937024) 115 234 = true := tile_row60.h

set_option maxHeartbeats 6400000 in
def tile_row61 : Tile (screen (nextPrime 18 0 559821371025 1114844937024) 349 352 = true) := ⟨by decide +kernel⟩
lemma row61 : screen (nextPrime 18 0 559821371025 1114844937024) 349 352 = true := tile_row61.h

set_option maxHeartbeats 6400000 in
lemma block59 : slots 18 115 1 [] 559821371025 1114844937024 = true := by
  rw [slots]
  exact many_cert (L:=700) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=234) (n:=352) row60 row61)

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 18 115 1 [] 63259814925825 125977564419840 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 18 115 1 [] 63259814925825 125977564419840 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
lemma block51 : slots 18 115 1 [(113,1,false)] 43842225 86536128 = true := by
  rw [slots]
  refine next_exp block52 ?_
  refine next_exp block59 ?_
  refine next_exp block62 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row65 : Tile (screen (nextPrime 18 0 302204456925 601931348928) 115 222 = true) := ⟨by decide +kernel⟩
lemma row65 : screen (nextPrime 18 0 302204456925 601931348928) 115 222 = true := tile_row65.h

set_option maxHeartbeats 6400000 in
def tile_row66 : Tile (screen (nextPrime 18 0 302204456925 601931348928) 337 395 = true) := ⟨by decide +kernel⟩
lemma row66 : screen (nextPrime 18 0 302204456925 601931348928) 337 395 = true := tile_row66.h

set_option maxHeartbeats 6400000 in
lemma block64 : slots 18 115 1 [] 302204456925 601931348928 = true := by
  rw [slots]
  exact many_cert (L:=731) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=222) (n:=395) row65 row66)

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 18 115 1 [] 34149103632525 68023522528416 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 18 115 1 [] 34149103632525 68023522528416 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
lemma block63 : slots 18 115 1 [(113,1,false)] 2674375725 5280099552 = true := by
  rw [slots]
  refine next_exp block64 ?_
  refine next_exp block67 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 18 115 1 [(113,1,false)] 163136919225 322087468416 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 18 115 1 [(113,1,false)] 163136919225 322087468416 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 18 115 1 [(113,1,false)] 9951352072725 19647336969120 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 18 115 1 [(113,1,false)] 9951352072725 19647336969120 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 18 115 1 [(113,1,false)] 607032476436225 1198487556512064 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 18 115 1 [(113,1,false)] 607032476436225 1198487556512064 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
lemma block50 : slots 18 115 1 [(61,1,false),(113,1,false)] 718725 1395744 = true := by
  rw [slots]
  refine next_exp block51 ?_
  refine next_exp block63 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row74 : Tile (screen (nextPrime 18 0 183304342725 365016399360) 115 178 = true) := ⟨by decide +kernel⟩
lemma row74 : screen (nextPrime 18 0 183304342725 365016399360) 115 178 = true := tile_row74.h

set_option maxHeartbeats 6400000 in
def tile_row75 : Tile (screen (nextPrime 18 0 183304342725 365016399360) 293 398 = true) := ⟨by decide +kernel⟩
lemma row75 : screen (nextPrime 18 0 183304342725 365016399360) 293 398 = true := tile_row75.h

set_option maxHeartbeats 6400000 in
lemma block73 : slots 18 115 1 [] 183304342725 365016399360 = true := by
  rw [slots]
  exact many_cert (L:=690) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=178) (n:=398) row74 row75)

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 18 115 1 [] 20713390727925 41250055025920 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 18 115 1 [] 20713390727925 41250055025920 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
lemma block72 : slots 18 115 1 [(113,1,false)] 1622162325 3201898240 = true := by
  rw [slots]
  refine next_exp block73 ?_
  refine next_exp block76 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 18 115 1 [(113,1,false)] 98951901825 195367436160 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 18 115 1 [(113,1,false)] 98951901825 195367436160 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 18 115 1 [(113,1,false)] 6036066011325 11917465249280 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 18 115 1 [(113,1,false)] 6036066011325 11917465249280 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
def tile_block79 : Tile (slots 18 115 1 [(113,1,false)] 368200026690825 726965431849600 = true) := ⟨by decide +kernel⟩
lemma block79 : slots 18 115 1 [(113,1,false)] 368200026690825 726965431849600 = true := tile_block79.h

set_option maxHeartbeats 6400000 in
lemma block71 : slots 18 115 1 [(61,1,false),(113,1,false)] 26592825 51643520 = true := by
  rw [slots]
  refine next_exp block72 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block80 : Tile (slots 18 115 1 [(61,1,false),(113,1,false)] 983934525 1910811232 = true) := ⟨by decide +kernel⟩
lemma block80 : slots 18 115 1 [(61,1,false),(113,1,false)] 983934525 1910811232 = true := tile_block80.h

set_option maxHeartbeats 6400000 in
def tile_block81 : Tile (slots 18 115 1 [(61,1,false),(113,1,false)] 36405577425 70700016576 = true) := ⟨by decide +kernel⟩
lemma block81 : slots 18 115 1 [(61,1,false),(113,1,false)] 36405577425 70700016576 = true := tile_block81.h

set_option maxHeartbeats 6400000 in
def tile_block82 : Tile (slots 18 115 1 [(61,1,false),(113,1,false)] 1347006364725 2615900614304 = true) := ⟨by decide +kernel⟩
lemma block82 : slots 18 115 1 [(61,1,false),(113,1,false)] 1347006364725 2615900614304 = true := tile_block82.h

set_option maxHeartbeats 6400000 in
def tile_block83 : Tile (slots 18 115 1 [(61,1,false),(113,1,false)] 49839235494825 96788322730240 = true) := ⟨by decide +kernel⟩
lemma block83 : slots 18 115 1 [(61,1,false),(113,1,false)] 49839235494825 96788322730240 = true := tile_block83.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 115 1 [(37,1,false),(61,1,false),(113,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block50 ?_
  refine next_exp block71 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 115 1 [(7,1,true),(37,1,false),(61,1,false),(113,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 115 1 [(5,2,true),(7,1,true),(37,1,false),(61,1,false),(113,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all490 : slots 18 115 1 [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(113,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(113,1,false)] 115 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 115 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (37:ℕ)^t3 * (61:ℕ)^t4 * (113:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(115^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (113:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all490 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=113) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 113 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=61) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 115 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega))).mul_left (cp (p:=113) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 37) (dvd_refl 133896525) res37 (by decide : 0 < (133896525:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 113) dm4 res113 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 37 1 t3 le3,factor 61 1 t4 le4,factor 113 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 115) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part2

namespace Part3

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 37, 61, 75, 105, 111, 131, 175, 183, 185, 259, 305, 393, 427, 525, 555, 655, 777, 915, 917, 925, 1281, 1295, 1525, 1965, 2135, 2257, 2751, 2775, 3275, 3885, 4575, 4585, 4847, 6405, 6475, 6771, 7991, 9825, 10675, 11285, 13755, 14541, 15799, 19425, 22925, 23973, 24235, 32025, 33855, 33929, 39955, 47397, 55937, 56425, 68775, 72705, 78995, 101787, 119865, 121175, 167811, 169275, 169645, 199775, 236985, 279685, 295667, 363525, 394975, 508935, 599325, 839055, 848225, 887001, 1184925, 1398425, 1478335, 2069669, 2544675, 4195275, 4435005, 6209007, 7391675, 10348345, 22175025, 31045035, 51741725]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 155225175 :=
  checked small middle 18 (155225175/2) 42 155225175 (by decide +kernel) (by decide +kernel)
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


lemma res37 : Rep 155225175 37 54 :=
  rep_checked 155225175 37 54 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 39, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 15, 16, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 155225175 61 78 :=
  rep_checked 155225175 61 78 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 63, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 75, 15, 16, 78, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res131 : Rep 155225175 131 148 :=
  rep_checked 155225175 131 148 [1, 3, 5, 7, 15, 21, 25, 35, 37] (fun i => ([0, 1, 133, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 145, 15, 16, 148, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 18 0 155225175 308504064) 133 34 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 18 0 155225175 308504064) 133 34 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 18 0 155225175 308504064) 167 14 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 18 0 155225175 308504064) 167 14 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (nextPrime 18 0 155225175 308504064) 181 48 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (nextPrime 18 0 155225175 308504064) 181 48 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (screen (nextPrime 18 0 155225175 308504064) 229 168 = true) := ⟨by decide +kernel⟩
lemma row10 : screen (nextPrime 18 0 155225175 308504064) 229 168 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (screen (nextPrime 18 0 155225175 308504064) 397 82 = true) := ⟨by decide +kernel⟩
lemma row11 : screen (nextPrime 18 0 155225175 308504064) 397 82 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 133 1 [] 155225175 308504064 = true := by
  rw [slots]
  exact many_cert (L:=478) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=48) (n:=298) (window_cat (m:=34) (n:=14) row7 row8) (window_cat (m:=48) (n:=250) row9 (window_cat (m:=168) (n:=82) row10 row11)))

set_option maxHeartbeats 6400000 in
def tile_row13 : Tile (screen (nextPrime 18 0 20334497925 40416369536) 133 48 = true) := ⟨by decide +kernel⟩
lemma row13 : screen (nextPrime 18 0 20334497925 40416369536) 133 48 = true := tile_row13.h

set_option maxHeartbeats 6400000 in
def tile_row14 : Tile (screen (nextPrime 18 0 20334497925 40416369536) 181 112 = true) := ⟨by decide +kernel⟩
lemma row14 : screen (nextPrime 18 0 20334497925 40416369536) 181 112 = true := tile_row14.h

set_option maxHeartbeats 6400000 in
def tile_row15 : Tile (screen (nextPrime 18 0 20334497925 40416369536) 293 190 = true) := ⟨by decide +kernel⟩
lemma row15 : screen (nextPrime 18 0 20334497925 40416369536) 293 190 = true := tile_row15.h

set_option maxHeartbeats 6400000 in
lemma block12 : slots 18 133 1 [] 20334497925 40416369536 = true := by
  rw [slots]
  exact many_cert (L:=482) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=48) (n:=302) row13 (window_cat (m:=112) (n:=190) row14 row15))

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 18 133 1 [] 2663819228175 5294546746368 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 18 133 1 [] 2663819228175 5294546746368 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 18 133 1 [] 348960318890925 693585626111360 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 18 133 1 [] 348960318890925 693585626111360 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 133 1 [(131,1,false)] 1184925 2337152 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block12 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (screen (nextPrime 18 0 9468735675 18823723776) 133 46 = true) := ⟨by decide +kernel⟩
lemma row20 : screen (nextPrime 18 0 9468735675 18823723776) 133 46 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
def tile_row21 : Tile (screen (nextPrime 18 0 9468735675 18823723776) 179 54 = true) := ⟨by decide +kernel⟩
lemma row21 : screen (nextPrime 18 0 9468735675 18823723776) 179 54 = true := tile_row21.h

set_option maxHeartbeats 6400000 in
def tile_row22 : Tile (screen (nextPrime 18 0 9468735675 18823723776) 233 267 = true) := ⟨by decide +kernel⟩
lemma row22 : screen (nextPrime 18 0 9468735675 18823723776) 233 267 = true := tile_row22.h

set_option maxHeartbeats 6400000 in
lemma block19 : slots 18 133 1 [] 9468735675 18823723776 = true := by
  rw [slots]
  exact many_cert (L:=499) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=46) (n:=321) row20 (window_cat (m:=54) (n:=267) row21 row22))

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 18 133 1 [] 1240404373425 2466050418624 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 18 133 1 [] 1240404373425 2466050418624 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 18 133 1 [] 162492972918675 323052747443712 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 18 133 1 [] 162492972918675 323052747443712 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
lemma block18 : slots 18 133 1 [(131,1,false)] 72280425 142603968 = true := by
  rw [slots]
  refine next_exp block19 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row27 : Tile (screen (nextPrime 18 0 577592876175 1148252126208) 133 276 = true) := ⟨by decide +kernel⟩
lemma row27 : screen (nextPrime 18 0 577592876175 1148252126208) 133 276 = true := tile_row27.h

set_option maxHeartbeats 6400000 in
def tile_row28 : Tile (screen (nextPrime 18 0 577592876175 1148252126208) 409 91 = true) := ⟨by decide +kernel⟩
lemma row28 : screen (nextPrime 18 0 577592876175 1148252126208) 409 91 = true := tile_row28.h

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 133 1 [] 577592876175 1148252126208 = true := by
  rw [slots]
  exact many_cert (L:=499) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=276) (n:=91) row27 row28)

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 18 133 1 [] 75664666778925 150429727412992 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 18 133 1 [] 75664666778925 150429727412992 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 133 1 [(131,1,false)] 4409105925 8698879744 = true := by
  rw [slots]
  refine next_exp block26 ?_
  refine next_exp block29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 18 133 1 [(131,1,false)] 268955461425 530631702080 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 18 133 1 [(131,1,false)] 268955461425 530631702080 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 18 133 1 [(131,1,false)] 16406283146925 32368533864576 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 18 133 1 [(131,1,false)] 16406283146925 32368533864576 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 133 1 [(61,1,false),(131,1,false)] 19425 37696 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block18 ?_
  refine next_exp block25 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row35 : Tile (screen (nextPrime 18 0 5743331475 11422768896) 133 48 = true) := ⟨by decide +kernel⟩
lemma row35 : screen (nextPrime 18 0 5743331475 11422768896) 133 48 = true := tile_row35.h

set_option maxHeartbeats 6400000 in
def tile_row36 : Tile (screen (nextPrime 18 0 5743331475 11422768896) 181 10 = true) := ⟨by decide +kernel⟩
lemma row36 : screen (nextPrime 18 0 5743331475 11422768896) 181 10 = true := tile_row36.h

set_option maxHeartbeats 6400000 in
def tile_row37 : Tile (screen (nextPrime 18 0 5743331475 11422768896) 191 38 = true) := ⟨by decide +kernel⟩
lemma row37 : screen (nextPrime 18 0 5743331475 11422768896) 191 38 = true := tile_row37.h

set_option maxHeartbeats 6400000 in
def tile_row38 : Tile (screen (nextPrime 18 0 5743331475 11422768896) 229 118 = true) := ⟨by decide +kernel⟩
lemma row38 : screen (nextPrime 18 0 5743331475 11422768896) 229 118 = true := tile_row38.h

set_option maxHeartbeats 6400000 in
def tile_row39 : Tile (screen (nextPrime 18 0 5743331475 11422768896) 347 193 = true) := ⟨by decide +kernel⟩
lemma row39 : screen (nextPrime 18 0 5743331475 11422768896) 347 193 = true := tile_row39.h

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 133 1 [] 5743331475 11422768896 = true := by
  rw [slots]
  exact many_cert (L:=539) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=58) (n:=349) (window_cat (m:=48) (n:=10) row35 row36) (window_cat (m:=38) (n:=311) row37 (window_cat (m:=118) (n:=193) row38 row39)))

set_option maxHeartbeats 6400000 in
def tile_row41 : Tile (screen (nextPrime 18 0 752376423225 1496469261504) 133 288 = true) := ⟨by decide +kernel⟩
lemma row41 : screen (nextPrime 18 0 752376423225 1496469261504) 133 288 = true := tile_row41.h

set_option maxHeartbeats 6400000 in
def tile_row42 : Tile (screen (nextPrime 18 0 752376423225 1496469261504) 421 124 = true) := ⟨by decide +kernel⟩
lemma row42 : screen (nextPrime 18 0 752376423225 1496469261504) 421 124 = true := tile_row42.h

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 133 1 [] 752376423225 1496469261504 = true := by
  rw [slots]
  exact many_cert (L:=544) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=288) (n:=124) row41 row42)

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 18 133 1 [] 98561311442475 196037559793152 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 18 133 1 [] 98561311442475 196037559793152 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
lemma block33 : slots 18 133 1 [(131,1,false)] 43842225 86536128 = true := by
  rw [slots]
  refine next_exp block34 ?_
  refine next_exp block40 ?_
  refine next_exp block43 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row46 : Tile (screen (nextPrime 18 0 350343219975 696973140864) 133 174 = true) := ⟨by decide +kernel⟩
lemma row46 : screen (nextPrime 18 0 350343219975 696973140864) 133 174 = true := tile_row46.h

set_option maxHeartbeats 6400000 in
def tile_row47 : Tile (screen (nextPrime 18 0 350343219975 696973140864) 307 260 = true) := ⟨by decide +kernel⟩
lemma row47 : screen (nextPrime 18 0 350343219975 696973140864) 307 260 = true := tile_row47.h

set_option maxHeartbeats 6400000 in
lemma block45 : slots 18 133 1 [] 350343219975 696973140864 = true := by
  rw [slots]
  exact many_cert (L:=566) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=174) (n:=260) row46 row47)

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 18 133 1 [] 45894961816725 91308761552736 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 18 133 1 [] 45894961816725 91308761552736 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 133 1 [(131,1,false)] 2674375725 5280099552 = true := by
  rw [slots]
  refine next_exp block45 ?_
  refine next_exp block48 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 18 133 1 [(131,1,false)] 163136919225 322087468416 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 18 133 1 [(131,1,false)] 163136919225 322087468416 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 18 133 1 [(131,1,false)] 9951352072725 19647336969120 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 18 133 1 [(131,1,false)] 9951352072725 19647336969120 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 133 1 [(61,1,false),(131,1,false)] 718725 1395744 = true := by
  rw [slots]
  refine next_exp block33 ?_
  refine next_exp block44 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row54 : Tile (screen (nextPrime 18 0 212503264575 422650567680) 133 138 = true) := ⟨by decide +kernel⟩
lemma row54 : screen (nextPrime 18 0 212503264575 422650567680) 133 138 = true := tile_row54.h

set_option maxHeartbeats 6400000 in
def tile_row55 : Tile (screen (nextPrime 18 0 212503264575 422650567680) 271 271 = true) := ⟨by decide +kernel⟩
lemma row55 : screen (nextPrime 18 0 212503264575 422650567680) 271 271 = true := tile_row55.h

set_option maxHeartbeats 6400000 in
lemma block53 : slots 18 133 1 [] 212503264575 422650567680 = true := by
  rw [slots]
  exact many_cert (L:=541) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=138) (n:=271) row54 row55)

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 18 133 1 [] 27837927659325 55370426264320 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 18 133 1 [] 27837927659325 55370426264320 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
lemma block52 : slots 18 133 1 [(131,1,false)] 1622162325 3201898240 = true := by
  rw [slots]
  refine next_exp block53 ?_
  refine next_exp block56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 18 133 1 [(131,1,false)] 98951901825 195367436160 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 18 133 1 [(131,1,false)] 98951901825 195367436160 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 18 133 1 [(131,1,false)] 6036066011325 11917465249280 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 18 133 1 [(131,1,false)] 6036066011325 11917465249280 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 18 133 1 [(131,1,false)] 368200026690825 726965431849600 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 18 133 1 [(131,1,false)] 368200026690825 726965431849600 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
lemma block51 : slots 18 133 1 [(61,1,false),(131,1,false)] 26592825 51643520 = true := by
  rw [slots]
  refine next_exp block52 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 18 133 1 [(61,1,false),(131,1,false)] 983934525 1910811232 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 18 133 1 [(61,1,false),(131,1,false)] 983934525 1910811232 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 18 133 1 [(61,1,false),(131,1,false)] 36405577425 70700016576 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 18 133 1 [(61,1,false),(131,1,false)] 36405577425 70700016576 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 18 133 1 [(61,1,false),(131,1,false)] 1347006364725 2615900614304 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 18 133 1 [(61,1,false),(131,1,false)] 1347006364725 2615900614304 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 18 133 1 [(61,1,false),(131,1,false)] 49839235494825 96788322730240 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 18 133 1 [(61,1,false),(131,1,false)] 49839235494825 96788322730240 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 133 1 [(37,1,false),(61,1,false),(131,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block32 ?_
  refine next_exp block51 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 133 1 [(7,1,true),(37,1,false),(61,1,false),(131,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 133 1 [(5,2,true),(7,1,true),(37,1,false),(61,1,false),(131,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all490 : slots 18 133 1 [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(131,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(131,1,false)] 133 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 133 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (37:ℕ)^t3 * (61:ℕ)^t4 * (131:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(133^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (131:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all490 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=131) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 131 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=61) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 133 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega))).mul_left (cp (p:=131) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 37) (dvd_refl 155225175) res37 (by decide : 0 < (155225175:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 131) dm4 res131 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 37 1 t3 le3,factor 61 1 t4 le4,factor 131 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 133) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part3

namespace Part4

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 37, 61, 75, 105, 111, 137, 175, 183, 185, 259, 305, 411, 427, 525, 555, 685, 777, 915, 925, 959, 1281, 1295, 1525, 2055, 2135, 2257, 2775, 2877, 3425, 3885, 4575, 4795, 5069, 6405, 6475, 6771, 8357, 10275, 10675, 11285, 14385, 15207, 15799, 19425, 23975, 25071, 25345, 32025, 33855, 35483, 41785, 47397, 56425, 58499, 71925, 76035, 78995, 106449, 125355, 126725, 169275, 175497, 177415, 208925, 236985, 292495, 309209, 380175, 394975, 532245, 626775, 877485, 887075, 927627, 1184925, 1462475, 1546045, 2164463, 2661225, 4387425, 4638135, 6493389, 7730225, 10822315, 23190675, 32466945, 54111575]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 162334725 :=
  checked small middle 18 (162334725/2) 42 162334725 (by decide +kernel) (by decide +kernel)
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


lemma res37 : Rep 162334725 37 54 :=
  rep_checked 162334725 37 54 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 39, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 15, 16, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 162334725 61 78 :=
  rep_checked 162334725 61 78 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 63, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 75, 15, 16, 78, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res137 : Rep 162334725 137 154 :=
  rep_checked 162334725 137 154 [1, 3, 5, 7, 15, 21, 25, 35, 37, 61] (fun i => ([0, 1, 139, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 151, 15, 16, 154, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 18 0 162334725 322526976) 139 12 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 18 0 162334725 322526976) 139 12 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (checkP 18 24512543475 49024100352) 153 30600 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (checkP 18 24512543475 49024100352) 153 30600 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (checkP 18 24512543475 49024100352) 30753 30600 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (checkP 18 24512543475 49024100352) 30753 30600 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (screen (checkP 18 24512543475 49024100352) 61353 30600 = true) := ⟨by decide +kernel⟩
lemma row10 : screen (checkP 18 24512543475 49024100352) 61353 30600 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (screen (checkP 18 24512543475 49024100352) 91953 7429 = true) := ⟨by decide +kernel⟩
lemma row11 : screen (checkP 18 24512543475 49024100352) 91953 7429 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
lemma row12 : scan 18 0 153 24512543475 49024100352 = true := by
  exact pair_cert (L:=99381) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=61200) (n:=38029) (window_cat (m:=30600) (n:=30600) row8 row9) (window_cat (m:=30600) (n:=7429) row10 row11))

set_option maxHeartbeats 6400000 in
def tile_row13 : Tile (scan 18 0 153 3701394064725 7402961680128 = true) := ⟨by decide +kernel⟩
lemma row13 : scan 18 0 153 3701394064725 7402961680128 = true := tile_row13.h

set_option maxHeartbeats 6400000 in
def tile_row14 : Tile (scan 18 0 153 558910503773475 1117847536226304 = true) := ⟨by decide +kernel⟩
lemma row14 : scan 18 0 153 558910503773475 1117847536226304 = true := tile_row14.h

set_option maxHeartbeats 6400000 in
lemma row15 : nextPrime 18 0 162334725 322526976 151 = true := by
  unfold nextPrime
  refine next_exp row12 ?_
  refine next_exp row13 ?_
  refine next_exp row14 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row16 : screen (nextPrime 18 0 162334725 322526976) 151 1 = true := by
  exact window_one row15

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 18 0 162334725 322526976) 152 15 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 18 0 162334725 322526976) 152 15 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 18 0 162334725 322526976) 167 30 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 18 0 162334725 322526976) 167 30 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
def tile_row19 : Tile (screen (nextPrime 18 0 162334725 322526976) 197 110 = true) := ⟨by decide +kernel⟩
lemma row19 : screen (nextPrime 18 0 162334725 322526976) 197 110 = true := tile_row19.h

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (screen (nextPrime 18 0 162334725 322526976) 307 148 = true) := ⟨by decide +kernel⟩
lemma row20 : screen (nextPrime 18 0 162334725 322526976) 307 148 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 139 1 [] 162334725 322526976 = true := by
  rw [slots]
  exact many_cert (L:=454) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=288) (window_cat (m:=12) (n:=16) row7 (window_cat (m:=1) (n:=15) row16 row17)) (window_cat (m:=30) (n:=258) row18 (window_cat (m:=110) (n:=148) row19 row20)))

set_option maxHeartbeats 6400000 in
def tile_row22 : Tile (screen (nextPrime 18 0 22239857325 44188532864) 139 60 = true) := ⟨by decide +kernel⟩
lemma row22 : screen (nextPrime 18 0 22239857325 44188532864) 139 60 = true := tile_row22.h

set_option maxHeartbeats 6400000 in
def tile_row23 : Tile (screen (nextPrime 18 0 22239857325 44188532864) 199 260 = true) := ⟨by decide +kernel⟩
lemma row23 : screen (nextPrime 18 0 22239857325 44188532864) 199 260 = true := tile_row23.h

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 139 1 [] 22239857325 44188532864 = true := by
  rw [slots]
  exact many_cert (L:=458) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=60) (n:=260) row22 row23)

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 18 139 1 [] 3046860453525 6053831339520 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 18 139 1 [] 3046860453525 6053831339520 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 139 1 [(137,1,false)] 1184925 2337152 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block21 ?_
  refine next_exp block24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row27 : Tile (screen (nextPrime 18 0 9902418225 19679347584) 139 28 = true) := ⟨by decide +kernel⟩
lemma row27 : screen (nextPrime 18 0 9902418225 19679347584) 139 28 = true := tile_row27.h

set_option maxHeartbeats 6400000 in
def tile_row28 : Tile (screen (nextPrime 18 0 9902418225 19679347584) 167 60 = true) := ⟨by decide +kernel⟩
lemma row28 : screen (nextPrime 18 0 9902418225 19679347584) 167 60 = true := tile_row28.h

set_option maxHeartbeats 6400000 in
def tile_row29 : Tile (screen (nextPrime 18 0 9902418225 19679347584) 227 247 = true) := ⟨by decide +kernel⟩
lemma row29 : screen (nextPrime 18 0 9902418225 19679347584) 227 247 = true := tile_row29.h

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 139 1 [] 9902418225 19679347584 = true := by
  rw [slots]
  exact many_cert (L:=473) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=307) row27 (window_cat (m:=60) (n:=247) row28 row29))

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 18 139 1 [] 1356631296825 2696213222976 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 18 139 1 [] 1356631296825 2696213222976 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 18 139 1 [] 185858487665025 369381354151680 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 18 139 1 [] 185858487665025 369381354151680 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 139 1 [(137,1,false)] 72280425 142603968 = true := by
  rw [slots]
  refine next_exp block26 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 18 139 1 [] 604047511725 1200445404672 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 18 139 1 [] 604047511725 1200445404672 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 18 139 1 [] 82754509106325 164469719319808 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 18 139 1 [] 82754509106325 164469719319808 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 139 1 [(137,1,false)] 4409105925 8698879744 = true := by
  rw [slots]
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 18 139 1 [(137,1,false)] 268955461425 530631702080 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 18 139 1 [(137,1,false)] 268955461425 530631702080 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 18 139 1 [(137,1,false)] 16406283146925 32368533864576 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 18 139 1 [(137,1,false)] 16406283146925 32368533864576 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 139 1 [(61,1,false),(137,1,false)] 19425 37696 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block25 ?_
  refine next_exp block32 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row40 : Tile (screen (nextPrime 18 0 6006384825 11941985664) 139 54 = true) := ⟨by decide +kernel⟩
lemma row40 : screen (nextPrime 18 0 6006384825 11941985664) 139 54 = true := tile_row40.h

set_option maxHeartbeats 6400000 in
def tile_row41 : Tile (screen (nextPrime 18 0 6006384825 11941985664) 193 76 = true) := ⟨by decide +kernel⟩
lemma row41 : screen (nextPrime 18 0 6006384825 11941985664) 193 76 = true := tile_row41.h

set_option maxHeartbeats 6400000 in
def tile_row42 : Tile (screen (nextPrime 18 0 6006384825 11941985664) 269 241 = true) := ⟨by decide +kernel⟩
lemma row42 : screen (nextPrime 18 0 6006384825 11941985664) 269 241 = true := tile_row42.h

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 139 1 [] 6006384825 11941985664 = true := by
  rw [slots]
  exact many_cert (L:=509) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=54) (n:=317) row40 (window_cat (m:=76) (n:=241) row41 row42))

set_option maxHeartbeats 6400000 in
def tile_row44 : Tile (screen (nextPrime 18 0 822874721025 1636138572096) 139 364 = true) := ⟨by decide +kernel⟩
lemma row44 : screen (nextPrime 18 0 822874721025 1636138572096) 139 364 = true := tile_row44.h

set_option maxHeartbeats 6400000 in
def tile_row45 : Tile (screen (nextPrime 18 0 822874721025 1636138572096) 503 11 = true) := ⟨by decide +kernel⟩
lemma row45 : screen (nextPrime 18 0 822874721025 1636138572096) 503 11 = true := tile_row45.h

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 139 1 [] 822874721025 1636138572096 = true := by
  rw [slots]
  exact many_cert (L:=513) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=364) (n:=11) row44 row45)

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 18 139 1 [] 112733836780425 224151070913280 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 18 139 1 [] 112733836780425 224151070913280 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 139 1 [(137,1,false)] 43842225 86536128 = true := by
  rw [slots]
  refine next_exp block39 ?_
  refine next_exp block43 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row49 : Tile (screen (nextPrime 18 0 366389474325 728653738176) 139 168 = true) := ⟨by decide +kernel⟩
lemma row49 : screen (nextPrime 18 0 366389474325 728653738176) 139 168 = true := tile_row49.h

set_option maxHeartbeats 6400000 in
def tile_row50 : Tile (screen (nextPrime 18 0 366389474325 728653738176) 307 226 = true) := ⟨by decide +kernel⟩
lemma row50 : screen (nextPrime 18 0 366389474325 728653738176) 307 226 = true := tile_row50.h

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 139 1 [] 366389474325 728653738176 = true := by
  rw [slots]
  exact many_cert (L:=532) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=168) (n:=226) row49 row50)

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 18 139 1 [] 50195357982525 99830842229664 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 18 139 1 [] 50195357982525 99830842229664 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
lemma block47 : slots 18 139 1 [(137,1,false)] 2674375725 5280099552 = true := by
  rw [slots]
  refine next_exp block48 ?_
  refine next_exp block51 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 18 139 1 [(137,1,false)] 163136919225 322087468416 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 18 139 1 [(137,1,false)] 163136919225 322087468416 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 18 139 1 [(137,1,false)] 9951352072725 19647336969120 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 18 139 1 [(137,1,false)] 9951352072725 19647336969120 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
lemma block37 : slots 18 139 1 [(61,1,false),(137,1,false)] 718725 1395744 = true := by
  rw [slots]
  refine next_exp block38 ?_
  refine next_exp block47 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row57 : Tile (screen (nextPrime 18 0 222236238525 441861957120) 139 138 = true) := ⟨by decide +kernel⟩
lemma row57 : screen (nextPrime 18 0 222236238525 441861957120) 139 138 = true := tile_row57.h

set_option maxHeartbeats 6400000 in
def tile_row58 : Tile (screen (nextPrime 18 0 222236238525 441861957120) 277 234 = true) := ⟨by decide +kernel⟩
lemma row58 : screen (nextPrime 18 0 222236238525 441861957120) 277 234 = true := tile_row58.h

set_option maxHeartbeats 6400000 in
lemma block56 : slots 18 139 1 [] 222236238525 441861957120 = true := by
  rw [slots]
  exact many_cert (L:=510) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=138) (n:=234) row57 row58)

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 18 139 1 [] 30446364677925 60538290023680 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 18 139 1 [] 30446364677925 60538290023680 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
lemma block55 : slots 18 139 1 [(137,1,false)] 1622162325 3201898240 = true := by
  rw [slots]
  refine next_exp block56 ?_
  refine next_exp block59 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 18 139 1 [(137,1,false)] 98951901825 195367436160 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 18 139 1 [(137,1,false)] 98951901825 195367436160 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 18 139 1 [(137,1,false)] 6036066011325 11917465249280 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 18 139 1 [(137,1,false)] 6036066011325 11917465249280 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 18 139 1 [(137,1,false)] 368200026690825 726965431849600 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 18 139 1 [(137,1,false)] 368200026690825 726965431849600 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
lemma block54 : slots 18 139 1 [(61,1,false),(137,1,false)] 26592825 51643520 = true := by
  rw [slots]
  refine next_exp block55 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 18 139 1 [(61,1,false),(137,1,false)] 983934525 1910811232 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 18 139 1 [(61,1,false),(137,1,false)] 983934525 1910811232 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 18 139 1 [(61,1,false),(137,1,false)] 36405577425 70700016576 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 18 139 1 [(61,1,false),(137,1,false)] 36405577425 70700016576 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 18 139 1 [(61,1,false),(137,1,false)] 1347006364725 2615900614304 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 18 139 1 [(61,1,false),(137,1,false)] 1347006364725 2615900614304 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 18 139 1 [(61,1,false),(137,1,false)] 49839235494825 96788322730240 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 18 139 1 [(61,1,false),(137,1,false)] 49839235494825 96788322730240 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 139 1 [(37,1,false),(61,1,false),(137,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block37 ?_
  refine next_exp block54 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 139 1 [(7,1,true),(37,1,false),(61,1,false),(137,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 139 1 [(5,2,true),(7,1,true),(37,1,false),(61,1,false),(137,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all490 : slots 18 139 1 [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(137,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(137,1,false)] 139 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 139 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (37:ℕ)^t3 * (61:ℕ)^t4 * (137:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(139^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (137:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all490 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=137) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 137 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=61) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 139 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega))).mul_left (cp (p:=137) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 37) (dvd_refl 162334725) res37 (by decide : 0 < (162334725:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 137) dm4 res137 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 37 1 t3 le3,factor 61 1 t4 le4,factor 137 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 139) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part4

namespace Part5

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 37, 61, 75, 105, 111, 139, 175, 183, 185, 259, 305, 417, 427, 525, 555, 695, 777, 915, 925, 973, 1281, 1295, 1525, 2085, 2135, 2257, 2775, 2919, 3475, 3885, 4575, 4865, 5143, 6405, 6475, 6771, 8479, 10425, 10675, 11285, 14595, 15429, 15799, 19425, 24325, 25437, 25715, 32025, 33855, 36001, 42395, 47397, 56425, 59353, 72975, 77145, 78995, 108003, 127185, 128575, 169275, 178059, 180005, 211975, 236985, 296765, 313723, 385725, 394975, 540015, 635925, 890295, 900025, 941169, 1184925, 1483825, 1568615, 2196061, 2700075, 4451475, 4705845, 6588183, 7843075, 10980305, 23529225, 32940915, 54901525]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 164704575 :=
  checked small middle 18 (164704575/2) 42 164704575 (by decide +kernel) (by decide +kernel)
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


lemma res37 : Rep 164704575 37 54 :=
  rep_checked 164704575 37 54 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 39, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 15, 16, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 164704575 61 78 :=
  rep_checked 164704575 61 78 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 63, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 75, 15, 16, 78, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res139 : Rep 164704575 139 156 :=
  rep_checked 164704575 139 156 [1, 3, 5, 7, 15, 21, 25, 35, 37, 61] (fun i => ([0, 1, 141, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 153, 15, 16, 156, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 18 0 164704575 327201280) 141 8 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 18 0 164704575 327201280) 141 8 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (checkP 18 24540981675 49080192000) 151 30600 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (checkP 18 24540981675 49080192000) 151 30600 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (checkP 18 24540981675 49080192000) 30751 24666 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (checkP 18 24540981675 49080192000) 30751 24666 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
lemma row10 : scan 18 0 151 24540981675 49080192000 = true := by
  exact pair_cert (L:=55416) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=24666) row8 row9)

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (scan 18 0 151 3656606269575 7313275809280 = true) := ⟨by decide +kernel⟩
lemma row11 : scan 18 0 151 3656606269575 7313275809280 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
def tile_row12 : Tile (scan 18 0 151 544834334166675 1089678422784000 = true) := ⟨by decide +kernel⟩
lemma row12 : scan 18 0 151 544834334166675 1089678422784000 = true := tile_row12.h

set_option maxHeartbeats 6400000 in
lemma row13 : nextPrime 18 0 164704575 327201280 149 = true := by
  unfold nextPrime
  refine next_exp row10 ?_
  refine next_exp row11 ?_
  refine next_exp row12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row14 : screen (nextPrime 18 0 164704575 327201280) 149 1 = true := by
  exact window_one row13

set_option maxHeartbeats 6400000 in
def tile_row15 : Tile (screen (nextPrime 18 0 164704575 327201280) 150 7 = true) := ⟨by decide +kernel⟩
lemma row15 : screen (nextPrime 18 0 164704575 327201280) 150 7 = true := tile_row15.h

set_option maxHeartbeats 6400000 in
def tile_row16 : Tile (screen (nextPrime 18 0 164704575 327201280) 157 22 = true) := ⟨by decide +kernel⟩
lemma row16 : screen (nextPrime 18 0 164704575 327201280) 157 22 = true := tile_row16.h

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 18 0 164704575 327201280) 179 60 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 18 0 164704575 327201280) 179 60 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 18 0 164704575 327201280) 239 209 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 18 0 164704575 327201280) 239 209 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 141 1 [] 164704575 327201280 = true := by
  rw [slots]
  exact many_cert (L:=447) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=291) (window_cat (m:=8) (n:=8) row7 (window_cat (m:=1) (n:=7) row14 row15)) (window_cat (m:=22) (n:=269) row16 (window_cat (m:=60) (n:=209) row17 row18)))

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (screen (nextPrime 18 0 22893935925 45483315072) 141 38 = true) := ⟨by decide +kernel⟩
lemma row20 : screen (nextPrime 18 0 22893935925 45483315072) 141 38 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
def tile_row21 : Tile (screen (nextPrime 18 0 22893935925 45483315072) 179 158 = true) := ⟨by decide +kernel⟩
lemma row21 : screen (nextPrime 18 0 22893935925 45483315072) 179 158 = true := tile_row21.h

set_option maxHeartbeats 6400000 in
def tile_row22 : Tile (screen (nextPrime 18 0 22893935925 45483315072) 337 115 = true) := ⟨by decide +kernel⟩
lemma row22 : screen (nextPrime 18 0 22893935925 45483315072) 337 115 = true := tile_row22.h

set_option maxHeartbeats 6400000 in
lemma block19 : slots 18 141 1 [] 22893935925 45483315072 = true := by
  rw [slots]
  exact many_cert (L:=451) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=38) (n:=273) row20 (window_cat (m:=158) (n:=115) row21 row22))

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 18 141 1 [] 3182257093575 6322183132160 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 18 141 1 [] 3182257093575 6322183132160 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 141 1 [(139,1,false)] 1184925 2337152 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block19 ?_
  refine next_exp block23 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row26 : Tile (screen (nextPrime 18 0 10046979075 19964555520) 141 38 = true) := ⟨by decide +kernel⟩
lemma row26 : screen (nextPrime 18 0 10046979075 19964555520) 141 38 = true := tile_row26.h

set_option maxHeartbeats 6400000 in
def tile_row27 : Tile (screen (nextPrime 18 0 10046979075 19964555520) 179 92 = true) := ⟨by decide +kernel⟩
lemma row27 : screen (nextPrime 18 0 10046979075 19964555520) 179 92 = true := tile_row27.h

set_option maxHeartbeats 6400000 in
def tile_row28 : Tile (screen (nextPrime 18 0 10046979075 19964555520) 271 195 = true) := ⟨by decide +kernel⟩
lemma row28 : screen (nextPrime 18 0 10046979075 19964555520) 271 195 = true := tile_row28.h

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 141 1 [] 10046979075 19964555520 = true := by
  rw [slots]
  exact many_cert (L:=465) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=38) (n:=287) row26 (window_cat (m:=92) (n:=195) row27 row28))

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 18 141 1 [] 1396530091425 2775215821248 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 18 141 1 [] 1396530091425 2775215821248 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 18 141 1 [] 194117682708075 385755141757440 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 18 141 1 [] 194117682708075 385755141757440 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 141 1 [(139,1,false)] 72280425 142603968 = true := by
  rw [slots]
  refine next_exp block25 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 18 141 1 [(139,1,false)] 4409105925 8698879744 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 18 141 1 [(139,1,false)] 4409105925 8698879744 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 18 141 1 [(139,1,false)] 268955461425 530631702080 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 18 141 1 [(139,1,false)] 268955461425 530631702080 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 18 141 1 [(139,1,false)] 16406283146925 32368533864576 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 18 141 1 [(139,1,false)] 16406283146925 32368533864576 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 141 1 [(61,1,false),(139,1,false)] 19425 37696 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block24 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row37 : Tile (screen (nextPrime 18 0 6094069275 12115057920) 141 32 = true) := ⟨by decide +kernel⟩
lemma row37 : screen (nextPrime 18 0 6094069275 12115057920) 141 32 = true := tile_row37.h

set_option maxHeartbeats 6400000 in
def tile_row38 : Tile (screen (nextPrime 18 0 6094069275 12115057920) 173 26 = true) := ⟨by decide +kernel⟩
lemma row38 : screen (nextPrime 18 0 6094069275 12115057920) 173 26 = true := tile_row38.h

set_option maxHeartbeats 6400000 in
def tile_row39 : Tile (screen (nextPrime 18 0 6094069275 12115057920) 199 114 = true) := ⟨by decide +kernel⟩
lemma row39 : screen (nextPrime 18 0 6094069275 12115057920) 199 114 = true := tile_row39.h

set_option maxHeartbeats 6400000 in
def tile_row40 : Tile (screen (nextPrime 18 0 6094069275 12115057920) 313 188 = true) := ⟨by decide +kernel⟩
lemma row40 : screen (nextPrime 18 0 6094069275 12115057920) 313 188 = true := tile_row40.h

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 141 1 [] 6094069275 12115057920 = true := by
  rw [slots]
  exact many_cert (L:=500) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=58) (n:=302) (window_cat (m:=32) (n:=26) row37 row38) (window_cat (m:=114) (n:=188) row39 row40))

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 18 141 1 [] 847075629225 1684079587008 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 18 141 1 [] 847075629225 1684079587008 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 18 141 1 [] 117743512462275 234087149130240 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 18 141 1 [] 117743512462275 234087149130240 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 141 1 [(139,1,false)] 43842225 86536128 = true := by
  rw [slots]
  refine next_exp block36 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row45 : Tile (screen (nextPrime 18 0 371738225775 739213937280) 141 206 = true) := ⟨by decide +kernel⟩
lemma row45 : screen (nextPrime 18 0 371738225775 739213937280) 141 206 = true := tile_row45.h

set_option maxHeartbeats 6400000 in
def tile_row46 : Tile (screen (nextPrime 18 0 371738225775 739213937280) 347 177 = true) := ⟨by decide +kernel⟩
lemma row46 : screen (nextPrime 18 0 371738225775 739213937280) 347 177 = true := tile_row46.h

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 141 1 [] 371738225775 739213937280 = true := by
  rw [slots]
  exact many_cert (L:=523) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=206) (n:=177) row45 row46)

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 18 141 1 [] 51671613382725 102756017381472 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 18 141 1 [] 51671613382725 102756017381472 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 141 1 [(139,1,false)] 2674375725 5280099552 = true := by
  rw [slots]
  refine next_exp block44 ?_
  refine next_exp block47 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 18 141 1 [(139,1,false)] 163136919225 322087468416 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 18 141 1 [(139,1,false)] 163136919225 322087468416 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 18 141 1 [(139,1,false)] 9951352072725 19647336969120 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 18 141 1 [(139,1,false)] 9951352072725 19647336969120 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 141 1 [(61,1,false),(139,1,false)] 718725 1395744 = true := by
  rw [slots]
  refine next_exp block35 ?_
  refine next_exp block43 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row53 : Tile (screen (nextPrime 18 0 225480563175 448265753600) 141 122 = true) := ⟨by decide +kernel⟩
lemma row53 : screen (nextPrime 18 0 225480563175 448265753600) 141 122 = true := tile_row53.h

set_option maxHeartbeats 6400000 in
def tile_row54 : Tile (screen (nextPrime 18 0 225480563175 448265753600) 263 239 = true) := ⟨by decide +kernel⟩
lemma row54 : screen (nextPrime 18 0 225480563175 448265753600) 263 239 = true := tile_row54.h

set_option maxHeartbeats 6400000 in
lemma block52 : slots 18 141 1 [] 225480563175 448265753600 = true := by
  rw [slots]
  exact many_cert (L:=501) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=122) (n:=239) row53 row54)

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 18 141 1 [] 31341798281325 62312141648640 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 18 141 1 [] 31341798281325 62312141648640 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
lemma block51 : slots 18 141 1 [(139,1,false)] 1622162325 3201898240 = true := by
  rw [slots]
  refine next_exp block52 ?_
  refine next_exp block55 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 18 141 1 [(139,1,false)] 98951901825 195367436160 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 18 141 1 [(139,1,false)] 98951901825 195367436160 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 18 141 1 [(139,1,false)] 6036066011325 11917465249280 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 18 141 1 [(139,1,false)] 6036066011325 11917465249280 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
lemma block50 : slots 18 141 1 [(61,1,false),(139,1,false)] 26592825 51643520 = true := by
  rw [slots]
  refine next_exp block51 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 18 141 1 [(61,1,false),(139,1,false)] 983934525 1910811232 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 18 141 1 [(61,1,false),(139,1,false)] 983934525 1910811232 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 18 141 1 [(61,1,false),(139,1,false)] 36405577425 70700016576 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 18 141 1 [(61,1,false),(139,1,false)] 36405577425 70700016576 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 18 141 1 [(61,1,false),(139,1,false)] 1347006364725 2615900614304 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 18 141 1 [(61,1,false),(139,1,false)] 1347006364725 2615900614304 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 18 141 1 [(61,1,false),(139,1,false)] 49839235494825 96788322730240 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 18 141 1 [(61,1,false),(139,1,false)] 49839235494825 96788322730240 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 141 1 [(37,1,false),(61,1,false),(139,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block34 ?_
  refine next_exp block50 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 141 1 [(7,1,true),(37,1,false),(61,1,false),(139,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 141 1 [(5,2,true),(7,1,true),(37,1,false),(61,1,false),(139,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all490 : slots 18 141 1 [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(139,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(139,1,false)] 141 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 141 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (37:ℕ)^t3 * (61:ℕ)^t4 * (139:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(141^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (139:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all490 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=139) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 139 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=61) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 141 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega))).mul_left (cp (p:=139) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 37) (dvd_refl 164704575) res37 (by decide : 0 < (164704575:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 139) dm4 res139 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 37 1 t3 le3,factor 61 1 t4 le4,factor 139 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 141) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part5

namespace Part6

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 37, 61, 75, 105, 111, 149, 175, 183, 185, 259, 305, 427, 447, 525, 555, 745, 777, 915, 925, 1043, 1281, 1295, 1525, 2135, 2235, 2257, 2775, 3129, 3725, 3885, 4575, 5215, 5513, 6405, 6475, 6771, 9089, 10675, 11175, 11285, 15645, 15799, 16539, 19425, 26075, 27267, 27565, 32025, 33855, 38591, 45445, 47397, 56425, 63623, 78225, 78995, 82695, 115773, 136335, 137825, 169275, 190869, 192955, 227225, 236985, 318115, 336293, 394975, 413475, 578865, 681675, 954345, 964775, 1008879, 1184925, 1590575, 1681465, 2354051, 2894325, 4771725, 5044395, 7062153, 8407325, 11770255, 25221975, 35310765, 58851275]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 176553825 :=
  checked small middle 18 (176553825/2) 42 176553825 (by decide +kernel) (by decide +kernel)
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


lemma res37 : Rep 176553825 37 54 :=
  rep_checked 176553825 37 54 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 39, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 15, 16, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 176553825 61 78 :=
  rep_checked 176553825 61 78 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 63, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 75, 15, 16, 78, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res149 : Rep 176553825 149 166 :=
  rep_checked 176553825 149 166 [1, 3, 5, 7, 15, 21, 25, 35, 37, 61] (fun i => ([0, 1, 151, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 163, 15, 16, 166, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 18 0 176553825 350572800) 151 30 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 18 0 176553825 350572800) 151 30 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 18 0 176553825 350572800) 181 102 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 18 0 176553825 350572800) 181 102 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (nextPrime 18 0 176553825 350572800) 283 135 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (nextPrime 18 0 176553825 350572800) 283 135 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 151 1 [] 176553825 350572800 = true := by
  rw [slots]
  exact many_cert (L:=417) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30) (n:=237) row7 (window_cat (m:=102) (n:=135) row8 row9))

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (screen (nextPrime 18 0 26306519925 52237684352) 151 106 = true) := ⟨by decide +kernel⟩
lemma row11 : screen (nextPrime 18 0 26306519925 52237684352) 151 106 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
def tile_row12 : Tile (screen (nextPrime 18 0 26306519925 52237684352) 257 164 = true) := ⟨by decide +kernel⟩
lemma row12 : screen (nextPrime 18 0 26306519925 52237684352) 257 164 = true := tile_row12.h

set_option maxHeartbeats 6400000 in
lemma block10 : slots 18 151 1 [] 26306519925 52237684352 = true := by
  rw [slots]
  exact many_cert (L:=420) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=106) (n:=164) row11 row12)

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 18 151 1 [] 3919671468825 7783417305600 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 18 151 1 [] 3919671468825 7783417305600 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 151 1 [(149,1,false)] 1184925 2337152 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block10 ?_
  refine next_exp block13 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row16 : Tile (screen (nextPrime 18 0 10769783325 21390595200) 151 48 = true) := ⟨by decide +kernel⟩
lemma row16 : screen (nextPrime 18 0 10769783325 21390595200) 151 48 = true := tile_row16.h

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 18 0 10769783325 21390595200) 199 235 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 18 0 10769783325 21390595200) 199 235 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
lemma block15 : slots 18 151 1 [] 10769783325 21390595200 = true := by
  rw [slots]
  exact many_cert (L:=433) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=48) (n:=235) row16 row17)

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 18 151 1 [] 1604697715425 3187341288768 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 18 151 1 [] 1604697715425 3187341288768 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 18 151 1 [] 239099959598325 474913994630400 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 18 151 1 [] 239099959598325 474913994630400 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
lemma block14 : slots 18 151 1 [(149,1,false)] 72280425 142603968 = true := by
  rw [slots]
  refine next_exp block15 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 18 151 1 [(149,1,false)] 4409105925 8698879744 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 18 151 1 [(149,1,false)] 4409105925 8698879744 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 18 151 1 [(149,1,false)] 268955461425 530631702080 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 18 151 1 [(149,1,false)] 268955461425 530631702080 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 18 151 1 [(149,1,false)] 16406283146925 32368533864576 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 18 151 1 [(149,1,false)] 16406283146925 32368533864576 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 151 1 [(61,1,false),(149,1,false)] 19425 37696 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block14 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row26 : Tile (screen (nextPrime 18 0 6532491525 12980419200) 151 28 = true) := ⟨by decide +kernel⟩
lemma row26 : screen (nextPrime 18 0 6532491525 12980419200) 151 28 = true := tile_row26.h

set_option maxHeartbeats 6400000 in
def tile_row27 : Tile (screen (nextPrime 18 0 6532491525 12980419200) 179 90 = true) := ⟨by decide +kernel⟩
lemma row27 : screen (nextPrime 18 0 6532491525 12980419200) 179 90 = true := tile_row27.h

set_option maxHeartbeats 6400000 in
def tile_row28 : Tile (screen (nextPrime 18 0 6532491525 12980419200) 269 195 = true) := ⟨by decide +kernel⟩
lemma row28 : screen (nextPrime 18 0 6532491525 12980419200) 269 195 = true := tile_row28.h

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 151 1 [] 6532491525 12980419200 = true := by
  rw [slots]
  exact many_cert (L:=463) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=285) row26 (window_cat (m:=90) (n:=195) row27 row28))

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 18 151 1 [] 973341237225 1934168996928 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 18 151 1 [] 973341237225 1934168996928 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 18 151 1 [] 145027844346525 288191267078400 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 18 151 1 [] 145027844346525 288191267078400 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 151 1 [(149,1,false)] 43842225 86536128 = true := by
  rw [slots]
  refine next_exp block25 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row33 : Tile (screen (nextPrime 18 0 398481983025 792014932800) 151 208 = true) := ⟨by decide +kernel⟩
lemma row33 : screen (nextPrime 18 0 398481983025 792014932800) 151 208 = true := tile_row33.h

set_option maxHeartbeats 6400000 in
def tile_row34 : Tile (screen (nextPrime 18 0 398481983025 792014932800) 359 125 = true) := ⟨by decide +kernel⟩
lemma row34 : screen (nextPrime 18 0 398481983025 792014932800) 359 125 = true := tile_row34.h

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 151 1 [] 398481983025 792014932800 = true := by
  rw [slots]
  exact many_cert (L:=483) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=208) (n:=125) row33 row34)

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 18 151 1 [] 59373815470725 118015505086752 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 18 151 1 [] 59373815470725 118015505086752 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 151 1 [(149,1,false)] 2674375725 5280099552 = true := by
  rw [slots]
  refine next_exp block32 ?_
  refine next_exp block35 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 18 151 1 [(149,1,false)] 163136919225 322087468416 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 18 151 1 [(149,1,false)] 163136919225 322087468416 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 18 151 1 [(149,1,false)] 9951352072725 19647336969120 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 18 151 1 [(149,1,false)] 9951352072725 19647336969120 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 151 1 [(61,1,false),(149,1,false)] 718725 1395744 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block31 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row41 : Tile (screen (nextPrime 18 0 241702186425 480284736000) 151 160 = true) := ⟨by decide +kernel⟩
lemma row41 : screen (nextPrime 18 0 241702186425 480284736000) 151 160 = true := tile_row41.h

set_option maxHeartbeats 6400000 in
def tile_row42 : Tile (screen (nextPrime 18 0 241702186425 480284736000) 311 154 = true) := ⟨by decide +kernel⟩
lemma row42 : screen (nextPrime 18 0 241702186425 480284736000) 311 154 = true := tile_row42.h

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 151 1 [] 241702186425 480284736000 = true := by
  rw [slots]
  exact many_cert (L:=464) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=160) (n:=154) row41 row42)

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 18 151 1 [] 36013625777325 71565627562240 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 18 151 1 [] 36013625777325 71565627562240 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 151 1 [(149,1,false)] 1622162325 3201898240 = true := by
  rw [slots]
  refine next_exp block40 ?_
  refine next_exp block43 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 18 151 1 [(149,1,false)] 98951901825 195367436160 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 18 151 1 [(149,1,false)] 98951901825 195367436160 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 18 151 1 [(149,1,false)] 6036066011325 11917465249280 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 18 151 1 [(149,1,false)] 6036066011325 11917465249280 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 151 1 [(61,1,false),(149,1,false)] 26592825 51643520 = true := by
  rw [slots]
  refine next_exp block39 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 18 151 1 [(61,1,false),(149,1,false)] 983934525 1910811232 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 18 151 1 [(61,1,false),(149,1,false)] 983934525 1910811232 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 18 151 1 [(61,1,false),(149,1,false)] 36405577425 70700016576 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 18 151 1 [(61,1,false),(149,1,false)] 36405577425 70700016576 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 18 151 1 [(61,1,false),(149,1,false)] 1347006364725 2615900614304 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 18 151 1 [(61,1,false),(149,1,false)] 1347006364725 2615900614304 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 18 151 1 [(61,1,false),(149,1,false)] 49839235494825 96788322730240 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 18 151 1 [(61,1,false),(149,1,false)] 49839235494825 96788322730240 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 151 1 [(37,1,false),(61,1,false),(149,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block23 ?_
  refine next_exp block38 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 151 1 [(7,1,true),(37,1,false),(61,1,false),(149,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 151 1 [(5,2,true),(7,1,true),(37,1,false),(61,1,false),(149,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all490 : slots 18 151 1 [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(149,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(149,1,false)] 151 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 151 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (37:ℕ)^t3 * (61:ℕ)^t4 * (149:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(151^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (149:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all490 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=149) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 149 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=61) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 151 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega))).mul_left (cp (p:=149) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 37) (dvd_refl 176553825) res37 (by decide : 0 < (176553825:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 149) dm4 res149 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 37 1 t3 le3,factor 61 1 t4 le4,factor 149 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 151) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part6

namespace Part7

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 37, 61, 75, 105, 111, 157, 175, 183, 185, 259, 305, 427, 471, 525, 555, 777, 785, 915, 925, 1099, 1281, 1295, 1525, 2135, 2257, 2355, 2775, 3297, 3885, 3925, 4575, 5495, 5809, 6405, 6475, 6771, 9577, 10675, 11285, 11775, 15799, 16485, 17427, 19425, 27475, 28731, 29045, 32025, 33855, 40663, 47397, 47885, 56425, 67039, 78995, 82425, 87135, 121989, 143655, 145225, 169275, 201117, 203315, 236985, 239425, 335195, 354349, 394975, 435675, 609945, 718275, 1005585, 1016575, 1063047, 1184925, 1675975, 1771745, 2480443, 3049725, 5027925, 5315235, 7441329, 8858725, 12402215, 26576175, 37206645, 62011075]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 186033225 :=
  checked small middle 18 (186033225/2) 42 186033225 (by decide +kernel) (by decide +kernel)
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


lemma res37 : Rep 186033225 37 54 :=
  rep_checked 186033225 37 54 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 39, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 15, 16, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 186033225 61 78 :=
  rep_checked 186033225 61 78 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 63, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 75, 15, 16, 78, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res157 : Rep 186033225 157 174 :=
  rep_checked 186033225 157 174 [1, 3, 5, 7, 15, 21, 25, 35, 37, 61] (fun i => ([0, 1, 159, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 171, 15, 16, 174, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 18 0 186033225 369270016) 159 80 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 18 0 186033225 369270016) 159 80 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 18 0 186033225 369270016) 239 161 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 18 0 186033225 369270016) 239 161 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 159 1 [] 186033225 369270016 = true := by
  rw [slots]
  exact many_cert (L:=399) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=80) (n:=161) row7 row8)

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 18 159 1 [] 29207216325 57977729664 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 18 159 1 [] 29207216325 57977729664 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 18 159 1 [] 4585532963025 9102505894400 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 18 159 1 [] 4585532963025 9102505894400 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 159 1 [(157,1,false)] 1184925 2337152 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row13 : Tile (screen (nextPrime 18 0 11348026725 22531426944) 159 152 = true) := ⟨by decide +kernel⟩
lemma row13 : screen (nextPrime 18 0 11348026725 22531426944) 159 152 = true := tile_row13.h

set_option maxHeartbeats 6400000 in
def tile_row14 : Tile (screen (nextPrime 18 0 11348026725 22531426944) 311 103 = true) := ⟨by decide +kernel⟩
lemma row14 : screen (nextPrime 18 0 11348026725 22531426944) 311 103 = true := tile_row14.h

set_option maxHeartbeats 6400000 in
lemma block12 : slots 18 159 1 [] 11348026725 22531426944 = true := by
  rw [slots]
  exact many_cert (L:=413) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=152) (n:=103) row13 row14)

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 18 159 1 [] 1781640195825 3537576634176 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 18 159 1 [] 1781640195825 3537576634176 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
lemma block11 : slots 18 159 1 [(157,1,false)] 72280425 142603968 = true := by
  rw [slots]
  refine next_exp block12 ?_
  refine next_exp block15 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 18 159 1 [(157,1,false)] 4409105925 8698879744 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 18 159 1 [(157,1,false)] 4409105925 8698879744 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 18 159 1 [(157,1,false)] 268955461425 530631702080 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 18 159 1 [(157,1,false)] 268955461425 530631702080 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 18 159 1 [(157,1,false)] 16406283146925 32368533864576 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 18 159 1 [(157,1,false)] 16406283146925 32368533864576 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 159 1 [(61,1,false),(157,1,false)] 19425 37696 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block11 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row22 : Tile (screen (nextPrime 18 0 6883229325 13672708224) 159 80 = true) := ⟨by decide +kernel⟩
lemma row22 : screen (nextPrime 18 0 6883229325 13672708224) 159 80 = true := tile_row22.h

set_option maxHeartbeats 6400000 in
def tile_row23 : Tile (screen (nextPrime 18 0 6883229325 13672708224) 239 202 = true) := ⟨by decide +kernel⟩
lemma row23 : screen (nextPrime 18 0 6883229325 13672708224) 239 202 = true := tile_row23.h

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 159 1 [] 6883229325 13672708224 = true := by
  rw [slots]
  exact many_cert (L:=440) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=80) (n:=202) row22 row23)

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 18 159 1 [] 1080667004025 2146701727296 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 18 159 1 [] 1080667004025 2146701727296 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 18 159 1 [] 169664719631925 337032257721600 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 18 159 1 [] 169664719631925 337032257721600 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
lemma block20 : slots 18 159 1 [(157,1,false)] 43842225 86536128 = true := by
  rw [slots]
  refine next_exp block21 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 18 159 1 [(157,1,false)] 2674375725 5280099552 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 18 159 1 [(157,1,false)] 2674375725 5280099552 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 18 159 1 [(157,1,false)] 163136919225 322087468416 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 18 159 1 [(157,1,false)] 163136919225 322087468416 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 18 159 1 [(157,1,false)] 9951352072725 19647336969120 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 18 159 1 [(157,1,false)] 9951352072725 19647336969120 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
lemma block19 : slots 18 159 1 [(61,1,false),(157,1,false)] 718725 1395744 = true := by
  rw [slots]
  refine next_exp block20 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 18 159 1 [(157,1,false)] 1622162325 3201898240 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 18 159 1 [(157,1,false)] 1622162325 3201898240 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 18 159 1 [(157,1,false)] 98951901825 195367436160 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 18 159 1 [(157,1,false)] 98951901825 195367436160 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 18 159 1 [(157,1,false)] 6036066011325 11917465249280 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 18 159 1 [(157,1,false)] 6036066011325 11917465249280 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 159 1 [(61,1,false),(157,1,false)] 26592825 51643520 = true := by
  rw [slots]
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 18 159 1 [(61,1,false),(157,1,false)] 983934525 1910811232 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 18 159 1 [(61,1,false),(157,1,false)] 983934525 1910811232 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 18 159 1 [(61,1,false),(157,1,false)] 36405577425 70700016576 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 18 159 1 [(61,1,false),(157,1,false)] 36405577425 70700016576 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 18 159 1 [(61,1,false),(157,1,false)] 1347006364725 2615900614304 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 18 159 1 [(61,1,false),(157,1,false)] 1347006364725 2615900614304 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 18 159 1 [(61,1,false),(157,1,false)] 49839235494825 96788322730240 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 18 159 1 [(61,1,false),(157,1,false)] 49839235494825 96788322730240 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 159 1 [(37,1,false),(61,1,false),(157,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block19 ?_
  refine next_exp block29 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 159 1 [(7,1,true),(37,1,false),(61,1,false),(157,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 159 1 [(5,2,true),(7,1,true),(37,1,false),(61,1,false),(157,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all490 : slots 18 159 1 [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(157,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(157,1,false)] 159 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 159 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (37:ℕ)^t3 * (61:ℕ)^t4 * (157:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(159^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (157:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all490 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=157) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 157 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=61) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 159 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega))).mul_left (cp (p:=157) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 37) (dvd_refl 186033225) res37 (by decide : 0 < (186033225:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 157) dm4 res157 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 37 1 t3 le3,factor 61 1 t4 le4,factor 157 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 159) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part7

namespace Part8

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 37, 61, 75, 105, 111, 163, 175, 183, 185, 259, 305, 427, 489, 525, 555, 777, 815, 915, 925, 1141, 1281, 1295, 1525, 2135, 2257, 2445, 2775, 3423, 3885, 4075, 4575, 5705, 6031, 6405, 6475, 6771, 9943, 10675, 11285, 12225, 15799, 17115, 18093, 19425, 28525, 29829, 30155, 32025, 33855, 42217, 47397, 49715, 56425, 69601, 78995, 85575, 90465, 126651, 149145, 150775, 169275, 208803, 211085, 236985, 248575, 348005, 367891, 394975, 452325, 633255, 745725, 1044015, 1055425, 1103673, 1184925, 1740025, 1839455, 2575237, 3166275, 5220075, 5518365, 7725711, 9197275, 12876185, 27591825, 38628555, 64380925]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 193142775 :=
  checked small middle 18 (193142775/2) 42 193142775 (by decide +kernel) (by decide +kernel)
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


lemma res37 : Rep 193142775 37 54 :=
  rep_checked 193142775 37 54 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 39, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 15, 16, 54, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 193142775 61 78 :=
  rep_checked 193142775 61 78 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 63, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 75, 15, 16, 78, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res163 : Rep 193142775 163 180 :=
  rep_checked 193142775 163 180 [1, 3, 5, 7, 15, 21, 25, 35, 37, 61] (fun i => ([0, 1, 165, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 177, 15, 16, 180, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 18 0 193142775 383292928) 165 116 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 18 0 193142775 383292928) 165 116 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 18 0 193142775 383292928) 281 107 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 18 0 193142775 383292928) 281 107 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 165 1 [] 193142775 383292928 = true := by
  rw [slots]
  exact many_cert (L:=387) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=116) (n:=107) row7 row8)

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 18 165 1 [] 31482272325 62479084416 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 18 165 1 [] 31482272325 62479084416 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 18 165 1 [] 5131610388975 10184093096960 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 18 165 1 [] 5131610388975 10184093096960 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 165 1 [(163,1,false)] 1184925 2337152 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 18 165 1 [] 11781709275 23387050752 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 18 165 1 [] 11781709275 23387050752 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 18 165 1 [] 1920418611825 3812231876544 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 18 165 1 [] 1920418611825 3812231876544 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
lemma block11 : slots 18 165 1 [(163,1,false)] 72280425 142603968 = true := by
  rw [slots]
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 18 165 1 [(163,1,false)] 4409105925 8698879744 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 18 165 1 [(163,1,false)] 4409105925 8698879744 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 18 165 1 [(163,1,false)] 268955461425 530631702080 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 18 165 1 [(163,1,false)] 268955461425 530631702080 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 18 165 1 [(163,1,false)] 16406283146925 32368533864576 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 18 165 1 [(163,1,false)] 16406283146925 32368533864576 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 165 1 [(61,1,false),(163,1,false)] 19425 37696 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block11 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (screen (nextPrime 18 0 7146282675 14191924992) 165 128 = true) := ⟨by decide +kernel⟩
lemma row20 : screen (nextPrime 18 0 7146282675 14191924992) 165 128 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
def tile_row21 : Tile (screen (nextPrime 18 0 7146282675 14191924992) 293 134 = true) := ⟨by decide +kernel⟩
lemma row21 : screen (nextPrime 18 0 7146282675 14191924992) 293 134 = true := tile_row21.h

set_option maxHeartbeats 6400000 in
lemma block19 : slots 18 165 1 [] 7146282675 14191924992 = true := by
  rw [slots]
  exact many_cert (L:=426) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=128) (n:=134) row20 row21)

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 18 165 1 [] 1164844076025 2313370309824 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 18 165 1 [] 1164844076025 2313370309824 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 18 165 1 [] 189869584392075 377079447037440 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 18 165 1 [] 189869584392075 377079447037440 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
lemma block18 : slots 18 165 1 [(163,1,false)] 43842225 86536128 = true := by
  rw [slots]
  refine next_exp block19 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 18 165 1 [(163,1,false)] 2674375725 5280099552 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 18 165 1 [(163,1,false)] 2674375725 5280099552 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 18 165 1 [(163,1,false)] 163136919225 322087468416 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 18 165 1 [(163,1,false)] 163136919225 322087468416 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 18 165 1 [(163,1,false)] 9951352072725 19647336969120 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 18 165 1 [(163,1,false)] 9951352072725 19647336969120 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
lemma block17 : slots 18 165 1 [(61,1,false),(163,1,false)] 718725 1395744 = true := by
  rw [slots]
  refine next_exp block18 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 18 165 1 [(61,1,false),(163,1,false)] 26592825 51643520 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 18 165 1 [(61,1,false),(163,1,false)] 26592825 51643520 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 18 165 1 [(61,1,false),(163,1,false)] 983934525 1910811232 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 18 165 1 [(61,1,false),(163,1,false)] 983934525 1910811232 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 18 165 1 [(61,1,false),(163,1,false)] 36405577425 70700016576 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 18 165 1 [(61,1,false),(163,1,false)] 36405577425 70700016576 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 18 165 1 [(61,1,false),(163,1,false)] 1347006364725 2615900614304 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 18 165 1 [(61,1,false),(163,1,false)] 1347006364725 2615900614304 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 18 165 1 [(61,1,false),(163,1,false)] 49839235494825 96788322730240 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 18 165 1 [(61,1,false),(163,1,false)] 49839235494825 96788322730240 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 165 1 [(37,1,false),(61,1,false),(163,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block17 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 165 1 [(7,1,true),(37,1,false),(61,1,false),(163,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 165 1 [(5,2,true),(7,1,true),(37,1,false),(61,1,false),(163,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all490 : slots 18 165 1 [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(163,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(163,1,false)] 165 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 165 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (37:ℕ)^t3 * (61:ℕ)^t4 * (163:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(165^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (163:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all490 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=163) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 163 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=61) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 165 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega))).mul_left (cp (p:=163) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 37) (dvd_refl 193142775) res37 (by decide : 0 < (193142775:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 163) dm4 res163 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 37 1 t3 le3,factor 61 1 t4 le4,factor 163 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 165) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part8

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  change (Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(103,1,false)] 105 3 ∧
    Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(127,1,false)] 129 3 ∧
    Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false),(151,1,false)] 153 3 ∧
    Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)] 165 4) → Close [(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)] 103 4
  rintro ⟨h0,h1,h2,h3⟩
  exact (firstCut (p:=103) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) h0 (noPrime (K:=105) (L:=107) (by decide +kernel) (firstCut (p:=107) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) Part0.result (firstCut (p:=109) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) Part1.result (noPrime (K:=111) (L:=113) (by decide +kernel) (firstCut (p:=113) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) Part2.result (noPrime (K:=115) (L:=127) (by decide +kernel) (firstCut (p:=127) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) h1 (noPrime (K:=129) (L:=131) (by decide +kernel) (firstCut (p:=131) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) Part3.result (noPrime (K:=133) (L:=137) (by decide +kernel) (firstCut (p:=137) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) Part4.result (firstCut (p:=139) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) Part5.result (noPrime (K:=141) (L:=149) (by decide +kernel) (firstCut (p:=149) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) Part6.result (firstCut (p:=151) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) h2 (noPrime (K:=153) (L:=157) (by decide +kernel) (firstCut (p:=157) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) Part7.result (noPrime (K:=159) (L:=163) (by decide +kernel) (firstCut (p:=163) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(37,1,false),(61,1,false)]) (by decide) Part8.result h3))))))))))))))))))))
