import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
def middle : List ℕ := [31, 37, 57, 63, 81, 87, 93, 111, 133, 171, 189, 203, 217, 259, 261, 279, 333, 399, 513, 551, 567, 589, 609, 651, 703, 777, 783, 837, 899, 999, 1073, 1147, 1197, 1539, 1653, 1767, 1827, 1953, 2109, 2331, 2349, 2511, 2697, 2997, 3219, 3441, 3591, 3857, 4123, 4921, 4959, 5301, 5481, 5859, 6293, 6327, 6993, 7511, 8029, 8091, 9657, 10323, 10773, 11571, 12369, 14763, 14877, 15903, 16443, 17081, 17577, 18879, 18981, 20387, 20979, 21793, 22533, 24087, 24273, 28971, 30969, 33263, 34713, 37107, 44289, 44631, 47709, 51243, 56637, 56943, 61161, 65379, 67599, 72261, 72819, 86913, 92907, 99789, 104139, 111321, 119567, 132867, 142709, 152551, 153729, 169911, 183483, 196137, 202797, 216783, 232841, 299367, 312417, 333963, 358701, 398601, 428127, 457653, 461187, 509733, 550449, 588411, 608391, 631997, 650349, 698523, 898101, 1076103, 1284381, 1372959, 1383561, 1651347, 1765233, 1895991, 2095569, 2694303, 3228309, 3853143, 4118877, 4423979, 5687973, 6286707, 9684927, 11559429, 12356631, 13271937, 17063919, 18860121, 39815811, 51191757, 119447433]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 358342299 :=
  checked small middle 19 (358342299/2) 79 358342299 (by decide +kernel) (by decide +kernel)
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


lemma res19 : Rep 358342299 19 37 :=
  rep_checked 358342299 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 358342299 29 47 :=
  rep_checked 358342299 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 358342299 31 76 :=
  rep_checked 358342299 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 358342299 37 79 :=
  rep_checked 358342299 37 79 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 39, 3, 4, 79, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 358342299 706252800) 39 88 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 358342299 706252800) 39 88 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 19 0 358342299 706252800) 127 80 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 19 0 358342299 706252800) 127 80 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 39 1 [] 358342299 706252800 = true := by
  rw [slots]
  exact many_cert (L:=206) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=88) (n:=80) row7 row8)

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 19 39 1 [] 13258665063 26149939200 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 19 39 1 [] 13258665063 26149939200 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 19 39 1 [] 490570607331 967566336000 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 19 39 1 [] 490570607331 967566336000 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 19 39 1 [] 18151112471247 35799973017600 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 19 39 1 [] 18151112471247 35799973017600 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 19 39 1 [] 671591161436139 1324599020236800 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 19 39 1 [] 671591161436139 1324599020236800 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 39 1 [(37,1,false)] 9684927 18585600 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row15 : Tile (screen (nextPrime 19 0 11108611269 21915907200) 39 40 = true) := ⟨by decide +kernel⟩
lemma row15 : screen (nextPrime 19 0 11108611269 21915907200) 39 40 = true := tile_row15.h

set_option maxHeartbeats 6400000 in
def tile_row16 : Tile (screen (nextPrime 19 0 11108611269 21915907200) 79 143 = true) := ⟨by decide +kernel⟩
lemma row16 : screen (nextPrime 19 0 11108611269 21915907200) 79 143 = true := tile_row16.h

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 39 1 [] 11108611269 21915907200 = true := by
  rw [slots]
  exact many_cert (L:=221) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=40) (n:=143) row15 row16)

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 19 39 1 [] 411018616953 811465300800 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 19 39 1 [] 411018616953 811465300800 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 19 39 1 [] 15207688827261 30024792864000 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 19 39 1 [] 15207688827261 30024792864000 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 39 1 [] 562684486608657 1110917912702400 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 39 1 [] 562684486608657 1110917912702400 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 39 1 [(37,1,false)] 300232737 576734400 = true := by
  rw [slots]
  refine next_exp block14 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 19 39 1 [(37,1,false)] 9307214847 17879347200 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 19 39 1 [(37,1,false)] 9307214847 17879347200 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 39 1 [(37,1,false)] 288523660257 554260344000 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 39 1 [(37,1,false)] 288523660257 554260344000 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 39 1 [(37,1,false)] 8944233467967 17182071244800 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 39 1 [(37,1,false)] 8944233467967 17182071244800 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 19 39 1 [(37,1,false)] 277271237506977 532644209169600 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 19 39 1 [(37,1,false)] 277271237506977 532644209169600 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 19 39 1 [(37,1,false)] 8595408362716287 16511970484838400 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 19 39 1 [(37,1,false)] 8595408362716287 16511970484838400 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 39 1 [(31,1,false),(37,1,false)] 312417 580800 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block13 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 19 39 1 [] 10391926671 20504872960 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 19 39 1 [] 10391926671 20504872960 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 19 39 1 [] 384501286827 759219901440 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 19 39 1 [] 384501286827 759219901440 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 19 39 1 [] 14226547612599 28091675955200 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 19 39 1 [] 14226547612599 28091675955200 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 19 39 1 [] 526382261666163 1039392549944320 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 19 39 1 [] 526382261666163 1039392549944320 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 39 1 [(37,1,false)] 280862883 539601920 = true := by
  rw [slots]
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 19 39 1 [(37,1,false)] 8706749373 16744522080 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 19 39 1 [(37,1,false)] 8706749373 16744522080 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 19 39 1 [(37,1,false)] 269909230563 519097047040 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 19 39 1 [(37,1,false)] 269909230563 519097047040 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 19 39 1 [(37,1,false)] 8367186147453 16092025320800 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 19 39 1 [(37,1,false)] 8367186147453 16092025320800 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 19 39 1 [(37,1,false)] 259382770571043 498852801807360 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 19 39 1 [(37,1,false)] 259382770571043 498852801807360 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 39 1 [(37,1,false)] 8040865887702333 15464436872890720 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 39 1 [(37,1,false)] 8040865887702333 15464436872890720 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 39 1 [(31,1,false),(37,1,false)] 9060093 16862560 = true := by
  rw [slots]
  refine next_exp block26 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 19 39 1 [(37,1,false)] 8145023607 15649075200 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 19 39 1 [(37,1,false)] 8145023607 15649075200 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 39 1 [(37,1,false)] 252495731817 485610364800 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 39 1 [(37,1,false)] 252495731817 485610364800 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 19 39 1 [(37,1,false)] 7827367686327 15054410342400 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 19 39 1 [(37,1,false)] 7827367686327 15054410342400 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 19 39 1 [(37,1,false)] 242648398276137 466687209648000 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 19 39 1 [(37,1,false)] 242648398276137 466687209648000 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 19 39 1 [(37,1,false)] 7522100346560247 14467303988121600 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 19 39 1 [(37,1,false)] 7522100346560247 14467303988121600 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 39 1 [(31,1,false),(37,1,false)] 262742697 489033600 = true := by
  rw [slots]
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 7619538213 14181993760 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 19 39 1 [(31,1,false),(37,1,false)] 7619538213 14181993760 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 220966608177 411277838400 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 19 39 1 [(31,1,false),(37,1,false)] 220966608177 411277838400 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 6408031637133 11927057332960 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 19 39 1 [(31,1,false),(37,1,false)] 6408031637133 11927057332960 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 185832917476857 345884662675200 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 19 39 1 [(31,1,false),(37,1,false)] 185832917476857 345884662675200 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 5389154606828853 10030655217600160 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 19 39 1 [(31,1,false),(37,1,false)] 5389154606828853 10030655217600160 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 10773 19360 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block25 ?_
  refine next_exp block36 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row51 : Tile (screen (nextPrime 19 0 6808503681 13454115840) 39 50 = true) := ⟨by decide +kernel⟩
lemma row51 : screen (nextPrime 19 0 6808503681 13454115840) 39 50 = true := tile_row51.h

set_option maxHeartbeats 6400000 in
def tile_row52 : Tile (screen (nextPrime 19 0 6808503681 13454115840) 89 162 = true) := ⟨by decide +kernel⟩
lemma row52 : screen (nextPrime 19 0 6808503681 13454115840) 89 162 = true := tile_row52.h

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 39 1 [] 6808503681 13454115840 = true := by
  rw [slots]
  exact many_cert (L:=250) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=50) (n:=162) row51 row52)

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 19 39 1 [] 251914636197 498156341760 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 19 39 1 [] 251914636197 498156341760 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 19 39 1 [] 9320841539289 18432138700800 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 19 39 1 [] 9320841539289 18432138700800 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 19 39 1 [] 344871136953693 681989485985280 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 19 39 1 [] 344871136953693 681989485985280 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 19 39 1 [] 12760232067286641 25233611335511040 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 19 39 1 [] 12760232067286641 25233611335511040 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 39 1 [(37,1,false)] 184013613 354055680 = true := by
  rw [slots]
  refine next_exp block50 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 19 39 1 [] 211063614111 417498032160 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 19 39 1 [] 211063614111 417498032160 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 19 39 1 [] 7809353722107 15458413980240 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 19 39 1 [] 7809353722107 15458413980240 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 19 39 1 [] 288946087717959 571972304059200 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 19 39 1 [] 288946087717959 571972304059200 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 19 39 1 [] 10691005245564483 21162986236980720 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 19 39 1 [] 10691005245564483 21162986236980720 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 39 1 [(37,1,false)] 5704422003 10986790320 = true := by
  rw [slots]
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 19 39 1 [(37,1,false)] 176837082093 340601564160 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 19 39 1 [(37,1,false)] 176837082093 340601564160 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 19 39 1 [(37,1,false)] 5481949544883 10558659553200 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 19 39 1 [(37,1,false)] 5481949544883 10558659553200 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 19 39 1 [(37,1,false)] 169940435891373 327318457213440 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 19 39 1 [(37,1,false)] 169940435891373 327318457213440 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 19 39 1 [(37,1,false)] 5268153512632563 10146872184680880 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 19 39 1 [(37,1,false)] 5268153512632563 10146872184680880 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 39 1 [(31,1,false),(37,1,false)] 5935923 11064240 = true := by
  rw [slots]
  refine next_exp block49 ?_
  refine next_exp block57 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 19 39 1 [] 197446606749 390617829888 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 19 39 1 [] 197446606749 390617829888 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 19 39 1 [] 7305524449713 14463139122432 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 19 39 1 [] 7305524449713 14463139122432 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 19 39 1 [] 270304404639381 535146426946560 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 19 39 1 [] 270304404639381 535146426946560 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 19 39 1 [] 10001262971657097 19800428076439296 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 19 39 1 [] 10001262971657097 19800428076439296 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 39 1 [(37,1,false)] 5336394777 10279416576 = true := by
  rw [slots]
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 19 39 1 [(37,1,false)] 165428238087 318983145624 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 19 39 1 [(37,1,false)] 165428238087 318983145624 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 19 39 1 [(37,1,false)] 5128275380697 9888798746112 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 19 39 1 [(37,1,false)] 5128275380697 9888798746112 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 19 39 1 [(37,1,false)] 158976536801607 306553082361240 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 19 39 1 [(37,1,false)] 158976536801607 306553082361240 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 19 39 1 [(37,1,false)] 4928272640849817 9503145874430208 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 19 39 1 [(37,1,false)] 4928272640849817 9503145874430208 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 39 1 [(31,1,false),(37,1,false)] 172141767 321231768 = true := by
  rw [slots]
  refine next_exp block67 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 4992111243 9316090080 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 19 39 1 [(31,1,false),(37,1,false)] 4992111243 9316090080 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 144771226047 270166981128 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 19 39 1 [(31,1,false),(37,1,false)] 144771226047 270166981128 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 4198365555363 7834842821520 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 19 39 1 [(31,1,false),(37,1,false)] 4198365555363 7834842821520 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
def tile_block79 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 121752601105527 227210442192888 = true) := ⟨by decide +kernel⟩
lemma block79 : slots 19 39 1 [(31,1,false),(37,1,false)] 121752601105527 227210442192888 = true := tile_block79.h

set_option maxHeartbeats 6400000 in
def tile_block80 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 3530825432060283 6589102823962560 = true) := ⟨by decide +kernel⟩
lemma block80 : slots 19 39 1 [(31,1,false),(37,1,false)] 3530825432060283 6589102823962560 = true := tile_block80.h

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 204687 368808 = true := by
  rw [slots]
  refine next_exp block48 ?_
  refine next_exp block66 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block84 : Tile (slots 19 39 1 [] 129361569939 255663513600 = true) := ⟨by decide +kernel⟩
lemma block84 : slots 19 39 1 [] 129361569939 255663513600 = true := tile_block84.h

set_option maxHeartbeats 6400000 in
def tile_block85 : Tile (slots 19 39 1 [] 4786378087743 9466277990400 = true) := ⟨by decide +kernel⟩
lemma block85 : slots 19 39 1 [] 4786378087743 9466277990400 = true := tile_block85.h

set_option maxHeartbeats 6400000 in
def tile_block86 : Tile (slots 19 39 1 [] 177095989246491 350259013632000 = true) := ⟨by decide +kernel⟩
lemma block86 : slots 19 39 1 [] 177095989246491 350259013632000 = true := tile_block86.h

set_option maxHeartbeats 6400000 in
def tile_block87 : Tile (slots 19 39 1 [] 6552551602120167 12959590232371200 = true) := ⟨by decide +kernel⟩
lemma block87 : slots 19 39 1 [] 6552551602120167 12959590232371200 = true := tile_block87.h

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 39 1 [(37,1,false)] 3496258647 6727987200 = true := by
  rw [slots]
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  refine next_exp block87 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block88 : Tile (slots 19 39 1 [(37,1,false)] 108384018057 208777852800 = true) := ⟨by decide +kernel⟩
lemma block88 : slots 19 39 1 [(37,1,false)] 108384018057 208777852800 = true := tile_block88.h

set_option maxHeartbeats 6400000 in
def tile_block89 : Tile (slots 19 39 1 [(37,1,false)] 3359904559767 6472323686400 = true) := ⟨by decide +kernel⟩
lemma block89 : slots 19 39 1 [(37,1,false)] 3359904559767 6472323686400 = true := tile_block89.h

set_option maxHeartbeats 6400000 in
def tile_block90 : Tile (slots 19 39 1 [(37,1,false)] 104157041352777 200642244528000 = true) := ⟨by decide +kernel⟩
lemma block90 : slots 19 39 1 [(37,1,false)] 104157041352777 200642244528000 = true := tile_block90.h

set_option maxHeartbeats 6400000 in
def tile_block91 : Tile (slots 19 39 1 [(37,1,false)] 3228868281936087 6219909790617600 = true) := ⟨by decide +kernel⟩
lemma block91 : slots 19 39 1 [(37,1,false)] 3228868281936087 6219909790617600 = true := tile_block91.h

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 39 1 [(31,1,false),(37,1,false)] 112782537 210249600 = true := by
  rw [slots]
  refine next_exp block83 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block92 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 3270693573 6104246720 = true) := ⟨by decide +kernel⟩
lemma block92 : slots 19 39 1 [(31,1,false),(37,1,false)] 3270693573 6104246720 = true := tile_block92.h

set_option maxHeartbeats 6400000 in
def tile_block93 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 94850113617 177030163200 = true) := ⟨by decide +kernel⟩
lemma block93 : slots 19 39 1 [(31,1,false),(37,1,false)] 94850113617 177030163200 = true := tile_block93.h

set_option maxHeartbeats 6400000 in
def tile_block94 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 2750653294893 5133881741120 = true) := ⟨by decide +kernel⟩
lemma block94 : slots 19 39 1 [(31,1,false),(37,1,false)] 2750653294893 5133881741120 = true := tile_block94.h

set_option maxHeartbeats 6400000 in
def tile_block95 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 79768945551897 148882577500800 = true) := ⟨by decide +kernel⟩
lemma block95 : slots 19 39 1 [(31,1,false),(37,1,false)] 79768945551897 148882577500800 = true := tile_block95.h

set_option maxHeartbeats 6400000 in
def tile_block96 : Tile (slots 19 39 1 [(31,1,false),(37,1,false)] 2313299421005013 4317594754531520 = true) := ⟨by decide +kernel⟩
lemma block96 : slots 19 39 1 [(31,1,false),(37,1,false)] 2313299421005013 4317594754531520 = true := tile_block96.h

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 3889053 7008320 = true := by
  rw [slots]
  refine next_exp block82 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block97 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 73892007 133159048 = true) := ⟨by decide +kernel⟩
lemma block97 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 73892007 133159048 = true := tile_block97.h

set_option maxHeartbeats 6400000 in
def tile_block98 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 1403948133 2530022880 = true) := ⟨by decide +kernel⟩
lemma block98 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 1403948133 2530022880 = true := tile_block98.h

set_option maxHeartbeats 6400000 in
def tile_block99 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 26675014527 48070435688 = true) := ⟨by decide +kernel⟩
lemma block99 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 26675014527 48070435688 = true := tile_block99.h

set_option maxHeartbeats 6400000 in
def tile_block100 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 506825276013 913338279040 = true) := ⟨by decide +kernel⟩
lemma block100 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 506825276013 913338279040 = true := tile_block100.h

set_option maxHeartbeats 6400000 in
def tile_block101 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 9629680244247 17353427302728 = true) := ⟨by decide +kernel⟩
lemma block101 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 9629680244247 17353427302728 = true := tile_block101.h

set_option maxHeartbeats 6400000 in
def tile_block102 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 182963924640693 329715118752800 = true) := ⟨by decide +kernel⟩
lemma block102 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 182963924640693 329715118752800 = true := tile_block102.h

set_option maxHeartbeats 6400000 in
def tile_block103 : Tile (slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 3476314568173167 6264587256304168 = true) := ⟨by decide +kernel⟩
lemma block103 : slots 19 39 1 [(29,1,false),(31,1,false),(37,1,false)] 3476314568173167 6264587256304168 = true := tile_block103.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 39 1 [(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 567 968 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block47 ?_
  refine next_exp block81 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  refine next_exp block101 ?_
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 39 1 [(7,1,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 81 121 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 39 1 [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 39 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (37:ℕ)^t5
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
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=37) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 37 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=37) t5 hx (by decide) (by omega)))
  obtain ⟨den2,dm2,po2⟩ := lift_dense start (by decide : 1 < 19) (dvd_refl 358342299) res19 (by decide : 0 < (358342299:ℕ)) (by decide +kernel) (t2-1)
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
def middle : List ℕ := [31, 41, 57, 63, 81, 87, 93, 123, 133, 171, 189, 203, 217, 261, 279, 287, 369, 399, 513, 551, 567, 589, 609, 651, 779, 783, 837, 861, 899, 1107, 1189, 1197, 1271, 1539, 1653, 1767, 1827, 1953, 2337, 2349, 2511, 2583, 2697, 3321, 3567, 3591, 3813, 3857, 4123, 4959, 5301, 5453, 5481, 5859, 6293, 7011, 7749, 8091, 8323, 8897, 10701, 10773, 11439, 11571, 12369, 14877, 15903, 16359, 16443, 17081, 17577, 18879, 21033, 22591, 23247, 24149, 24273, 24969, 26691, 32103, 34317, 34713, 36859, 37107, 44631, 47709, 49077, 51243, 56637, 63099, 67773, 72447, 72819, 74907, 80073, 96309, 102951, 104139, 110577, 111321, 119567, 147231, 153729, 158137, 169043, 169911, 203319, 217341, 224721, 240219, 258013, 312417, 331731, 333963, 358701, 441693, 461187, 474411, 507129, 509733, 609957, 652023, 674163, 700321, 720657, 774039, 995193, 1076103, 1383561, 1423233, 1521387, 1829871, 1956069, 2100963, 2322117, 2985579, 3228309, 4269699, 4564161, 4902247, 6302889, 6966351, 9684927, 12809097, 13692483, 14706741, 18908667, 20899053, 44120223, 56726001, 132360669]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 397082007 :=
  checked small middle 19 (397082007/2) 79 397082007 (by decide +kernel) (by decide +kernel)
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


lemma res19 : Rep 397082007 19 37 :=
  rep_checked 397082007 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 397082007 29 47 :=
  rep_checked 397082007 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 397082007 31 76 :=
  rep_checked 397082007 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 397082007 41 59 :=
  rep_checked 397082007 41 59 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 397082007 780595200) 43 28 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 397082007 780595200) 43 28 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 19 0 397082007 780595200) 71 105 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 19 0 397082007 780595200) 71 105 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 43 1 [] 397082007 780595200 = true := by
  rw [slots]
  exact many_cert (L:=175) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=105) row7 row8)

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 19 43 1 [] 16280362287 32022988800 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 19 43 1 [] 16280362287 32022988800 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 19 43 1 [] 667494853767 1312961126400 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 19 43 1 [] 667494853767 1312961126400 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 19 43 1 [] 27367289004447 53831424768000 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 19 43 1 [] 27367289004447 53831424768000 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 19 43 1 [] 1122058849182327 2207088434073600 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 19 43 1 [] 1122058849182327 2207088434073600 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 43 1 [(41,1,false)] 9684927 18585600 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 19 43 1 [] 12309542217 24222844800 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 19 43 1 [] 12309542217 24222844800 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 19 43 1 [] 504691230897 993713371200 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 19 43 1 [] 504691230897 993713371200 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 19 43 1 [] 20692340466777 40742824953600 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 19 43 1 [] 20692340466777 40742824953600 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 19 43 1 [] 848385959137857 1670456399832000 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 19 43 1 [] 848385959137857 1670456399832000 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 43 1 [(41,1,false)] 300232737 576734400 = true := by
  rw [slots]
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 19 43 1 [(41,1,false)] 9307214847 17879347200 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 19 43 1 [(41,1,false)] 9307214847 17879347200 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 43 1 [(41,1,false)] 288523660257 554260344000 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 43 1 [(41,1,false)] 288523660257 554260344000 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 19 43 1 [(41,1,false)] 8944233467967 17182071244800 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 19 43 1 [(41,1,false)] 8944233467967 17182071244800 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 43 1 [(41,1,false)] 277271237506977 532644209169600 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 43 1 [(41,1,false)] 277271237506977 532644209169600 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 43 1 [(41,1,false)] 8595408362716287 16511970484838400 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 43 1 [(41,1,false)] 8595408362716287 16511970484838400 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 43 1 [(31,1,false),(41,1,false)] 312417 580800 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block13 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 19 43 1 [] 11515378203 22663280640 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 19 43 1 [] 11515378203 22663280640 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 19 43 1 [] 472130506323 929734108160 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 19 43 1 [] 472130506323 929734108160 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 19 43 1 [] 19357350759243 38119638036480 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 19 43 1 [] 19357350759243 38119638036480 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 19 43 1 [] 793651381128963 1562905699097600 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 19 43 1 [] 793651381128963 1562905699097600 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 43 1 [(41,1,false)] 280862883 539601920 = true := by
  rw [slots]
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 19 43 1 [(41,1,false)] 8706749373 16744522080 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 19 43 1 [(41,1,false)] 8706749373 16744522080 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 19 43 1 [(41,1,false)] 269909230563 519097047040 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 19 43 1 [(41,1,false)] 269909230563 519097047040 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 19 43 1 [(41,1,false)] 8367186147453 16092025320800 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 19 43 1 [(41,1,false)] 8367186147453 16092025320800 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 19 43 1 [(41,1,false)] 259382770571043 498852801807360 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 19 43 1 [(41,1,false)] 259382770571043 498852801807360 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 19 43 1 [(41,1,false)] 8040865887702333 15464436872890720 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 19 43 1 [(41,1,false)] 8040865887702333 15464436872890720 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 43 1 [(31,1,false),(41,1,false)] 9060093 16862560 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 262742697 489033600 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 19 43 1 [(31,1,false),(41,1,false)] 262742697 489033600 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 7619538213 14181993760 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 43 1 [(31,1,false),(41,1,false)] 7619538213 14181993760 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 220966608177 411277838400 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 19 43 1 [(31,1,false),(41,1,false)] 220966608177 411277838400 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 6408031637133 11927057332960 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 19 43 1 [(31,1,false),(41,1,false)] 6408031637133 11927057332960 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 185832917476857 345884662675200 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 43 1 [(31,1,false),(41,1,false)] 185832917476857 345884662675200 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 5389154606828853 10030655217600160 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 19 43 1 [(31,1,false),(41,1,false)] 5389154606828853 10030655217600160 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 10773 19360 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block23 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 19 43 1 [] 7544558133 14870338560 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 19 43 1 [] 7544558133 14870338560 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 19 43 1 [] 309326883453 610037936640 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 19 43 1 [] 309326883453 610037936640 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 19 43 1 [] 12682402221573 25011909457920 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 19 43 1 [] 12682402221573 25011909457920 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 19 43 1 [] 519978491084493 1025488641830400 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 19 43 1 [] 519978491084493 1025488641830400 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 43 1 [(41,1,false)] 184013613 354055680 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 19 43 1 [(41,1,false)] 5704422003 10986790320 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 19 43 1 [(41,1,false)] 5704422003 10986790320 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 19 43 1 [(41,1,false)] 176837082093 340601564160 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 19 43 1 [(41,1,false)] 176837082093 340601564160 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 19 43 1 [(41,1,false)] 5481949544883 10558659553200 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 19 43 1 [(41,1,false)] 5481949544883 10558659553200 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 19 43 1 [(41,1,false)] 169940435891373 327318457213440 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 19 43 1 [(41,1,false)] 169940435891373 327318457213440 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 19 43 1 [(41,1,false)] 5268153512632563 10146872184680880 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 19 43 1 [(41,1,false)] 5268153512632563 10146872184680880 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 43 1 [(31,1,false),(41,1,false)] 5935923 11064240 = true := by
  rw [slots]
  refine next_exp block42 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 19 43 1 [(41,1,false)] 5336394777 10279416576 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 19 43 1 [(41,1,false)] 5336394777 10279416576 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 19 43 1 [(41,1,false)] 165428238087 318983145624 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 19 43 1 [(41,1,false)] 165428238087 318983145624 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 19 43 1 [(41,1,false)] 5128275380697 9888798746112 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 19 43 1 [(41,1,false)] 5128275380697 9888798746112 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 19 43 1 [(41,1,false)] 158976536801607 306553082361240 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 19 43 1 [(41,1,false)] 158976536801607 306553082361240 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 19 43 1 [(41,1,false)] 4928272640849817 9503145874430208 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 19 43 1 [(41,1,false)] 4928272640849817 9503145874430208 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 43 1 [(31,1,false),(41,1,false)] 172141767 321231768 = true := by
  rw [slots]
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 4992111243 9316090080 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 19 43 1 [(31,1,false),(41,1,false)] 4992111243 9316090080 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 144771226047 270166981128 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 19 43 1 [(31,1,false),(41,1,false)] 144771226047 270166981128 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 4198365555363 7834842821520 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 19 43 1 [(31,1,false),(41,1,false)] 4198365555363 7834842821520 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 121752601105527 227210442192888 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 19 43 1 [(31,1,false),(41,1,false)] 121752601105527 227210442192888 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 3530825432060283 6589102823962560 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 19 43 1 [(31,1,false),(41,1,false)] 3530825432060283 6589102823962560 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 204687 368808 = true := by
  rw [slots]
  refine next_exp block41 ?_
  refine next_exp block52 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 19 43 1 [(41,1,false)] 3496258647 6727987200 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 19 43 1 [(41,1,false)] 3496258647 6727987200 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 19 43 1 [(41,1,false)] 108384018057 208777852800 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 19 43 1 [(41,1,false)] 108384018057 208777852800 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 19 43 1 [(41,1,false)] 3359904559767 6472323686400 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 19 43 1 [(41,1,false)] 3359904559767 6472323686400 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 19 43 1 [(41,1,false)] 104157041352777 200642244528000 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 19 43 1 [(41,1,false)] 104157041352777 200642244528000 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 19 43 1 [(41,1,false)] 3228868281936087 6219909790617600 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 19 43 1 [(41,1,false)] 3228868281936087 6219909790617600 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 43 1 [(31,1,false),(41,1,false)] 112782537 210249600 = true := by
  rw [slots]
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 3270693573 6104246720 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 19 43 1 [(31,1,false),(41,1,false)] 3270693573 6104246720 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 94850113617 177030163200 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 19 43 1 [(31,1,false),(41,1,false)] 94850113617 177030163200 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 2750653294893 5133881741120 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 19 43 1 [(31,1,false),(41,1,false)] 2750653294893 5133881741120 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 79768945551897 148882577500800 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 19 43 1 [(31,1,false),(41,1,false)] 79768945551897 148882577500800 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 19 43 1 [(31,1,false),(41,1,false)] 2313299421005013 4317594754531520 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 19 43 1 [(31,1,false),(41,1,false)] 2313299421005013 4317594754531520 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 3889053 7008320 = true := by
  rw [slots]
  refine next_exp block64 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 73892007 133159048 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 73892007 133159048 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 1403948133 2530022880 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 1403948133 2530022880 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 26675014527 48070435688 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 26675014527 48070435688 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 506825276013 913338279040 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 506825276013 913338279040 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
def tile_block79 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 9629680244247 17353427302728 = true) := ⟨by decide +kernel⟩
lemma block79 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 9629680244247 17353427302728 = true := tile_block79.h

set_option maxHeartbeats 6400000 in
def tile_block80 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 182963924640693 329715118752800 = true) := ⟨by decide +kernel⟩
lemma block80 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 182963924640693 329715118752800 = true := tile_block80.h

set_option maxHeartbeats 6400000 in
def tile_block81 : Tile (slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 3476314568173167 6264587256304168 = true) := ⟨by decide +kernel⟩
lemma block81 : slots 19 43 1 [(29,1,false),(31,1,false),(41,1,false)] 3476314568173167 6264587256304168 = true := tile_block81.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 43 1 [(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 567 968 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block40 ?_
  refine next_exp block63 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 43 1 [(7,1,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 81 121 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 43 1 [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 43 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (41:ℕ)^t5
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
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=41) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 41 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=41) t5 hx (by decide) (by omega)))
  obtain ⟨den2,dm2,po2⟩ := lift_dense start (by decide : 1 < 19) (dvd_refl 397082007) res19 (by decide : 0 < (397082007:ℕ)) (by decide +kernel) (t2-1)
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
def middle : List ℕ := [31, 53, 57, 63, 81, 87, 93, 133, 159, 171, 189, 203, 217, 261, 279, 371, 399, 477, 513, 551, 567, 589, 609, 651, 783, 837, 899, 1007, 1113, 1197, 1431, 1537, 1539, 1643, 1653, 1767, 1827, 1953, 2349, 2511, 2697, 3021, 3339, 3591, 3857, 4123, 4293, 4611, 4929, 4959, 5301, 5481, 5859, 6293, 7049, 8091, 9063, 10017, 10759, 10773, 11501, 11571, 12369, 13833, 14787, 14877, 15903, 16443, 17081, 17577, 18879, 21147, 24273, 27189, 29203, 30051, 31217, 32277, 34503, 34713, 37107, 41499, 44361, 44631, 47647, 47709, 51243, 56637, 63441, 72819, 81567, 87609, 93651, 96831, 103509, 104139, 111321, 119567, 124497, 133083, 142941, 153729, 169911, 190323, 204421, 218519, 262827, 280953, 290493, 310527, 312417, 333529, 333963, 358701, 428823, 461187, 509733, 570969, 613263, 655557, 788481, 842859, 871479, 905293, 931581, 1000587, 1076103, 1286469, 1383561, 1839789, 1966671, 2365443, 2528577, 2715879, 3001761, 3228309, 3859407, 5519367, 5900013, 6337051, 8147637, 9005283, 9684927, 16558101, 17700039, 19011153, 24442911, 27015849, 57033459, 73328733, 171100377]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 513301131 :=
  checked small middle 19 (513301131/2) 79 513301131 (by decide +kernel) (by decide +kernel)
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


lemma res19 : Rep 513301131 19 37 :=
  rep_checked 513301131 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 513301131 29 47 :=
  rep_checked 513301131 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 513301131 31 76 :=
  rep_checked 513301131 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res53 : Rep 513301131 53 71 :=
  rep_checked 513301131 53 71 [1, 3, 7, 9, 19, 21, 27, 29] (fun i => ([0, 1, 55, 3, 4, 58, 59, 7, 8, 9, 10, 11, 12, 13, 67, 68, 16, 17, 71, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 19 55 1 [(53,1,false)] 9684927 18585600 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 19 55 1 [(53,1,false)] 9684927 18585600 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 19 55 1 [(53,1,false)] 300232737 576734400 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 19 55 1 [(53,1,false)] 300232737 576734400 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 19 55 1 [(53,1,false)] 9307214847 17879347200 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 19 55 1 [(53,1,false)] 9307214847 17879347200 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 19 55 1 [(53,1,false)] 288523660257 554260344000 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 19 55 1 [(53,1,false)] 288523660257 554260344000 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 19 55 1 [(53,1,false)] 8944233467967 17182071244800 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 19 55 1 [(53,1,false)] 8944233467967 17182071244800 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 19 55 1 [(53,1,false)] 277271237506977 532644209169600 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 19 55 1 [(53,1,false)] 277271237506977 532644209169600 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 55 1 [(31,1,false),(53,1,false)] 312417 580800 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 19 55 1 [(53,1,false)] 280862883 539601920 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 19 55 1 [(53,1,false)] 280862883 539601920 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 19 55 1 [(53,1,false)] 8706749373 16744522080 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 19 55 1 [(53,1,false)] 8706749373 16744522080 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 19 55 1 [(53,1,false)] 269909230563 519097047040 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 19 55 1 [(53,1,false)] 269909230563 519097047040 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 19 55 1 [(53,1,false)] 8367186147453 16092025320800 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 19 55 1 [(53,1,false)] 8367186147453 16092025320800 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 19 55 1 [(53,1,false)] 259382770571043 498852801807360 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 19 55 1 [(53,1,false)] 259382770571043 498852801807360 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 55 1 [(31,1,false),(53,1,false)] 9060093 16862560 = true := by
  rw [slots]
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 262742697 489033600 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 19 55 1 [(31,1,false),(53,1,false)] 262742697 489033600 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 7619538213 14181993760 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 19 55 1 [(31,1,false),(53,1,false)] 7619538213 14181993760 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 220966608177 411277838400 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 55 1 [(31,1,false),(53,1,false)] 220966608177 411277838400 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 6408031637133 11927057332960 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 19 55 1 [(31,1,false),(53,1,false)] 6408031637133 11927057332960 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 185832917476857 345884662675200 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 55 1 [(31,1,false),(53,1,false)] 185832917476857 345884662675200 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 5389154606828853 10030655217600160 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 55 1 [(31,1,false),(53,1,false)] 5389154606828853 10030655217600160 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 10773 19360 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block11 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 19 55 1 [(53,1,false)] 184013613 354055680 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 19 55 1 [(53,1,false)] 184013613 354055680 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 19 55 1 [(53,1,false)] 5704422003 10986790320 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 19 55 1 [(53,1,false)] 5704422003 10986790320 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 19 55 1 [(53,1,false)] 176837082093 340601564160 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 19 55 1 [(53,1,false)] 176837082093 340601564160 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 19 55 1 [(53,1,false)] 5481949544883 10558659553200 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 19 55 1 [(53,1,false)] 5481949544883 10558659553200 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 19 55 1 [(53,1,false)] 169940435891373 327318457213440 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 19 55 1 [(53,1,false)] 169940435891373 327318457213440 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 19 55 1 [(53,1,false)] 5268153512632563 10146872184680880 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 19 55 1 [(53,1,false)] 5268153512632563 10146872184680880 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 55 1 [(31,1,false),(53,1,false)] 5935923 11064240 = true := by
  rw [slots]
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 172141767 321231768 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 19 55 1 [(31,1,false),(53,1,false)] 172141767 321231768 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 4992111243 9316090080 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 19 55 1 [(31,1,false),(53,1,false)] 4992111243 9316090080 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 144771226047 270166981128 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 19 55 1 [(31,1,false),(53,1,false)] 144771226047 270166981128 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 4198365555363 7834842821520 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 19 55 1 [(31,1,false),(53,1,false)] 4198365555363 7834842821520 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 121752601105527 227210442192888 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 55 1 [(31,1,false),(53,1,false)] 121752601105527 227210442192888 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 3530825432060283 6589102823962560 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 19 55 1 [(31,1,false),(53,1,false)] 3530825432060283 6589102823962560 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 204687 368808 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 112782537 210249600 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 55 1 [(31,1,false),(53,1,false)] 112782537 210249600 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 3270693573 6104246720 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 19 55 1 [(31,1,false),(53,1,false)] 3270693573 6104246720 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 94850113617 177030163200 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 19 55 1 [(31,1,false),(53,1,false)] 94850113617 177030163200 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 2750653294893 5133881741120 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 19 55 1 [(31,1,false),(53,1,false)] 2750653294893 5133881741120 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 79768945551897 148882577500800 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 19 55 1 [(31,1,false),(53,1,false)] 79768945551897 148882577500800 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 2313299421005013 4317594754531520 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 19 55 1 [(31,1,false),(53,1,false)] 2313299421005013 4317594754531520 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3889053 7008320 = true := by
  rw [slots]
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 73892007 133159048 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 73892007 133159048 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 1403948133 2530022880 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 1403948133 2530022880 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 26675014527 48070435688 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 26675014527 48070435688 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 506825276013 913338279040 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 506825276013 913338279040 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 9629680244247 17353427302728 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 9629680244247 17353427302728 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 182963924640693 329715118752800 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 182963924640693 329715118752800 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3476314568173167 6264587256304168 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3476314568173167 6264587256304168 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 567 968 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block23 ?_
  refine next_exp block37 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 55 1 [(7,1,true),(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 81 121 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 55 1 [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 55 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 55 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (53:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(55^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (53:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=53) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 53 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 55 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=53) t5 hx (by decide) (by omega)))
  obtain ⟨den2,dm2,po2⟩ := lift_dense start (by decide : 1 < 19) (dvd_refl 513301131) res19 (by decide : 0 < (513301131:ℕ)) (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 53) dm4 res53 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 53 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 55) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part2

namespace Part3

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 57, 59, 63, 81, 87, 93, 133, 171, 177, 189, 203, 217, 261, 279, 399, 413, 513, 531, 551, 567, 589, 609, 651, 783, 837, 899, 1121, 1197, 1239, 1539, 1593, 1653, 1711, 1767, 1827, 1829, 1953, 2349, 2511, 2697, 3363, 3591, 3717, 3857, 4123, 4779, 4959, 5133, 5301, 5481, 5487, 5859, 6293, 7847, 8091, 10089, 10773, 11151, 11571, 11977, 12369, 12803, 14877, 15399, 15903, 16443, 16461, 17081, 17577, 18879, 23541, 24273, 30267, 32509, 33453, 34713, 34751, 35931, 37107, 38409, 44631, 46197, 47709, 49383, 51243, 53041, 56637, 70623, 72819, 90801, 97527, 104139, 104253, 107793, 111321, 115227, 119567, 138591, 148149, 153729, 159123, 169911, 211869, 227563, 243257, 292581, 312417, 312759, 323379, 333963, 345681, 358701, 371287, 461187, 477369, 509733, 635607, 682689, 729771, 877743, 938277, 970137, 1007779, 1037043, 1076103, 1113861, 1383561, 1432107, 2048067, 2189313, 2633229, 2814831, 3023337, 3228309, 3341583, 4296321, 6144201, 6567939, 7054453, 9070011, 9684927, 10024749, 18432603, 19703817, 21163359, 27210033, 30074247, 63490077, 81630099, 190470231]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 571410693 :=
  checked small middle 19 (571410693/2) 79 571410693 (by decide +kernel) (by decide +kernel)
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


lemma res19 : Rep 571410693 19 37 :=
  rep_checked 571410693 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 571410693 29 47 :=
  rep_checked 571410693 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 571410693 31 76 :=
  rep_checked 571410693 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res59 : Rep 571410693 59 77 :=
  rep_checked 571410693 59 77 [1, 3, 7, 9, 19, 21, 27, 29] (fun i => ([0, 1, 61, 3, 4, 64, 65, 7, 8, 9, 10, 11, 12, 13, 73, 74, 16, 17, 77, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 19 61 1 [(59,1,false)] 9684927 18585600 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 19 61 1 [(59,1,false)] 9684927 18585600 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 19 61 1 [(59,1,false)] 300232737 576734400 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 19 61 1 [(59,1,false)] 300232737 576734400 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 19 61 1 [(59,1,false)] 9307214847 17879347200 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 19 61 1 [(59,1,false)] 9307214847 17879347200 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 19 61 1 [(59,1,false)] 288523660257 554260344000 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 19 61 1 [(59,1,false)] 288523660257 554260344000 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 19 61 1 [(59,1,false)] 8944233467967 17182071244800 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 19 61 1 [(59,1,false)] 8944233467967 17182071244800 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 19 61 1 [(59,1,false)] 277271237506977 532644209169600 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 19 61 1 [(59,1,false)] 277271237506977 532644209169600 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 61 1 [(31,1,false),(59,1,false)] 312417 580800 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 9060093 16862560 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 19 61 1 [(31,1,false),(59,1,false)] 9060093 16862560 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 262742697 489033600 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 19 61 1 [(31,1,false),(59,1,false)] 262742697 489033600 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 7619538213 14181993760 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 19 61 1 [(31,1,false),(59,1,false)] 7619538213 14181993760 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 220966608177 411277838400 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 19 61 1 [(31,1,false),(59,1,false)] 220966608177 411277838400 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 6408031637133 11927057332960 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 19 61 1 [(31,1,false),(59,1,false)] 6408031637133 11927057332960 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 185832917476857 345884662675200 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 19 61 1 [(31,1,false),(59,1,false)] 185832917476857 345884662675200 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 10773 19360 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 5935923 11064240 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 19 61 1 [(31,1,false),(59,1,false)] 5935923 11064240 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 172141767 321231768 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 61 1 [(31,1,false),(59,1,false)] 172141767 321231768 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 4992111243 9316090080 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 19 61 1 [(31,1,false),(59,1,false)] 4992111243 9316090080 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 144771226047 270166981128 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 61 1 [(31,1,false),(59,1,false)] 144771226047 270166981128 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 4198365555363 7834842821520 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 61 1 [(31,1,false),(59,1,false)] 4198365555363 7834842821520 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 121752601105527 227210442192888 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 19 61 1 [(31,1,false),(59,1,false)] 121752601105527 227210442192888 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 3530825432060283 6589102823962560 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 19 61 1 [(31,1,false),(59,1,false)] 3530825432060283 6589102823962560 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 204687 368808 = true := by
  rw [slots]
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3889053 7008320 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3889053 7008320 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 73892007 133159048 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 73892007 133159048 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1403948133 2530022880 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1403948133 2530022880 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 26675014527 48070435688 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 26675014527 48070435688 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 506825276013 913338279040 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 506825276013 913338279040 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 9629680244247 17353427302728 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 9629680244247 17353427302728 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 182963924640693 329715118752800 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 182963924640693 329715118752800 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3476314568173167 6264587256304168 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3476314568173167 6264587256304168 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 567 968 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block17 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 61 1 [(7,1,true),(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 81 121 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 61 1 [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 61 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 61 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (59:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(61^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (59:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=59) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 59 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 61 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=59) t5 hx (by decide) (by omega)))
  obtain ⟨den2,dm2,po2⟩ := lift_dense start (by decide : 1 < 19) (dvd_refl 571410693) res19 (by decide : 0 < (571410693:ℕ)) (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 59) dm4 res59 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 59 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 61) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part3

namespace Part4

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 37, 49, 57, 63, 81, 87, 93, 111, 133, 147, 171, 189, 203, 217, 259, 261, 279, 333, 399, 441, 513, 551, 567, 589, 609, 651, 703, 777, 783, 837, 899, 931, 999, 1073, 1147, 1197, 1323, 1421, 1519, 1539, 1653, 1767, 1813, 1827, 1953, 2109, 2331, 2349, 2511, 2697, 2793, 2997, 3219, 3441, 3591, 3857, 3969, 4123, 4263, 4557, 4921, 4959, 5301, 5439, 5481, 5859, 6293, 6327, 6993, 7511, 8029, 8091, 8379, 9657, 10323, 10773, 11571, 12369, 12789, 13671, 14763, 14877, 15903, 16317, 16443, 17081, 17577, 18879, 18981, 20387, 20979, 21793, 22533, 24087, 24273, 25137, 26999, 28861, 28971, 30969, 33263, 34447, 34713, 37107, 38367, 41013, 44051, 44289, 44631, 47709, 48951, 51243, 52577, 56203, 56637, 56943, 61161, 65379, 67599, 72261, 72819, 75411, 80997, 86583, 86913, 92907, 99789, 103341, 104139, 111321, 115101, 119567, 123039, 132153, 132867, 142709, 146853, 152551, 153729, 157731, 168609, 169911, 183483, 196137, 202797, 216783, 232841, 242991, 259749, 299367, 310023, 312417, 333963, 358701, 396459, 398601, 428127, 457653, 461187, 473193, 505827, 509733, 550449, 588411, 608391, 631997, 650349, 698523, 728973, 779247, 836969, 898101, 930069, 998963, 1067857, 1076103, 1189377, 1284381, 1372959, 1383561, 1419579, 1517481, 1629887, 1651347, 1765233, 1895991, 2095569, 2186919, 2337741, 2510907, 2694303, 2790207, 2996889, 3203571, 3228309, 3568131, 3853143, 4118877, 4258737, 4423979, 4552443, 4889661, 5687973, 6286707, 7532721, 8990667, 9610713, 9684927, 11559429, 12356631, 13271937, 14668983, 17063919, 18860121, 22598163, 26972001, 28832139, 30967853, 39815811, 44006949, 51191757, 67794489, 80916003, 86496417, 92903559, 119447433, 132020847, 278710677, 358342299, 836132031]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 2508396093 :=
  checked small middle 19 (2508396093/2) 79 2508396093 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 2508396093 7 13 :=
  rep_checked 2508396093 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 2508396093 19 37 :=
  rep_checked 2508396093 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 2508396093 29 47 :=
  rep_checked 2508396093 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 2508396093 31 76 :=
  rep_checked 2508396093 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 2508396093 37 79 :=
  rep_checked 2508396093 37 79 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 39, 3, 4, 79, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 39 1 [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1 1 = true := by
  decide +kernel



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 39 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (37:ℕ)^t5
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
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=37) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 37 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=37) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 2508396093) res7 (by decide : 0 < (2508396093:ℕ)) (by decide +kernel) (t1-2)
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

end Part4

namespace Part5

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 41, 49, 57, 63, 81, 87, 93, 123, 133, 147, 171, 189, 203, 217, 261, 279, 287, 369, 399, 441, 513, 551, 567, 589, 609, 651, 779, 783, 837, 861, 899, 931, 1107, 1189, 1197, 1271, 1323, 1421, 1519, 1539, 1653, 1767, 1827, 1953, 2009, 2337, 2349, 2511, 2583, 2697, 2793, 3321, 3567, 3591, 3813, 3857, 3969, 4123, 4263, 4557, 4959, 5301, 5453, 5481, 5859, 6027, 6293, 7011, 7749, 8091, 8323, 8379, 8897, 10701, 10773, 11439, 11571, 12369, 12789, 13671, 14877, 15903, 16359, 16443, 17081, 17577, 18081, 18879, 21033, 22591, 23247, 24149, 24273, 24969, 25137, 26691, 26999, 28861, 32103, 34317, 34713, 36859, 37107, 38171, 38367, 41013, 44051, 44631, 47709, 49077, 51243, 54243, 56637, 58261, 62279, 63099, 67773, 72447, 72819, 74907, 75411, 80073, 80997, 86583, 96309, 102951, 104139, 110577, 111321, 114513, 115101, 119567, 123039, 132153, 147231, 153729, 158137, 162729, 169043, 169911, 174783, 186837, 203319, 217341, 224721, 240219, 242991, 258013, 259749, 312417, 331731, 333963, 343539, 358701, 396459, 441693, 461187, 474411, 507129, 509733, 524349, 560511, 609957, 652023, 674163, 700321, 720657, 728973, 774039, 779247, 836969, 995193, 1030617, 1076103, 1106959, 1183301, 1189377, 1383561, 1423233, 1521387, 1573047, 1681533, 1806091, 1829871, 1956069, 2100963, 2186919, 2322117, 2337741, 2510907, 2985579, 3091851, 3228309, 3320877, 3549903, 3568131, 4269699, 4564161, 4719141, 4902247, 5044599, 5418273, 6302889, 6966351, 7532721, 9684927, 9962631, 10649709, 12809097, 13692483, 14706741, 16254819, 18908667, 20899053, 22598163, 29887893, 31949127, 34315729, 44120223, 48764457, 56726001, 67794489, 89663679, 95847381, 102947187, 132360669, 146293371, 308841561, 397082007, 926524683]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 2779574049 :=
  checked small middle 19 (2779574049/2) 79 2779574049 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 2779574049 7 13 :=
  rep_checked 2779574049 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 2779574049 19 37 :=
  rep_checked 2779574049 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 2779574049 29 47 :=
  rep_checked 2779574049 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 2779574049 31 76 :=
  rep_checked 2779574049 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 2779574049 41 59 :=
  rep_checked 2779574049 41 59 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 43 1 [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1 1 = true := by
  decide +kernel



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 43 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (41:ℕ)^t5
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
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=41) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 41 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=41) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 2779574049) res7 (by decide : 0 < (2779574049:ℕ)) (by decide +kernel) (t1-2)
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

end Part5

namespace Part6

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 49, 53, 57, 63, 81, 87, 93, 133, 147, 159, 171, 189, 203, 217, 261, 279, 371, 399, 441, 477, 513, 551, 567, 589, 609, 651, 783, 837, 899, 931, 1007, 1113, 1197, 1323, 1421, 1431, 1519, 1537, 1539, 1643, 1653, 1767, 1827, 1953, 2349, 2511, 2597, 2697, 2793, 3021, 3339, 3591, 3857, 3969, 4123, 4263, 4293, 4557, 4611, 4929, 4959, 5301, 5481, 5859, 6293, 7049, 7791, 8091, 8379, 9063, 10017, 10759, 10773, 11501, 11571, 12369, 12789, 13671, 13833, 14787, 14877, 15903, 16443, 17081, 17577, 18879, 21147, 23373, 24273, 25137, 26999, 27189, 28861, 29203, 30051, 31217, 32277, 34503, 34713, 37107, 38367, 41013, 41499, 44051, 44361, 44631, 47647, 47709, 49343, 51243, 56637, 63441, 70119, 72819, 75313, 75411, 80507, 80997, 81567, 86583, 87609, 93651, 96831, 103509, 104139, 111321, 115101, 119567, 123039, 124497, 132153, 133083, 142941, 148029, 153729, 169911, 190323, 204421, 210357, 218519, 225939, 241521, 242991, 259749, 262827, 280953, 290493, 310527, 312417, 333529, 333963, 358701, 396459, 428823, 444087, 461187, 509733, 570969, 613263, 655557, 677817, 724563, 728973, 779247, 788481, 836969, 842859, 871479, 905293, 931581, 1000587, 1076103, 1189377, 1286469, 1332261, 1383561, 1430947, 1529633, 1839789, 1966671, 2033451, 2173689, 2186919, 2334703, 2337741, 2365443, 2510907, 2528577, 2715879, 3001761, 3228309, 3568131, 3859407, 3996783, 4292841, 4588899, 5519367, 5900013, 6100353, 6337051, 6521067, 7004109, 7532721, 8147637, 9005283, 9684927, 12878523, 13766697, 16558101, 17700039, 19011153, 21012327, 22598163, 24442911, 27015849, 38635569, 41300091, 44359357, 57033459, 63036981, 67794489, 73328733, 115906707, 123900273, 133078071, 171100377, 189110943, 399234213, 513301131, 1197702639]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 3593107917 :=
  checked small middle 19 (3593107917/2) 79 3593107917 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 3593107917 7 13 :=
  rep_checked 3593107917 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 3593107917 19 37 :=
  rep_checked 3593107917 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 3593107917 29 47 :=
  rep_checked 3593107917 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 3593107917 31 76 :=
  rep_checked 3593107917 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res53 : Rep 3593107917 53 71 :=
  rep_checked 3593107917 53 71 [1, 3, 7, 9, 19, 21, 27, 29] (fun i => ([0, 1, 55, 3, 4, 58, 59, 7, 8, 9, 10, 11, 12, 13, 67, 68, 16, 17, 71, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 3593107917 7150809600) 55 184 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 3593107917 7150809600) 55 184 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 19 0 3593107917 7150809600) 239 68 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 19 0 3593107917 7150809600) 239 68 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (nextPrime 19 0 3593107917 7150809600) 307 180 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (nextPrime 19 0 3593107917 7150809600) 307 180 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (screen (nextPrime 19 0 3593107917 7150809600) 487 122 = true) := ⟨by decide +kernel⟩
lemma row10 : screen (nextPrime 19 0 3593107917 7150809600) 487 122 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 55 1 [] 3593107917 7150809600 = true := by
  rw [slots]
  exact many_cert (L:=608) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=252) (n:=302) (window_cat (m:=184) (n:=68) row7 row8) (window_cat (m:=180) (n:=122) row9 row10))

set_option maxHeartbeats 6400000 in
def tile_row12 : Tile (screen (nextPrime 19 0 190434719601 379125331200) 55 216 = true) := ⟨by decide +kernel⟩
lemma row12 : screen (nextPrime 19 0 190434719601 379125331200) 55 216 = true := tile_row12.h

set_option maxHeartbeats 6400000 in
def tile_row13 : Tile (screen (nextPrime 19 0 190434719601 379125331200) 271 385 = true) := ⟨by decide +kernel⟩
lemma row13 : screen (nextPrime 19 0 190434719601 379125331200) 271 385 = true := tile_row13.h

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 55 1 [] 190434719601 379125331200 = true := by
  rw [slots]
  exact many_cert (L:=655) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=216) (n:=385) row12 row13)

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 19 55 1 [] 10093040138853 20093774976000 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 19 55 1 [] 10093040138853 20093774976000 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 19 55 1 [] 534931127359209 1064970206150400 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 19 55 1 [] 534931127359209 1064970206150400 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 55 1 [(53,1,false)] 67794489 132422400 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block11 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 19 0 111386345427 221898560400) 55 238 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 19 0 111386345427 221898560400) 55 238 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
def tile_row19 : Tile (screen (nextPrime 19 0 111386345427 221898560400) 293 168 = true) := ⟨by decide +kernel⟩
lemma row19 : screen (nextPrime 19 0 111386345427 221898560400) 293 168 = true := tile_row19.h

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (screen (nextPrime 19 0 111386345427 221898560400) 461 304 = true) := ⟨by decide +kernel⟩
lemma row20 : screen (nextPrime 19 0 111386345427 221898560400) 461 304 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 55 1 [] 111386345427 221898560400 = true := by
  rw [slots]
  exact many_cert (L:=764) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=238) (n:=472) row18 (window_cat (m:=168) (n:=304) row19 row20))

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 55 1 [] 5903476307631 11764732933800 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 55 1 [] 5903476307631 11764732933800 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 55 1 [] 312884244304443 623534954724000 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 55 1 [] 312884244304443 623534954724000 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 55 1 [(53,1,false)] 2101629159 4109232600 = true := by
  rw [slots]
  refine next_exp block17 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 19 55 1 [(53,1,false)] 65150503929 127390348800 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 19 55 1 [(53,1,false)] 65150503929 127390348800 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 19 55 1 [(53,1,false)] 2019665621799 3949104951000 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 19 55 1 [(53,1,false)] 2019665621799 3949104951000 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 19 55 1 [(53,1,false)] 62609634275769 122422257619200 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 19 55 1 [(53,1,false)] 62609634275769 122422257619200 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 19 55 1 [(53,1,false)] 1940898662548839 3795089990333400 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 19 55 1 [(53,1,false)] 1940898662548839 3795089990333400 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 55 1 [(31,1,false),(53,1,false)] 2186919 4138200 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block16 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row30 : Tile (screen (nextPrime 19 0 104200129593 207611838720) 55 256 = true) := ⟨by decide +kernel⟩
lemma row30 : screen (nextPrime 19 0 104200129593 207611838720) 55 256 = true := tile_row30.h

set_option maxHeartbeats 6400000 in
def tile_row31 : Tile (screen (nextPrime 19 0 104200129593 207611838720) 311 150 = true) := ⟨by decide +kernel⟩
lemma row31 : screen (nextPrime 19 0 104200129593 207611838720) 311 150 = true := tile_row31.h

set_option maxHeartbeats 6400000 in
def tile_row32 : Tile (screen (nextPrime 19 0 104200129593 207611838720) 461 332 = true) := ⟨by decide +kernel⟩
lemma row32 : screen (nextPrime 19 0 104200129593 207611838720) 461 332 = true := tile_row32.h

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 55 1 [] 104200129593 207611838720 = true := by
  rw [slots]
  exact many_cert (L:=792) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=256) (n:=482) row30 (window_cat (m:=150) (n:=332) row31 row32))

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 19 55 1 [] 5522606868429 11007272115840 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 19 55 1 [] 5522606868429 11007272115840 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 19 55 1 [] 292698164026737 583389266803200 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 19 55 1 [] 292698164026737 583389266803200 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 55 1 [(53,1,false)] 1966040181 3844663680 = true := by
  rw [slots]
  refine next_exp block29 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 55 1 [(53,1,false)] 60947245611 119304719820 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 55 1 [(53,1,false)] 60947245611 119304719820 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 19 55 1 [(53,1,false)] 1889364613941 3698566460160 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 19 55 1 [(53,1,false)] 1889364613941 3698566460160 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 19 55 1 [(53,1,false)] 58570303032171 114655680410700 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 19 55 1 [(53,1,false)] 58570303032171 114655680410700 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 55 1 [(53,1,false)] 1815679393997301 3554326212877440 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 55 1 [(53,1,false)] 1815679393997301 3554326212877440 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 55 1 [(31,1,false),(53,1,false)] 63420651 120145740 = true := by
  rw [slots]
  refine next_exp block28 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 1839198879 3484364400 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 19 55 1 [(31,1,false),(53,1,false)] 1839198879 3484364400 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 53336767491 101046705540 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 19 55 1 [(31,1,false),(53,1,false)] 53336767491 101046705540 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 1546766257239 2930354598600 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 19 55 1 [(31,1,false),(53,1,false)] 1546766257239 2930354598600 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 44856221459931 84980283497340 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 19 55 1 [(31,1,false),(53,1,false)] 44856221459931 84980283497340 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 1300830422337999 2464428221560800 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 19 55 1 [(31,1,false),(53,1,false)] 1300830422337999 2464428221560800 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 75411 137940 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block27 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row48 : Tile (screen (nextPrime 19 0 68269050423 136222922880) 55 412 = true) := ⟨by decide +kernel⟩
lemma row48 : screen (nextPrime 19 0 68269050423 136222922880) 55 412 = true := tile_row48.h

set_option maxHeartbeats 6400000 in
def tile_row49 : Tile (screen (nextPrime 19 0 68269050423 136222922880) 467 54 = true) := ⟨by decide +kernel⟩
lemma row49 : screen (nextPrime 19 0 68269050423 136222922880) 467 54 = true := tile_row49.h

set_option maxHeartbeats 6400000 in
def tile_row50 : Tile (screen (nextPrime 19 0 68269050423 136222922880) 521 72 = true) := ⟨by decide +kernel⟩
lemma row50 : screen (nextPrime 19 0 68269050423 136222922880) 521 72 = true := tile_row50.h

set_option maxHeartbeats 6400000 in
def tile_row51 : Tile (screen (nextPrime 19 0 68269050423 136222922880) 593 98 = true) := ⟨by decide +kernel⟩
lemma row51 : screen (nextPrime 19 0 68269050423 136222922880) 593 98 = true := tile_row51.h

set_option maxHeartbeats 6400000 in
def tile_row52 : Tile (screen (nextPrime 19 0 68269050423 136222922880) 691 216 = true) := ⟨by decide +kernel⟩
lemma row52 : screen (nextPrime 19 0 68269050423 136222922880) 691 216 = true := tile_row52.h

set_option maxHeartbeats 6400000 in
def tile_row53 : Tile (screen (nextPrime 19 0 68269050423 136222922880) 907 393 = true) := ⟨by decide +kernel⟩
lemma row53 : screen (nextPrime 19 0 68269050423 136222922880) 907 393 = true := tile_row53.h

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 55 1 [] 68269050423 136222922880 = true := by
  rw [slots]
  exact many_cert (L:=1299) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=538) (n:=707) (window_cat (m:=412) (n:=126) row48 (window_cat (m:=54) (n:=72) row49 row50)) (window_cat (m:=98) (n:=609) row51 (window_cat (m:=216) (n:=393) row52 row53)))

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 19 55 1 [] 3618259672419 7222337559360 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 19 55 1 [] 3618259672419 7222337559360 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 19 55 1 [] 191767762638207 382786413292800 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 19 55 1 [] 191767762638207 382786413292800 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 55 1 [(53,1,false)] 1288095291 2522646720 = true := by
  rw [slots]
  refine next_exp block47 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 19 55 1 [(53,1,false)] 39930954021 78280881030 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 19 55 1 [(53,1,false)] 39930954021 78280881030 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 19 55 1 [(53,1,false)] 1237859574651 2426786144640 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 19 55 1 [(53,1,false)] 1237859574651 2426786144640 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 19 55 1 [(53,1,false)] 38373646814181 75230449316550 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 19 55 1 [(53,1,false)] 38373646814181 75230449316550 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 19 55 1 [(53,1,false)] 1189583051239611 2332144007645760 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 19 55 1 [(53,1,false)] 1189583051239611 2332144007645760 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 55 1 [(31,1,false),(53,1,false)] 41551461 78832710 = true := by
  rw [slots]
  refine next_exp block46 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 1204992369 2288776347 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 19 55 1 [(31,1,false),(53,1,false)] 1204992369 2288776347 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 34944778701 66377141820 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 19 55 1 [(31,1,false),(53,1,false)] 34944778701 66377141820 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 1013398582329 1924939740537 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 19 55 1 [(31,1,false),(53,1,false)] 1013398582329 1924939740537 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 29388558887541 55823255103330 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 19 55 1 [(31,1,false),(53,1,false)] 29388558887541 55823255103330 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 852268207738689 1618874400624327 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 19 55 1 [(31,1,false),(53,1,false)] 852268207738689 1618874400624327 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 1432809 2627757 = true := by
  rw [slots]
  refine next_exp block45 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 27223371 49934280 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 27223371 49934280 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 517244049 948758217 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 517244049 948758217 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 9827636931 18026413020 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 9827636931 18026413020 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 186725101689 342501854277 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 186725101689 342501854277 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3547776932091 6507535238160 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3547776932091 6507535238160 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 67407761709729 123643169531937 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 67407761709729 123643169531937 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 1280747472484851 2349220221113700 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 1280747472484851 2349220221113700 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block44 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row77 : Tile (screen (nextPrime 19 0 25151755419 50181120000) 55 384 = true) := ⟨by decide +kernel⟩
lemma row77 : screen (nextPrime 19 0 25151755419 50181120000) 55 384 = true := tile_row77.h

set_option maxHeartbeats 6400000 in
def tile_row78 : Tile (screen (nextPrime 19 0 25151755419 50181120000) 439 22 = true) := ⟨by decide +kernel⟩
lemma row78 : screen (nextPrime 19 0 25151755419 50181120000) 439 22 = true := tile_row78.h

set_option maxHeartbeats 6400000 in
def tile_row79 : Tile (screen (nextPrime 19 0 25151755419 50181120000) 461 42 = true) := ⟨by decide +kernel⟩
lemma row79 : screen (nextPrime 19 0 25151755419 50181120000) 461 42 = true := tile_row79.h

set_option maxHeartbeats 6400000 in
def tile_row80 : Tile (screen (nextPrime 19 0 25151755419 50181120000) 503 90 = true) := ⟨by decide +kernel⟩
lemma row80 : screen (nextPrime 19 0 25151755419 50181120000) 503 90 = true := tile_row80.h

set_option maxHeartbeats 6400000 in
def tile_row81 : Tile (screen (nextPrime 19 0 25151755419 50181120000) 593 140 = true) := ⟨by decide +kernel⟩
lemma row81 : screen (nextPrime 19 0 25151755419 50181120000) 593 140 = true := tile_row81.h

set_option maxHeartbeats 6400000 in
def tile_row82 : Tile (screen (nextPrime 19 0 25151755419 50181120000) 733 370 = true) := ⟨by decide +kernel⟩
lemma row82 : screen (nextPrime 19 0 25151755419 50181120000) 733 370 = true := tile_row82.h

set_option maxHeartbeats 6400000 in
def tile_row83 : Tile (screen (nextPrime 19 0 25151755419 50181120000) 1103 131 = true) := ⟨by decide +kernel⟩
lemma row83 : screen (nextPrime 19 0 25151755419 50181120000) 1103 131 = true := tile_row83.h

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 55 1 [] 25151755419 50181120000 = true := by
  rw [slots]
  exact many_cert (L:=1233) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=448) (n:=731) (window_cat (m:=384) (n:=64) row77 (window_cat (m:=22) (n:=42) row78 row79)) (window_cat (m:=230) (n:=501) (window_cat (m:=90) (n:=140) row80 row81) (window_cat (m:=370) (n:=131) row82 row83)))

set_option maxHeartbeats 6400000 in
def tile_block84 : Tile (slots 19 55 1 [] 1333043037207 2660528640000 = true) := ⟨by decide +kernel⟩
lemma block84 : slots 19 55 1 [] 1333043037207 2660528640000 = true := tile_block84.h

set_option maxHeartbeats 6400000 in
def tile_block85 : Tile (slots 19 55 1 [] 70651280971971 141008947200000 = true) := ⟨by decide +kernel⟩
lemma block85 : slots 19 55 1 [] 70651280971971 141008947200000 = true := tile_block85.h

set_option maxHeartbeats 6400000 in
def tile_block86 : Tile (slots 19 55 1 [] 3744517891514463 7473475130880000 = true) := ⟨by decide +kernel⟩
lemma block86 : slots 19 55 1 [] 3744517891514463 7473475130880000 = true := tile_block86.h

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 55 1 [(53,1,false)] 474561423 929280000 = true := by
  rw [slots]
  refine next_exp block76 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block87 : Tile (slots 19 55 1 [(53,1,false)] 14711404113 28836720000 = true) := ⟨by decide +kernel⟩
lemma block87 : slots 19 55 1 [(53,1,false)] 14711404113 28836720000 = true := tile_block87.h

set_option maxHeartbeats 6400000 in
def tile_block88 : Tile (slots 19 55 1 [(53,1,false)] 456053527503 893967360000 = true) := ⟨by decide +kernel⟩
lemma block88 : slots 19 55 1 [(53,1,false)] 456053527503 893967360000 = true := tile_block88.h

set_option maxHeartbeats 6400000 in
def tile_block89 : Tile (slots 19 55 1 [(53,1,false)] 14137659352593 27713017200000 = true) := ⟨by decide +kernel⟩
lemma block89 : slots 19 55 1 [(53,1,false)] 14137659352593 27713017200000 = true := tile_block89.h

set_option maxHeartbeats 6400000 in
def tile_block90 : Tile (slots 19 55 1 [(53,1,false)] 438267439930383 859103562240000 = true) := ⟨by decide +kernel⟩
lemma block90 : slots 19 55 1 [(53,1,false)] 438267439930383 859103562240000 = true := tile_block90.h

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 55 1 [(31,1,false),(53,1,false)] 15308433 29040000 = true := by
  rw [slots]
  refine next_exp block75 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block91 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 443944557 843128000 = true) := ⟨by decide +kernel⟩
lemma block91 : slots 19 55 1 [(31,1,false),(53,1,false)] 443944557 843128000 = true := tile_block91.h

set_option maxHeartbeats 6400000 in
def tile_block92 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 12874392153 24451680000 = true) := ⟨by decide +kernel⟩
lemma block92 : slots 19 55 1 [(31,1,false),(53,1,false)] 12874392153 24451680000 = true := tile_block92.h

set_option maxHeartbeats 6400000 in
def tile_block93 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 373357372437 709099688000 = true) := ⟨by decide +kernel⟩
lemma block93 : slots 19 55 1 [(31,1,false),(53,1,false)] 373357372437 709099688000 = true := tile_block93.h

set_option maxHeartbeats 6400000 in
def tile_block94 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 10827363800673 20563891920000 = true) := ⟨by decide +kernel⟩
lemma block94 : slots 19 55 1 [(31,1,false),(53,1,false)] 10827363800673 20563891920000 = true := tile_block94.h

set_option maxHeartbeats 6400000 in
def tile_block95 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 313993550219517 596352866648000 = true) := ⟨by decide +kernel⟩
lemma block95 : slots 19 55 1 [(31,1,false),(53,1,false)] 313993550219517 596352866648000 = true := tile_block95.h

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 527877 968000 = true := by
  rw [slots]
  refine next_exp block74 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block96 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 10029663 18440400 = true) := ⟨by decide +kernel⟩
lemma block96 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 10029663 18440400 = true := tile_block96.h

set_option maxHeartbeats 6400000 in
def tile_block97 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 190563597 350416000 = true) := ⟨by decide +kernel⟩
lemma block97 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 190563597 350416000 = true := tile_block97.h

set_option maxHeartbeats 6400000 in
def tile_block98 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3620708343 6657952400 = true) := ⟨by decide +kernel⟩
lemma block98 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3620708343 6657952400 = true := tile_block98.h

set_option maxHeartbeats 6400000 in
def tile_block99 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 68793458517 126501144000 = true) := ⟨by decide +kernel⟩
lemma block99 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 68793458517 126501144000 = true := tile_block99.h

set_option maxHeartbeats 6400000 in
def tile_block100 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 1307075711823 2403521784400 = true) := ⟨by decide +kernel⟩
lemma block100 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 1307075711823 2403521784400 = true := tile_block100.h

set_option maxHeartbeats 6400000 in
def tile_block101 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 24834438524637 45666913952000 = true) := ⟨by decide +kernel⟩
lemma block101 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 24834438524637 45666913952000 = true := tile_block101.h

set_option maxHeartbeats 6400000 in
def tile_block102 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 471854331968103 867671365136400 = true) := ⟨by decide +kernel⟩
lemma block102 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 471854331968103 867671365136400 = true := tile_block102.h

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block73 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  refine next_exp block101 ?_
  refine next_exp block102 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row108 : Tile (screen (nextPrime 19 0 176062287933 351393292800) 55 516 = true) := ⟨by decide +kernel⟩
lemma row108 : screen (nextPrime 19 0 176062287933 351393292800) 55 516 = true := tile_row108.h

set_option maxHeartbeats 6400000 in
def tile_row109 : Tile (screen (nextPrime 19 0 176062287933 351393292800) 571 88 = true) := ⟨by decide +kernel⟩
lemma row109 : screen (nextPrime 19 0 176062287933 351393292800) 571 88 = true := tile_row109.h

set_option maxHeartbeats 6400000 in
def tile_row110 : Tile (screen (nextPrime 19 0 176062287933 351393292800) 659 110 = true) := ⟨by decide +kernel⟩
lemma row110 : screen (nextPrime 19 0 176062287933 351393292800) 659 110 = true := tile_row110.h

set_option maxHeartbeats 6400000 in
def tile_row111 : Tile (screen (nextPrime 19 0 176062287933 351393292800) 769 174 = true) := ⟨by decide +kernel⟩
lemma row111 : screen (nextPrime 19 0 176062287933 351393292800) 769 174 = true := tile_row111.h

set_option maxHeartbeats 6400000 in
def tile_row112 : Tile (screen (nextPrime 19 0 176062287933 351393292800) 943 384 = true) := ⟨by decide +kernel⟩
lemma row112 : screen (nextPrime 19 0 176062287933 351393292800) 943 384 = true := tile_row112.h

set_option maxHeartbeats 6400000 in
def tile_row113 : Tile (screen (nextPrime 19 0 176062287933 351393292800) 1327 118 = true) := ⟨by decide +kernel⟩
lemma row113 : screen (nextPrime 19 0 176062287933 351393292800) 1327 118 = true := tile_row113.h

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 55 1 [] 176062287933 351393292800 = true := by
  rw [slots]
  exact many_cert (L:=1444) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=714) (n:=676) (window_cat (m:=516) (n:=198) row108 (window_cat (m:=88) (n:=110) row109 row110)) (window_cat (m:=174) (n:=502) row111 (window_cat (m:=384) (n:=118) row112 row113)))

set_option maxHeartbeats 6400000 in
def tile_block114 : Tile (slots 19 55 1 [] 9331301260449 18630351801600 = true) := ⟨by decide +kernel⟩
lemma block114 : slots 19 55 1 [] 9331301260449 18630351801600 = true := tile_block114.h

set_option maxHeartbeats 6400000 in
def tile_block115 : Tile (slots 19 55 1 [] 494558966803797 987415152768000 = true) := ⟨by decide +kernel⟩
lemma block115 : slots 19 55 1 [] 494558966803797 987415152768000 = true := tile_block115.h

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 55 1 [(53,1,false)] 3321929961 6507283200 = true := by
  rw [slots]
  refine next_exp block107 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block116 : Tile (slots 19 55 1 [(53,1,false)] 102979828791 201929131800 = true) := ⟨by decide +kernel⟩
lemma block116 : slots 19 55 1 [(53,1,false)] 102979828791 201929131800 = true := tile_block116.h

set_option maxHeartbeats 6400000 in
def tile_block117 : Tile (slots 19 55 1 [(53,1,false)] 3192374692521 6260006438400 = true) := ⟨by decide +kernel⟩
lemma block117 : slots 19 55 1 [(53,1,false)] 3192374692521 6260006438400 = true := tile_block117.h

set_option maxHeartbeats 6400000 in
def tile_block118 : Tile (slots 19 55 1 [(53,1,false)] 98963615468151 194060402943000 = true) := ⟨by decide +kernel⟩
lemma block118 : slots 19 55 1 [(53,1,false)] 98963615468151 194060402943000 = true := tile_block118.h

set_option maxHeartbeats 6400000 in
def tile_block119 : Tile (slots 19 55 1 [(53,1,false)] 3067872079512681 6015872694585600 = true) := ⟨by decide +kernel⟩
lemma block119 : slots 19 55 1 [(53,1,false)] 3067872079512681 6015872694585600 = true := tile_block119.h

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 55 1 [(31,1,false),(53,1,false)] 107159031 203352600 = true := by
  rw [slots]
  refine next_exp block106 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block120 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 3107611899 5904003820 = true) := ⟨by decide +kernel⟩
lemma block120 : slots 19 55 1 [(31,1,false),(53,1,false)] 3107611899 5904003820 = true := tile_block120.h

set_option maxHeartbeats 6400000 in
def tile_block121 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 90120745071 171222889200 = true) := ⟨by decide +kernel⟩
lemma block121 : slots 19 55 1 [(31,1,false),(53,1,false)] 90120745071 171222889200 = true := tile_block121.h

set_option maxHeartbeats 6400000 in
def tile_block122 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 2613501607059 4965470565220 = true) := ⟨by decide +kernel⟩
lemma block122 : slots 19 55 1 [(31,1,false),(53,1,false)] 2613501607059 4965470565220 = true := tile_block122.h

set_option maxHeartbeats 6400000 in
def tile_block123 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 75791546604711 143998653169800 = true) := ⟨by decide +kernel⟩
lemma block123 : slots 19 55 1 [(31,1,false),(53,1,false)] 75791546604711 143998653169800 = true := tile_block123.h

set_option maxHeartbeats 6400000 in
def tile_block124 : Tile (slots 19 55 1 [(31,1,false),(53,1,false)] 2197954851536619 4175960948702620 = true) := ⟨by decide +kernel⟩
lemma block124 : slots 19 55 1 [(31,1,false),(53,1,false)] 2197954851536619 4175960948702620 = true := tile_block124.h

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3695139 6778420 = true := by
  rw [slots]
  refine next_exp block105 ?_
  refine next_exp block120 ?_
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  refine next_exp block124 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block125 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 70207641 129128901 = true) := ⟨by decide +kernel⟩
lemma block125 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 70207641 129128901 = true := tile_block125.h

set_option maxHeartbeats 6400000 in
def tile_block126 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 1333945179 2453788040 = true) := ⟨by decide +kernel⟩
lemma block126 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 1333945179 2453788040 = true := tile_block126.h

set_option maxHeartbeats 6400000 in
def tile_block127 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 25344958401 46622311681 = true) := ⟨by decide +kernel⟩
lemma block127 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 25344958401 46622311681 = true := tile_block127.h

set_option maxHeartbeats 6400000 in
def tile_block128 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 481554209619 885824260860 = true) := ⟨by decide +kernel⟩
lemma block128 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 481554209619 885824260860 = true := tile_block128.h

set_option maxHeartbeats 6400000 in
def tile_block129 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 9149529982761 16830661295261 = true) := ⟨by decide +kernel⟩
lemma block129 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 9149529982761 16830661295261 = true := tile_block129.h

set_option maxHeartbeats 6400000 in
def tile_block130 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 173841069672459 319782564948880 = true) := ⟨by decide +kernel⟩
lemma block130 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 173841069672459 319782564948880 = true := tile_block130.h

set_option maxHeartbeats 6400000 in
def tile_block131 : Tile (slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3302980323776721 6075868734367641 = true) := ⟨by decide +kernel⟩
lemma block131 : slots 19 55 1 [(29,1,false),(31,1,false),(53,1,false)] 3302980323776721 6075868734367641 = true := tile_block131.h

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block104 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  refine next_exp block127 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block132 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 1361367 2372568 = true) := ⟨by decide +kernel⟩
lemma block132 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 1361367 2372568 = true := tile_block132.h

set_option maxHeartbeats 6400000 in
def tile_block133 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 9529569 16608097 = true) := ⟨by decide +kernel⟩
lemma block133 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 9529569 16608097 = true := tile_block133.h

set_option maxHeartbeats 6400000 in
def tile_block134 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 66706983 116256800 = true) := ⟨by decide +kernel⟩
lemma block134 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 66706983 116256800 = true := tile_block134.h

set_option maxHeartbeats 6400000 in
def tile_block135 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 466948881 813797721 = true) := ⟨by decide +kernel⟩
lemma block135 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 466948881 813797721 = true := tile_block135.h

set_option maxHeartbeats 6400000 in
def tile_block136 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 3268642167 5696584168 = true) := ⟨by decide +kernel⟩
lemma block136 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 3268642167 5696584168 = true := tile_block136.h

set_option maxHeartbeats 6400000 in
def tile_block137 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 22880495169 39876089297 = true) := ⟨by decide +kernel⟩
lemma block137 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 22880495169 39876089297 = true := tile_block137.h

set_option maxHeartbeats 6400000 in
def tile_block138 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 160163466183 279132625200 = true) := ⟨by decide +kernel⟩
lemma block138 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 160163466183 279132625200 = true := tile_block138.h

set_option maxHeartbeats 6400000 in
def tile_block139 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 1121144263281 1953928376521 = true) := ⟨by decide +kernel⟩
lemma block139 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 1121144263281 1953928376521 = true := tile_block139.h

set_option maxHeartbeats 6400000 in
def tile_block140 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 7848009842967 13677498635768 = true) := ⟨by decide +kernel⟩
lemma block140 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 7848009842967 13677498635768 = true := tile_block140.h

set_option maxHeartbeats 6400000 in
def tile_block141 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 54936068900769 95742490450497 = true) := ⟨by decide +kernel⟩
lemma block141 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 54936068900769 95742490450497 = true := tile_block141.h

set_option maxHeartbeats 6400000 in
def tile_block142 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 384552482305383 670197433153600 = true) := ⟨by decide +kernel⟩
lemma block142 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 384552482305383 670197433153600 = true := tile_block142.h

set_option maxHeartbeats 6400000 in
def tile_block143 : Tile (slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 2691867376137681 4691382032075321 = true) := ⟨by decide +kernel⟩
lemma block143 : slots 19 55 1 [(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 2691867376137681 4691382032075321 = true := tile_block143.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 55 1 [(7,2,false),(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block72 ?_
  refine next_exp block103 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  refine next_exp block138 ?_
  refine next_exp block139 ?_
  refine next_exp block140 ?_
  refine next_exp block141 ?_
  refine next_exp block142 ?_
  refine next_exp block143 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 55 1 [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(53,1,false)] 55 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 55 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (53:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(55^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (53:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=53) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 53 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 55 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=53) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 3593107917) res7 (by decide : 0 < (3593107917:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 53) dm4 res53 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 53 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 55) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part6

namespace Part7

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 49, 57, 59, 63, 81, 87, 93, 133, 147, 171, 177, 189, 203, 217, 261, 279, 399, 413, 441, 513, 531, 551, 567, 589, 609, 651, 783, 837, 899, 931, 1121, 1197, 1239, 1323, 1421, 1519, 1539, 1593, 1653, 1711, 1767, 1827, 1829, 1953, 2349, 2511, 2697, 2793, 2891, 3363, 3591, 3717, 3857, 3969, 4123, 4263, 4557, 4779, 4959, 5133, 5301, 5481, 5487, 5859, 6293, 7847, 8091, 8379, 8673, 10089, 10773, 11151, 11571, 11977, 12369, 12789, 12803, 13671, 14877, 15399, 15903, 16443, 16461, 17081, 17577, 18879, 23541, 24273, 25137, 26019, 26999, 28861, 30267, 32509, 33453, 34713, 34751, 35931, 37107, 38367, 38409, 41013, 44051, 44631, 46197, 47709, 49383, 51243, 53041, 54929, 56637, 70623, 72819, 75411, 78057, 80997, 83839, 86583, 89621, 90801, 97527, 104139, 104253, 107793, 111321, 115101, 115227, 119567, 123039, 132153, 138591, 148149, 153729, 159123, 164787, 169911, 211869, 227563, 234171, 242991, 243257, 251517, 259749, 268863, 292581, 312417, 312759, 323379, 333963, 345681, 358701, 371287, 396459, 461187, 477369, 494361, 509733, 635607, 682689, 728973, 729771, 754551, 779247, 806589, 836969, 877743, 938277, 970137, 1007779, 1037043, 1076103, 1113861, 1189377, 1383561, 1432107, 1483083, 1592941, 1702799, 2048067, 2186919, 2189313, 2263653, 2337741, 2419767, 2510907, 2599009, 2633229, 2814831, 3023337, 3228309, 3341583, 3568131, 4296321, 4449249, 4778823, 5108397, 6144201, 6567939, 6790959, 7054453, 7259301, 7532721, 7797027, 9070011, 9684927, 10024749, 14336469, 15325191, 18432603, 19703817, 21163359, 22598163, 23391081, 27210033, 30074247, 43009407, 45975573, 49381171, 63490077, 67794489, 70173243, 81630099, 129028221, 137926719, 148143513, 190470231, 210519729, 444430539, 571410693, 1333291617]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 3999874851 :=
  checked small middle 19 (3999874851/2) 79 3999874851 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 3999874851 7 13 :=
  rep_checked 3999874851 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 3999874851 19 37 :=
  rep_checked 3999874851 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 3999874851 29 47 :=
  rep_checked 3999874851 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 3999874851 31 76 :=
  rep_checked 3999874851 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res59 : Rep 3999874851 59 77 :=
  rep_checked 3999874851 59 77 [1, 3, 7, 9, 19, 21, 27, 29] (fun i => ([0, 1, 61, 3, 4, 64, 65, 7, 8, 9, 10, 11, 12, 13, 73, 74, 16, 17, 77, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 3999874851 7945344000) 61 96 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 3999874851 7945344000) 61 96 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 19 0 3999874851 7945344000) 157 42 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 19 0 3999874851 7945344000) 157 42 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (nextPrime 19 0 3999874851 7945344000) 199 243 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (nextPrime 19 0 3999874851 7945344000) 199 243 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 61 1 [] 3999874851 7945344000 = true := by
  rw [slots]
  exact many_cert (L:=441) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=96) (n:=285) row7 (window_cat (m:=42) (n:=243) row8 row9))

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (screen (nextPrime 19 0 235992616209 468907718400) 61 288 = true) := ⟨by decide +kernel⟩
lemma row11 : screen (nextPrime 19 0 235992616209 468907718400) 61 288 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
def tile_row12 : Tile (screen (nextPrime 19 0 235992616209 468907718400) 349 112 = true) := ⟨by decide +kernel⟩
lemma row12 : screen (nextPrime 19 0 235992616209 468907718400) 349 112 = true := tile_row12.h

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 61 1 [] 235992616209 468907718400 = true := by
  rw [slots]
  exact many_cert (L:=460) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=288) (n:=112) row11 row12)

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 19 61 1 [] 13923564356331 27665687808000 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 19 61 1 [] 13923564356331 27665687808000 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 19 61 1 [] 821490297023529 1632275713094400 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 19 61 1 [] 821490297023529 1632275713094400 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 61 1 [(59,1,false)] 67794489 132422400 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block10 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row17 : Tile (screen (nextPrime 19 0 123996120381 246553956000) 61 168 = true) := ⟨by decide +kernel⟩
lemma row17 : screen (nextPrime 19 0 123996120381 246553956000) 61 168 = true := tile_row17.h

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 19 0 123996120381 246553956000) 229 289 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 19 0 123996120381 246553956000) 229 289 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 61 1 [] 123996120381 246553956000 = true := by
  rw [slots]
  exact many_cert (L:=517) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=168) (n:=289) row17 row18)

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 61 1 [] 7315771102479 14550792636600 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 61 1 [] 7315771102479 14550792636600 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 19 61 1 [] 431630495046261 858500874792000 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 19 61 1 [] 431630495046261 858500874792000 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 61 1 [(59,1,false)] 2101629159 4109232600 = true := by
  rw [slots]
  refine next_exp block16 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 61 1 [(59,1,false)] 65150503929 127390348800 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 61 1 [(59,1,false)] 65150503929 127390348800 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 61 1 [(59,1,false)] 2019665621799 3949104951000 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 61 1 [(59,1,false)] 2019665621799 3949104951000 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 19 61 1 [(59,1,false)] 62609634275769 122422257619200 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 19 61 1 [(59,1,false)] 62609634275769 122422257619200 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 19 61 1 [(59,1,false)] 1940898662548839 3795089990333400 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 19 61 1 [(59,1,false)] 1940898662548839 3795089990333400 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 61 1 [(31,1,false),(59,1,false)] 2186919 4138200 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block15 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row28 : Tile (screen (nextPrime 19 0 115996370679 230679820800) 61 178 = true) := ⟨by decide +kernel⟩
lemma row28 : screen (nextPrime 19 0 115996370679 230679820800) 61 178 = true := tile_row28.h

set_option maxHeartbeats 6400000 in
def tile_row29 : Tile (screen (nextPrime 19 0 115996370679 230679820800) 239 292 = true) := ⟨by decide +kernel⟩
lemma row29 : screen (nextPrime 19 0 115996370679 230679820800) 239 292 = true := tile_row29.h

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 61 1 [] 115996370679 230679820800 = true := by
  rw [slots]
  exact many_cert (L:=530) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=178) (n:=292) row28 row29)

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 19 61 1 [] 6843785870061 13613954090880 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 19 61 1 [] 6843785870061 13613954090880 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 19 61 1 [] 403783366333599 803227136025600 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 19 61 1 [] 403783366333599 803227136025600 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 61 1 [(59,1,false)] 1966040181 3844663680 = true := by
  rw [slots]
  refine next_exp block27 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 19 61 1 [(59,1,false)] 60947245611 119304719820 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 19 61 1 [(59,1,false)] 60947245611 119304719820 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 19 61 1 [(59,1,false)] 1889364613941 3698566460160 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 19 61 1 [(59,1,false)] 1889364613941 3698566460160 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 19 61 1 [(59,1,false)] 58570303032171 114655680410700 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 19 61 1 [(59,1,false)] 58570303032171 114655680410700 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 61 1 [(59,1,false)] 1815679393997301 3554326212877440 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 61 1 [(59,1,false)] 1815679393997301 3554326212877440 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 61 1 [(31,1,false),(59,1,false)] 63420651 120145740 = true := by
  rw [slots]
  refine next_exp block26 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 1839198879 3484364400 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 19 61 1 [(31,1,false),(59,1,false)] 1839198879 3484364400 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 53336767491 101046705540 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 19 61 1 [(31,1,false),(59,1,false)] 53336767491 101046705540 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 1546766257239 2930354598600 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 61 1 [(31,1,false),(59,1,false)] 1546766257239 2930354598600 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 44856221459931 84980283497340 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 19 61 1 [(31,1,false),(59,1,false)] 44856221459931 84980283497340 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 1300830422337999 2464428221560800 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 19 61 1 [(31,1,false),(59,1,false)] 1300830422337999 2464428221560800 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 75411 137940 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block25 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row45 : Tile (screen (nextPrime 19 0 75997622169 151358803200) 61 210 = true) := ⟨by decide +kernel⟩
lemma row45 : screen (nextPrime 19 0 75997622169 151358803200) 61 210 = true := tile_row45.h

set_option maxHeartbeats 6400000 in
def tile_row46 : Tile (screen (nextPrime 19 0 75997622169 151358803200) 271 160 = true) := ⟨by decide +kernel⟩
lemma row46 : screen (nextPrime 19 0 75997622169 151358803200) 271 160 = true := tile_row46.h

set_option maxHeartbeats 6400000 in
def tile_row47 : Tile (screen (nextPrime 19 0 75997622169 151358803200) 431 286 = true) := ⟨by decide +kernel⟩
lemma row47 : screen (nextPrime 19 0 75997622169 151358803200) 431 286 = true := tile_row47.h

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 61 1 [] 75997622169 151358803200 = true := by
  rw [slots]
  exact many_cert (L:=716) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=210) (n:=446) row45 (window_cat (m:=160) (n:=286) row46 row47))

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 19 61 1 [] 4483859707971 8932692035520 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 19 61 1 [] 4483859707971 8932692035520 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 19 61 1 [] 264547722770289 527031352742400 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 19 61 1 [] 264547722770289 527031352742400 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 61 1 [(59,1,false)] 1288095291 2522646720 = true := by
  rw [slots]
  refine next_exp block44 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 19 61 1 [(59,1,false)] 39930954021 78280881030 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 19 61 1 [(59,1,false)] 39930954021 78280881030 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 19 61 1 [(59,1,false)] 1237859574651 2426786144640 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 19 61 1 [(59,1,false)] 1237859574651 2426786144640 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 19 61 1 [(59,1,false)] 38373646814181 75230449316550 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 19 61 1 [(59,1,false)] 38373646814181 75230449316550 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 19 61 1 [(59,1,false)] 1189583051239611 2332144007645760 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 19 61 1 [(59,1,false)] 1189583051239611 2332144007645760 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 61 1 [(31,1,false),(59,1,false)] 41551461 78832710 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 1204992369 2288776347 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 19 61 1 [(31,1,false),(59,1,false)] 1204992369 2288776347 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 34944778701 66377141820 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 19 61 1 [(31,1,false),(59,1,false)] 34944778701 66377141820 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 1013398582329 1924939740537 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 19 61 1 [(31,1,false),(59,1,false)] 1013398582329 1924939740537 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 29388558887541 55823255103330 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 19 61 1 [(31,1,false),(59,1,false)] 29388558887541 55823255103330 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 852268207738689 1618874400624327 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 19 61 1 [(31,1,false),(59,1,false)] 852268207738689 1618874400624327 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1432809 2627757 = true := by
  rw [slots]
  refine next_exp block42 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row63 : Tile (screen (nextPrime 19 0 1443954821211 2876214528000) 61 406 = true) := ⟨by decide +kernel⟩
lemma row63 : screen (nextPrime 19 0 1443954821211 2876214528000) 61 406 = true := tile_row63.h

set_option maxHeartbeats 6400000 in
def tile_row64 : Tile (screen (nextPrime 19 0 1443954821211 2876214528000) 467 274 = true) := ⟨by decide +kernel⟩
lemma row64 : screen (nextPrime 19 0 1443954821211 2876214528000) 467 274 = true := tile_row64.h

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 61 1 [] 1443954821211 2876214528000 = true := by
  rw [slots]
  exact many_cert (L:=740) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=406) (n:=274) row63 row64)

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 19 61 1 [] 85193334451449 169744594060800 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 19 61 1 [] 85193334451449 169744594060800 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 61 1 [(59,1,false)] 24473810529 47936908800 = true := by
  rw [slots]
  refine next_exp block62 ?_
  refine next_exp block65 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 19 61 1 [(59,1,false)] 758688126399 1487542201200 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 19 61 1 [(59,1,false)] 758688126399 1487542201200 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 19 61 1 [(59,1,false)] 23519331918369 46115306265600 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 19 61 1 [(59,1,false)] 23519331918369 46115306265600 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 19 61 1 [(59,1,false)] 729099289469439 1429575992262000 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 19 61 1 [(59,1,false)] 729099289469439 1429575992262000 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 61 1 [(31,1,false),(59,1,false)] 789477759 1498028400 = true := by
  rw [slots]
  refine next_exp block61 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 22894855011 43492757880 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 19 61 1 [(31,1,false),(59,1,false)] 22894855011 43492757880 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 663950795319 1261339912800 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 19 61 1 [(31,1,false),(59,1,false)] 663950795319 1261339912800 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 19254573064251 36578907405480 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 19 61 1 [(31,1,false),(59,1,false)] 19254573064251 36578907405480 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 558382618863279 1060788364693200 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 19 61 1 [(31,1,false),(59,1,false)] 558382618863279 1060788364693200 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 27223371 49934280 = true := by
  rw [slots]
  refine next_exp block60 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 517244049 948758217 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 517244049 948758217 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 9827636931 18026413020 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 9827636931 18026413020 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 186725101689 342501854277 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 186725101689 342501854277 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3547776932091 6507535238160 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3547776932091 6507535238160 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 67407761709729 123643169531937 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 67407761709729 123643169531937 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1280747472484851 2349220221113700 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1280747472484851 2349220221113700 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block41 ?_
  refine next_exp block59 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row84 : Tile (screen (nextPrime 19 0 27999123957 55756800000) 61 190 = true) := ⟨by decide +kernel⟩
lemma row84 : screen (nextPrime 19 0 27999123957 55756800000) 61 190 = true := tile_row84.h

set_option maxHeartbeats 6400000 in
def tile_row85 : Tile (screen (nextPrime 19 0 27999123957 55756800000) 251 62 = true) := ⟨by decide +kernel⟩
lemma row85 : screen (nextPrime 19 0 27999123957 55756800000) 251 62 = true := tile_row85.h

set_option maxHeartbeats 6400000 in
def tile_row86 : Tile (screen (nextPrime 19 0 27999123957 55756800000) 313 383 = true) := ⟨by decide +kernel⟩
lemma row86 : screen (nextPrime 19 0 27999123957 55756800000) 313 383 = true := tile_row86.h

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 61 1 [] 27999123957 55756800000 = true := by
  rw [slots]
  exact many_cert (L:=695) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=190) (n:=445) row84 (window_cat (m:=62) (n:=383) row85 row86))

set_option maxHeartbeats 6400000 in
def tile_row88 : Tile (screen (nextPrime 19 0 1651948313463 3290580480000) 61 442 = true) := ⟨by decide +kernel⟩
lemma row88 : screen (nextPrime 19 0 1651948313463 3290580480000) 61 442 = true := tile_row88.h

set_option maxHeartbeats 6400000 in
def tile_row89 : Tile (screen (nextPrime 19 0 1651948313463 3290580480000) 503 242 = true) := ⟨by decide +kernel⟩
lemma row89 : screen (nextPrime 19 0 1651948313463 3290580480000) 503 242 = true := tile_row89.h

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 61 1 [] 1651948313463 3290580480000 = true := by
  rw [slots]
  exact many_cert (L:=744) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=442) (n:=242) row88 row89)

set_option maxHeartbeats 6400000 in
def tile_block90 : Tile (slots 19 61 1 [] 97464950494317 194145177600000 = true) := ⟨by decide +kernel⟩
lemma block90 : slots 19 61 1 [] 97464950494317 194145177600000 = true := tile_block90.h

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 61 1 [(59,1,false)] 474561423 929280000 = true := by
  rw [slots]
  refine next_exp block83 ?_
  refine next_exp block87 ?_
  refine next_exp block90 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row93 : Tile (screen (nextPrime 19 0 867972842667 1730203200000) 61 406 = true) := ⟨by decide +kernel⟩
lemma row93 : screen (nextPrime 19 0 867972842667 1730203200000) 61 406 = true := tile_row93.h

set_option maxHeartbeats 6400000 in
def tile_row94 : Tile (screen (nextPrime 19 0 867972842667 1730203200000) 467 440 = true) := ⟨by decide +kernel⟩
lemma row94 : screen (nextPrime 19 0 867972842667 1730203200000) 467 440 = true := tile_row94.h

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 61 1 [] 867972842667 1730203200000 = true := by
  rw [slots]
  exact many_cert (L:=906) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=406) (n:=440) row93 row94)

set_option maxHeartbeats 6400000 in
def tile_block95 : Tile (slots 19 61 1 [] 51210397717353 102110825520000 = true) := ⟨by decide +kernel⟩
lemma block95 : slots 19 61 1 [] 51210397717353 102110825520000 = true := tile_block95.h

set_option maxHeartbeats 6400000 in
def tile_block96 : Tile (slots 19 61 1 [] 3021413465323827 6024567542400000 = true) := ⟨by decide +kernel⟩
lemma block96 : slots 19 61 1 [] 3021413465323827 6024567542400000 = true := tile_block96.h

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 61 1 [(59,1,false)] 14711404113 28836720000 = true := by
  rw [slots]
  refine next_exp block92 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block97 : Tile (slots 19 61 1 [(59,1,false)] 456053527503 893967360000 = true) := ⟨by decide +kernel⟩
lemma block97 : slots 19 61 1 [(59,1,false)] 456053527503 893967360000 = true := tile_block97.h

set_option maxHeartbeats 6400000 in
def tile_block98 : Tile (slots 19 61 1 [(59,1,false)] 14137659352593 27713017200000 = true) := ⟨by decide +kernel⟩
lemma block98 : slots 19 61 1 [(59,1,false)] 14137659352593 27713017200000 = true := tile_block98.h

set_option maxHeartbeats 6400000 in
def tile_block99 : Tile (slots 19 61 1 [(59,1,false)] 438267439930383 859103562240000 = true) := ⟨by decide +kernel⟩
lemma block99 : slots 19 61 1 [(59,1,false)] 438267439930383 859103562240000 = true := tile_block99.h

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 61 1 [(31,1,false),(59,1,false)] 15308433 29040000 = true := by
  rw [slots]
  refine next_exp block82 ?_
  refine next_exp block91 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row103 : Tile (screen (nextPrime 19 0 811974594753 1618805760000) 61 430 = true) := ⟨by decide +kernel⟩
lemma row103 : screen (nextPrime 19 0 811974594753 1618805760000) 61 430 = true := tile_row103.h

set_option maxHeartbeats 6400000 in
def tile_row104 : Tile (screen (nextPrime 19 0 811974594753 1618805760000) 491 457 = true) := ⟨by decide +kernel⟩
lemma row104 : screen (nextPrime 19 0 811974594753 1618805760000) 491 457 = true := tile_row104.h

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 61 1 [] 811974594753 1618805760000 = true := by
  rw [slots]
  exact many_cert (L:=947) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=430) (n:=457) row103 row104)

set_option maxHeartbeats 6400000 in
def tile_block105 : Tile (slots 19 61 1 [] 47906501090427 95536519936000 = true) := ⟨by decide +kernel⟩
lemma block105 : slots 19 61 1 [] 47906501090427 95536519936000 = true := tile_block105.h

set_option maxHeartbeats 6400000 in
def tile_block106 : Tile (slots 19 61 1 [] 2826483564335193 5636681656320000 = true) := ⟨by decide +kernel⟩
lemma block106 : slots 19 61 1 [] 2826483564335193 5636681656320000 = true := tile_block106.h

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 61 1 [(59,1,false)] 13762281267 26980096000 = true := by
  rw [slots]
  refine next_exp block102 ?_
  refine next_exp block105 ?_
  refine next_exp block106 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block107 : Tile (slots 19 61 1 [(59,1,false)] 426630719277 837226104000 = true) := ⟨by decide +kernel⟩
lemma block107 : slots 19 61 1 [(59,1,false)] 426630719277 837226104000 = true := tile_block107.h

set_option maxHeartbeats 6400000 in
def tile_block108 : Tile (slots 19 61 1 [(59,1,false)] 13225552297587 25954852352000 = true) := ⟨by decide +kernel⟩
lemma block108 : slots 19 61 1 [(59,1,false)] 13225552297587 25954852352000 = true := tile_block108.h

set_option maxHeartbeats 6400000 in
def tile_block109 : Tile (slots 19 61 1 [(59,1,false)] 409992121225197 804601266040000 = true) := ⟨by decide +kernel⟩
lemma block109 : slots 19 61 1 [(59,1,false)] 409992121225197 804601266040000 = true := tile_block109.h

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 61 1 [(31,1,false),(59,1,false)] 443944557 843128000 = true := by
  rw [slots]
  refine next_exp block101 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block110 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 12874392153 24451680000 = true) := ⟨by decide +kernel⟩
lemma block110 : slots 19 61 1 [(31,1,false),(59,1,false)] 12874392153 24451680000 = true := tile_block110.h

set_option maxHeartbeats 6400000 in
def tile_block111 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 373357372437 709099688000 = true) := ⟨by decide +kernel⟩
lemma block111 : slots 19 61 1 [(31,1,false),(59,1,false)] 373357372437 709099688000 = true := tile_block111.h

set_option maxHeartbeats 6400000 in
def tile_block112 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 10827363800673 20563891920000 = true) := ⟨by decide +kernel⟩
lemma block112 : slots 19 61 1 [(31,1,false),(59,1,false)] 10827363800673 20563891920000 = true := tile_block112.h

set_option maxHeartbeats 6400000 in
def tile_block113 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 313993550219517 596352866648000 = true) := ⟨by decide +kernel⟩
lemma block113 : slots 19 61 1 [(31,1,false),(59,1,false)] 313993550219517 596352866648000 = true := tile_block113.h

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 527877 968000 = true := by
  rw [slots]
  refine next_exp block81 ?_
  refine next_exp block100 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row118 : Tile (screen (nextPrime 19 0 531983355183 1062167040000) 61 778 = true) := ⟨by decide +kernel⟩
lemma row118 : screen (nextPrime 19 0 531983355183 1062167040000) 61 778 = true := tile_row118.h

set_option maxHeartbeats 6400000 in
def tile_row119 : Tile (screen (nextPrime 19 0 531983355183 1062167040000) 839 935 = true) := ⟨by decide +kernel⟩
lemma row119 : screen (nextPrime 19 0 531983355183 1062167040000) 839 935 = true := tile_row119.h

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 61 1 [] 531983355183 1062167040000 = true := by
  rw [slots]
  exact many_cert (L:=1773) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=778) (n:=935) row118 row119)

set_option maxHeartbeats 6400000 in
def tile_block120 : Tile (slots 19 61 1 [] 31387017955797 62685558144000 = true) := ⟨by decide +kernel⟩
lemma block120 : slots 19 61 1 [] 31387017955797 62685558144000 = true := tile_block120.h

set_option maxHeartbeats 6400000 in
def tile_block121 : Tile (slots 19 61 1 [] 1851834059392023 3698465633280000 = true) := ⟨by decide +kernel⟩
lemma block121 : slots 19 61 1 [] 1851834059392023 3698465633280000 = true := tile_block121.h

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 61 1 [(59,1,false)] 9016667037 17702784000 = true := by
  rw [slots]
  refine next_exp block117 ?_
  refine next_exp block120 ?_
  refine next_exp block121 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block122 : Tile (slots 19 61 1 [(59,1,false)] 279516678147 549339516000 = true) := ⟨by decide +kernel⟩
lemma block122 : slots 19 61 1 [(59,1,false)] 279516678147 549339516000 = true := tile_block122.h

set_option maxHeartbeats 6400000 in
def tile_block123 : Tile (slots 19 61 1 [(59,1,false)] 8665017022557 17030078208000 = true) := ⟨by decide +kernel⟩
lemma block123 : slots 19 61 1 [(59,1,false)] 8665017022557 17030078208000 = true := tile_block123.h

set_option maxHeartbeats 6400000 in
def tile_block124 : Tile (slots 19 61 1 [(59,1,false)] 268615527699267 527932977660000 = true) := ⟨by decide +kernel⟩
lemma block124 : slots 19 61 1 [(59,1,false)] 268615527699267 527932977660000 = true := tile_block124.h

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 61 1 [(31,1,false),(59,1,false)] 290860227 553212000 = true := by
  rw [slots]
  refine next_exp block116 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  refine next_exp block124 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block125 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 8434946583 16061588400 = true) := ⟨by decide +kernel⟩
lemma block125 : slots 19 61 1 [(31,1,false),(59,1,false)] 8434946583 16061588400 = true := tile_block125.h

set_option maxHeartbeats 6400000 in
def tile_block126 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 244613450907 465804504000 = true) := ⟨by decide +kernel⟩
lemma block126 : slots 19 61 1 [(31,1,false),(59,1,false)] 244613450907 465804504000 = true := tile_block126.h

set_option maxHeartbeats 6400000 in
def tile_block127 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 7093790076303 13508349056400 = true) := ⟨by decide +kernel⟩
lemma block127 : slots 19 61 1 [(31,1,false),(59,1,false)] 7093790076303 13508349056400 = true := tile_block127.h

set_option maxHeartbeats 6400000 in
def tile_block128 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 205719912212787 391742141076000 = true) := ⟨by decide +kernel⟩
lemma block128 : slots 19 61 1 [(31,1,false),(59,1,false)] 205719912212787 391742141076000 = true := tile_block128.h

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 10029663 18440400 = true := by
  rw [slots]
  refine next_exp block115 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  refine next_exp block127 ?_
  refine next_exp block128 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block129 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 190563597 350416000 = true) := ⟨by decide +kernel⟩
lemma block129 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 190563597 350416000 = true := tile_block129.h

set_option maxHeartbeats 6400000 in
def tile_block130 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3620708343 6657952400 = true) := ⟨by decide +kernel⟩
lemma block130 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3620708343 6657952400 = true := tile_block130.h

set_option maxHeartbeats 6400000 in
def tile_block131 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 68793458517 126501144000 = true) := ⟨by decide +kernel⟩
lemma block131 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 68793458517 126501144000 = true := tile_block131.h

set_option maxHeartbeats 6400000 in
def tile_block132 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1307075711823 2403521784400 = true) := ⟨by decide +kernel⟩
lemma block132 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1307075711823 2403521784400 = true := tile_block132.h

set_option maxHeartbeats 6400000 in
def tile_block133 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 24834438524637 45666913952000 = true) := ⟨by decide +kernel⟩
lemma block133 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 24834438524637 45666913952000 = true := tile_block133.h

set_option maxHeartbeats 6400000 in
def tile_block134 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 471854331968103 867671365136400 = true) := ⟨by decide +kernel⟩
lemma block134 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 471854331968103 867671365136400 = true := tile_block134.h

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block80 ?_
  refine next_exp block114 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row140 : Tile (screen (nextPrime 19 0 195993867699 390436992000) 61 252 = true) := ⟨by decide +kernel⟩
lemma row140 : screen (nextPrime 19 0 195993867699 390436992000) 61 252 = true := tile_row140.h

set_option maxHeartbeats 6400000 in
def tile_row141 : Tile (screen (nextPrime 19 0 195993867699 390436992000) 313 281 = true) := ⟨by decide +kernel⟩
lemma row141 : screen (nextPrime 19 0 195993867699 390436992000) 313 281 = true := tile_row141.h

set_option maxHeartbeats 6400000 in
def tile_row142 : Tile (screen (nextPrime 19 0 195993867699 390436992000) 594 165 = true) := ⟨by decide +kernel⟩
lemma row142 : screen (nextPrime 19 0 195993867699 390436992000) 594 165 = true := tile_row142.h

set_option maxHeartbeats 6400000 in
lemma block139 : slots 19 61 1 [] 195993867699 390436992000 = true := by
  rw [slots]
  exact many_cert (L:=758) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=252) (n:=446) row140 (window_cat (m:=281) (n:=165) row141 row142))

set_option maxHeartbeats 6400000 in
def tile_block143 : Tile (slots 19 61 1 [] 11563638194241 23042289811200 = true) := ⟨by decide +kernel⟩
lemma block143 : slots 19 61 1 [] 11563638194241 23042289811200 = true := tile_block143.h

set_option maxHeartbeats 6400000 in
def tile_block144 : Tile (slots 19 61 1 [] 682254653460219 1359501606144000 = true) := ⟨by decide +kernel⟩
lemma block144 : slots 19 61 1 [] 682254653460219 1359501606144000 = true := tile_block144.h

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 61 1 [(59,1,false)] 3321929961 6507283200 = true := by
  rw [slots]
  refine next_exp block139 ?_
  refine next_exp block143 ?_
  refine next_exp block144 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block145 : Tile (slots 19 61 1 [(59,1,false)] 102979828791 201929131800 = true) := ⟨by decide +kernel⟩
lemma block145 : slots 19 61 1 [(59,1,false)] 102979828791 201929131800 = true := tile_block145.h

set_option maxHeartbeats 6400000 in
def tile_block146 : Tile (slots 19 61 1 [(59,1,false)] 3192374692521 6260006438400 = true) := ⟨by decide +kernel⟩
lemma block146 : slots 19 61 1 [(59,1,false)] 3192374692521 6260006438400 = true := tile_block146.h

set_option maxHeartbeats 6400000 in
def tile_block147 : Tile (slots 19 61 1 [(59,1,false)] 98963615468151 194060402943000 = true) := ⟨by decide +kernel⟩
lemma block147 : slots 19 61 1 [(59,1,false)] 98963615468151 194060402943000 = true := tile_block147.h

set_option maxHeartbeats 6400000 in
def tile_block148 : Tile (slots 19 61 1 [(59,1,false)] 3067872079512681 6015872694585600 = true) := ⟨by decide +kernel⟩
lemma block148 : slots 19 61 1 [(59,1,false)] 3067872079512681 6015872694585600 = true := tile_block148.h

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 61 1 [(31,1,false),(59,1,false)] 107159031 203352600 = true := by
  rw [slots]
  refine next_exp block138 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  refine next_exp block147 ?_
  refine next_exp block148 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block149 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 3107611899 5904003820 = true) := ⟨by decide +kernel⟩
lemma block149 : slots 19 61 1 [(31,1,false),(59,1,false)] 3107611899 5904003820 = true := tile_block149.h

set_option maxHeartbeats 6400000 in
def tile_block150 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 90120745071 171222889200 = true) := ⟨by decide +kernel⟩
lemma block150 : slots 19 61 1 [(31,1,false),(59,1,false)] 90120745071 171222889200 = true := tile_block150.h

set_option maxHeartbeats 6400000 in
def tile_block151 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 2613501607059 4965470565220 = true) := ⟨by decide +kernel⟩
lemma block151 : slots 19 61 1 [(31,1,false),(59,1,false)] 2613501607059 4965470565220 = true := tile_block151.h

set_option maxHeartbeats 6400000 in
def tile_block152 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 75791546604711 143998653169800 = true) := ⟨by decide +kernel⟩
lemma block152 : slots 19 61 1 [(31,1,false),(59,1,false)] 75791546604711 143998653169800 = true := tile_block152.h

set_option maxHeartbeats 6400000 in
def tile_block153 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 2197954851536619 4175960948702620 = true) := ⟨by decide +kernel⟩
lemma block153 : slots 19 61 1 [(31,1,false),(59,1,false)] 2197954851536619 4175960948702620 = true := tile_block153.h

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3695139 6778420 = true := by
  rw [slots]
  refine next_exp block137 ?_
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  refine next_exp block151 ?_
  refine next_exp block152 ?_
  refine next_exp block153 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block154 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 70207641 129128901 = true) := ⟨by decide +kernel⟩
lemma block154 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 70207641 129128901 = true := tile_block154.h

set_option maxHeartbeats 6400000 in
def tile_block155 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1333945179 2453788040 = true) := ⟨by decide +kernel⟩
lemma block155 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1333945179 2453788040 = true := tile_block155.h

set_option maxHeartbeats 6400000 in
def tile_block156 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 25344958401 46622311681 = true) := ⟨by decide +kernel⟩
lemma block156 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 25344958401 46622311681 = true := tile_block156.h

set_option maxHeartbeats 6400000 in
def tile_block157 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 481554209619 885824260860 = true) := ⟨by decide +kernel⟩
lemma block157 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 481554209619 885824260860 = true := tile_block157.h

set_option maxHeartbeats 6400000 in
def tile_block158 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 9149529982761 16830661295261 = true) := ⟨by decide +kernel⟩
lemma block158 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 9149529982761 16830661295261 = true := tile_block158.h

set_option maxHeartbeats 6400000 in
def tile_block159 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 173841069672459 319782564948880 = true) := ⟨by decide +kernel⟩
lemma block159 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 173841069672459 319782564948880 = true := tile_block159.h

set_option maxHeartbeats 6400000 in
def tile_block160 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3302980323776721 6075868734367641 = true) := ⟨by decide +kernel⟩
lemma block160 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3302980323776721 6075868734367641 = true := tile_block160.h

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block136 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  refine next_exp block157 ?_
  refine next_exp block158 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row166 : Tile (screen (nextPrime 19 0 1371957073893 2733198336000) 61 402 = true) := ⟨by decide +kernel⟩
lemma row166 : screen (nextPrime 19 0 1371957073893 2733198336000) 61 402 = true := tile_row166.h

set_option maxHeartbeats 6400000 in
def tile_row167 : Tile (screen (nextPrime 19 0 1371957073893 2733198336000) 463 306 = true) := ⟨by decide +kernel⟩
lemma row167 : screen (nextPrime 19 0 1371957073893 2733198336000) 463 306 = true := tile_row167.h

set_option maxHeartbeats 6400000 in
lemma block165 : slots 19 61 1 [] 1371957073893 2733198336000 = true := by
  rw [slots]
  exact many_cert (L:=768) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=402) (n:=306) row166 row167)

set_option maxHeartbeats 6400000 in
def tile_block168 : Tile (slots 19 61 1 [] 80945467359687 161304255129600 = true) := ⟨by decide +kernel⟩
lemma block168 : slots 19 61 1 [] 80945467359687 161304255129600 = true := tile_block168.h

set_option maxHeartbeats 6400000 in
lemma block164 : slots 19 61 1 [(59,1,false)] 23253509727 45553305600 = true := by
  rw [slots]
  refine next_exp block165 ?_
  refine next_exp block168 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block169 : Tile (slots 19 61 1 [(59,1,false)] 720858801537 1413576014400 = true) := ⟨by decide +kernel⟩
lemma block169 : slots 19 61 1 [(59,1,false)] 720858801537 1413576014400 = true := tile_block169.h

set_option maxHeartbeats 6400000 in
def tile_block170 : Tile (slots 19 61 1 [(59,1,false)] 22346622847647 43822279987200 = true) := ⟨by decide +kernel⟩
lemma block170 : slots 19 61 1 [(59,1,false)] 22346622847647 43822279987200 = true := tile_block170.h

set_option maxHeartbeats 6400000 in
def tile_block171 : Tile (slots 19 61 1 [(59,1,false)] 692745308277057 1358492103144000 = true) := ⟨by decide +kernel⟩
lemma block171 : slots 19 61 1 [(59,1,false)] 692745308277057 1358492103144000 = true := tile_block171.h

set_option maxHeartbeats 6400000 in
lemma block163 : slots 19 61 1 [(31,1,false),(59,1,false)] 750113217 1423540800 = true := by
  rw [slots]
  refine next_exp block164 ?_
  refine next_exp block169 ?_
  refine next_exp block170 ?_
  refine next_exp block171 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block172 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 21753283293 41330134560 = true) := ⟨by decide +kernel⟩
lemma block172 : slots 19 61 1 [(31,1,false),(59,1,false)] 21753283293 41330134560 = true := tile_block172.h

set_option maxHeartbeats 6400000 in
def tile_block173 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 630845215497 1198621353600 = true) := ⟨by decide +kernel⟩
lemma block173 : slots 19 61 1 [(31,1,false),(59,1,false)] 630845215497 1198621353600 = true := tile_block173.h

set_option maxHeartbeats 6400000 in
def tile_block174 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 18294511249413 34760066705760 = true) := ⟨by decide +kernel⟩
lemma block174 : slots 19 61 1 [(31,1,false),(59,1,false)] 18294511249413 34760066705760 = true := tile_block174.h

set_option maxHeartbeats 6400000 in
def tile_block175 : Tile (slots 19 61 1 [(31,1,false),(59,1,false)] 530540826232977 1008041981918400 = true) := ⟨by decide +kernel⟩
lemma block175 : slots 19 61 1 [(31,1,false),(59,1,false)] 530540826232977 1008041981918400 = true := tile_block175.h

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 25865973 47451360 = true := by
  rw [slots]
  refine next_exp block163 ?_
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  refine next_exp block174 ?_
  refine next_exp block175 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block176 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 491453487 903948408 = true) := ⟨by decide +kernel⟩
lemma block176 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 491453487 903948408 = true := tile_block176.h

set_option maxHeartbeats 6400000 in
def tile_block177 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 9337616253 17177392320 = true) := ⟨by decide +kernel⟩
lemma block177 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 9337616253 17177392320 = true := tile_block177.h

set_option maxHeartbeats 6400000 in
def tile_block178 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 177414708807 326372826648 = true) := ⟨by decide +kernel⟩
lemma block178 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 177414708807 326372826648 = true := tile_block178.h

set_option maxHeartbeats 6400000 in
def tile_block179 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3370879467333 6201086078880 = true) := ⟨by decide +kernel⟩
lemma block179 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 3370879467333 6201086078880 = true := tile_block179.h

set_option maxHeartbeats 6400000 in
def tile_block180 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 64046709879327 117820637871288 = true) := ⟨by decide +kernel⟩
lemma block180 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 64046709879327 117820637871288 = true := tile_block180.h

set_option maxHeartbeats 6400000 in
def tile_block181 : Tile (slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1216887487707213 2238592121927040 = true) := ⟨by decide +kernel⟩
lemma block181 : slots 19 61 1 [(29,1,false),(31,1,false),(59,1,false)] 1216887487707213 2238592121927040 = true := tile_block181.h

set_option maxHeartbeats 6400000 in
lemma block161 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block162 ?_
  refine next_exp block176 ?_
  refine next_exp block177 ?_
  refine next_exp block178 ?_
  refine next_exp block179 ?_
  refine next_exp block180 ?_
  refine next_exp block181 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block182 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 9529569 16608097 = true) := ⟨by decide +kernel⟩
lemma block182 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 9529569 16608097 = true := tile_block182.h

set_option maxHeartbeats 6400000 in
def tile_block183 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 66706983 116256800 = true) := ⟨by decide +kernel⟩
lemma block183 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 66706983 116256800 = true := tile_block183.h

set_option maxHeartbeats 6400000 in
def tile_block184 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 466948881 813797721 = true) := ⟨by decide +kernel⟩
lemma block184 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 466948881 813797721 = true := tile_block184.h

set_option maxHeartbeats 6400000 in
def tile_block185 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 3268642167 5696584168 = true) := ⟨by decide +kernel⟩
lemma block185 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 3268642167 5696584168 = true := tile_block185.h

set_option maxHeartbeats 6400000 in
def tile_block186 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 22880495169 39876089297 = true) := ⟨by decide +kernel⟩
lemma block186 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 22880495169 39876089297 = true := tile_block186.h

set_option maxHeartbeats 6400000 in
def tile_block187 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 160163466183 279132625200 = true) := ⟨by decide +kernel⟩
lemma block187 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 160163466183 279132625200 = true := tile_block187.h

set_option maxHeartbeats 6400000 in
def tile_block188 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 1121144263281 1953928376521 = true) := ⟨by decide +kernel⟩
lemma block188 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 1121144263281 1953928376521 = true := tile_block188.h

set_option maxHeartbeats 6400000 in
def tile_block189 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 7848009842967 13677498635768 = true) := ⟨by decide +kernel⟩
lemma block189 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 7848009842967 13677498635768 = true := tile_block189.h

set_option maxHeartbeats 6400000 in
def tile_block190 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 54936068900769 95742490450497 = true) := ⟨by decide +kernel⟩
lemma block190 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 54936068900769 95742490450497 = true := tile_block190.h

set_option maxHeartbeats 6400000 in
def tile_block191 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 384552482305383 670197433153600 = true) := ⟨by decide +kernel⟩
lemma block191 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 384552482305383 670197433153600 = true := tile_block191.h

set_option maxHeartbeats 6400000 in
def tile_block192 : Tile (slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 2691867376137681 4691382032075321 = true) := ⟨by decide +kernel⟩
lemma block192 : slots 19 61 1 [(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 2691867376137681 4691382032075321 = true := tile_block192.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 61 1 [(7,2,false),(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block79 ?_
  refine next_exp block135 ?_
  refine next_exp block161 ?_
  refine next_exp block182 ?_
  refine next_exp block183 ?_
  refine next_exp block184 ?_
  refine next_exp block185 ?_
  refine next_exp block186 ?_
  refine next_exp block187 ?_
  refine next_exp block188 ?_
  refine next_exp block189 ?_
  refine next_exp block190 ?_
  refine next_exp block191 ?_
  refine next_exp block192 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 61 1 [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(59,1,false)] 61 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 61 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (59:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(61^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (59:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=59) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 59 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 61 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=59) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 3999874851) res7 (by decide : 0 < (3999874851:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 59) dm4 res59 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 59 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 61) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part7

namespace Part8

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 49, 57, 61, 63, 81, 87, 93, 133, 147, 171, 183, 189, 203, 217, 261, 279, 399, 427, 441, 513, 549, 551, 567, 589, 609, 651, 783, 837, 899, 931, 1159, 1197, 1281, 1323, 1421, 1519, 1539, 1647, 1653, 1767, 1769, 1827, 1891, 1953, 2349, 2511, 2697, 2793, 2989, 3477, 3591, 3843, 3857, 3969, 4123, 4263, 4557, 4941, 4959, 5301, 5307, 5481, 5673, 5859, 6293, 8091, 8113, 8379, 8967, 10431, 10773, 11529, 11571, 12369, 12383, 12789, 13237, 13671, 14877, 15903, 15921, 16443, 17019, 17081, 17577, 18879, 24273, 24339, 25137, 26901, 26999, 28861, 31293, 33611, 34587, 34713, 35929, 37107, 37149, 38367, 39711, 41013, 44051, 44631, 47709, 47763, 51057, 51243, 54839, 56637, 56791, 72819, 73017, 75411, 80703, 80997, 86583, 86681, 92659, 93879, 100833, 104139, 107787, 111321, 111447, 115101, 119133, 119567, 123039, 132153, 143289, 153171, 153729, 164517, 169911, 170373, 219051, 235277, 242109, 242991, 251503, 259749, 260043, 277977, 302499, 312417, 323361, 333963, 334341, 357399, 358701, 383873, 396459, 461187, 493551, 509733, 511119, 657153, 705831, 728973, 754509, 779247, 780129, 833931, 836969, 907497, 970083, 1003023, 1041941, 1072197, 1076103, 1151619, 1189377, 1383561, 1480653, 1533357, 1646939, 1760521, 2117493, 2186919, 2263527, 2337741, 2340387, 2501793, 2510907, 2687111, 2722491, 2910249, 3125823, 3228309, 3454857, 3568131, 4441959, 4600071, 4940817, 5281563, 6352479, 6790581, 7021161, 7293587, 7505379, 7532721, 8061333, 9377469, 9684927, 10364571, 14822451, 15844689, 19057437, 20371743, 21880761, 22598163, 24183999, 28132407, 31093713, 44467353, 47534067, 51055109, 65642283, 67794489, 72551997, 84397221, 133402059, 142602201, 153165327, 196926849, 217655991, 459495981, 590780547, 1378487943]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 4135463829 :=
  checked small middle 19 (4135463829/2) 79 4135463829 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 4135463829 7 13 :=
  rep_checked 4135463829 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 4135463829 19 37 :=
  rep_checked 4135463829 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 4135463829 29 47 :=
  rep_checked 4135463829 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 4135463829 31 76 :=
  rep_checked 4135463829 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 4135463829 61 79 :=
  rep_checked 4135463829 61 79 [1, 3, 7, 9, 19, 21, 27, 29] (fun i => ([0, 1, 63, 3, 4, 66, 67, 7, 8, 9, 10, 11, 12, 13, 75, 76, 16, 17, 79, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 4135463829 8210188800) 63 86 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 4135463829 8210188800) 63 86 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 19 0 4135463829 8210188800) 149 50 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 19 0 4135463829 8210188800) 149 50 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (nextPrime 19 0 4135463829 8210188800) 199 210 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (nextPrime 19 0 4135463829 8210188800) 199 210 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 63 1 [] 4135463829 8210188800 = true := by
  rw [slots]
  exact many_cert (L:=408) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=86) (n:=260) row7 (window_cat (m:=50) (n:=210) row8 row9))

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 19 63 1 [] 252263293569 500953939200 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 19 63 1 [] 252263293569 500953939200 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 19 63 1 [] 15388060907709 30558322713600 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 19 63 1 [] 15388060907709 30558322713600 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 19 63 1 [] 938671715370249 1864057817952000 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 19 63 1 [] 938671715370249 1864057817952000 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 63 1 [(61,1,false)] 67794489 132422400 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row15 : Tile (screen (nextPrime 19 0 128199378699 254772421200) 63 164 = true) := ⟨by decide +kernel⟩
lemma row15 : screen (nextPrime 19 0 128199378699 254772421200) 63 164 = true := tile_row15.h

set_option maxHeartbeats 6400000 in
def tile_row16 : Tile (screen (nextPrime 19 0 128199378699 254772421200) 227 246 = true) := ⟨by decide +kernel⟩
lemma row16 : screen (nextPrime 19 0 128199378699 254772421200) 227 246 = true := tile_row16.h

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 63 1 [] 128199378699 254772421200 = true := by
  rw [slots]
  exact many_cert (L:=472) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=164) (n:=246) row15 row16)

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 19 63 1 [] 7820162100639 15545226925800 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 19 63 1 [] 7820162100639 15545226925800 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 19 63 1 [] 477029888138979 948262951706400 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 19 63 1 [] 477029888138979 948262951706400 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 63 1 [(61,1,false)] 2101629159 4109232600 = true := by
  rw [slots]
  refine next_exp block14 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 63 1 [(61,1,false)] 65150503929 127390348800 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 63 1 [(61,1,false)] 65150503929 127390348800 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 19 63 1 [(61,1,false)] 2019665621799 3949104951000 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 19 63 1 [(61,1,false)] 2019665621799 3949104951000 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 19 63 1 [(61,1,false)] 62609634275769 122422257619200 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 19 63 1 [(61,1,false)] 62609634275769 122422257619200 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 63 1 [(61,1,false)] 1940898662548839 3795089990333400 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 63 1 [(61,1,false)] 1940898662548839 3795089990333400 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 63 1 [(31,1,false),(61,1,false)] 2186919 4138200 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block13 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row26 : Tile (screen (nextPrime 19 0 119928451041 238369148160) 63 166 = true) := ⟨by decide +kernel⟩
lemma row26 : screen (nextPrime 19 0 119928451041 238369148160) 63 166 = true := tile_row26.h

set_option maxHeartbeats 6400000 in
def tile_row27 : Tile (screen (nextPrime 19 0 119928451041 238369148160) 229 255 = true) := ⟨by decide +kernel⟩
lemma row27 : screen (nextPrime 19 0 119928451041 238369148160) 229 255 = true := tile_row27.h

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 63 1 [] 119928451041 238369148160 = true := by
  rw [slots]
  exact many_cert (L:=483) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=166) (n:=255) row26 row27)

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 19 63 1 [] 7315635513501 14544362701440 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 19 63 1 [] 7315635513501 14544362701440 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 19 63 1 [] 446253766323561 887209969451520 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 19 63 1 [] 446253766323561 887209969451520 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 63 1 [(61,1,false)] 1966040181 3844663680 = true := by
  rw [slots]
  refine next_exp block25 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 19 63 1 [(61,1,false)] 60947245611 119304719820 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 19 63 1 [(61,1,false)] 60947245611 119304719820 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 19 63 1 [(61,1,false)] 1889364613941 3698566460160 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 19 63 1 [(61,1,false)] 1889364613941 3698566460160 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 19 63 1 [(61,1,false)] 58570303032171 114655680410700 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 19 63 1 [(61,1,false)] 58570303032171 114655680410700 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 19 63 1 [(61,1,false)] 1815679393997301 3554326212877440 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 19 63 1 [(61,1,false)] 1815679393997301 3554326212877440 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 63 1 [(31,1,false),(61,1,false)] 63420651 120145740 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 1839198879 3484364400 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 19 63 1 [(31,1,false),(61,1,false)] 1839198879 3484364400 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 53336767491 101046705540 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 63 1 [(31,1,false),(61,1,false)] 53336767491 101046705540 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 1546766257239 2930354598600 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 19 63 1 [(31,1,false),(61,1,false)] 1546766257239 2930354598600 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 44856221459931 84980283497340 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 19 63 1 [(31,1,false),(61,1,false)] 44856221459931 84980283497340 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 1300830422337999 2464428221560800 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 63 1 [(31,1,false),(61,1,false)] 1300830422337999 2464428221560800 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 75411 137940 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block23 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row43 : Tile (screen (nextPrime 19 0 78573812751 156404096640) 63 188 = true) := ⟨by decide +kernel⟩
lemma row43 : screen (nextPrime 19 0 78573812751 156404096640) 63 188 = true := tile_row43.h

set_option maxHeartbeats 6400000 in
def tile_row44 : Tile (screen (nextPrime 19 0 78573812751 156404096640) 251 362 = true) := ⟨by decide +kernel⟩
lemma row44 : screen (nextPrime 19 0 78573812751 156404096640) 251 362 = true := tile_row44.h

set_option maxHeartbeats 6400000 in
def tile_row45 : Tile (screen (nextPrime 19 0 78573812751 156404096640) 613 22 = true) := ⟨by decide +kernel⟩
lemma row45 : screen (nextPrime 19 0 78573812751 156404096640) 613 22 = true := tile_row45.h

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 63 1 [] 78573812751 156404096640 = true := by
  rw [slots]
  exact many_cert (L:=634) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=188) (n:=384) row43 (window_cat (m:=362) (n:=22) row44 row45))

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 19 63 1 [] 4793002577811 9543172541760 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 19 63 1 [] 4793002577811 9543172541760 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 19 63 1 [] 292373157246471 582136047694080 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 19 63 1 [] 292373157246471 582136047694080 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 63 1 [(61,1,false)] 1288095291 2522646720 = true := by
  rw [slots]
  refine next_exp block42 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 19 63 1 [(61,1,false)] 39930954021 78280881030 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 19 63 1 [(61,1,false)] 39930954021 78280881030 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 19 63 1 [(61,1,false)] 1237859574651 2426786144640 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 19 63 1 [(61,1,false)] 1237859574651 2426786144640 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 19 63 1 [(61,1,false)] 38373646814181 75230449316550 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 19 63 1 [(61,1,false)] 38373646814181 75230449316550 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 19 63 1 [(61,1,false)] 1189583051239611 2332144007645760 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 19 63 1 [(61,1,false)] 1189583051239611 2332144007645760 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 63 1 [(31,1,false),(61,1,false)] 41551461 78832710 = true := by
  rw [slots]
  refine next_exp block41 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 1204992369 2288776347 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 19 63 1 [(31,1,false),(61,1,false)] 1204992369 2288776347 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 34944778701 66377141820 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 19 63 1 [(31,1,false),(61,1,false)] 34944778701 66377141820 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 1013398582329 1924939740537 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 19 63 1 [(31,1,false),(61,1,false)] 1013398582329 1924939740537 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 29388558887541 55823255103330 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 19 63 1 [(31,1,false),(61,1,false)] 29388558887541 55823255103330 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 852268207738689 1618874400624327 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 19 63 1 [(31,1,false),(61,1,false)] 852268207738689 1618874400624327 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 1432809 2627757 = true := by
  rw [slots]
  refine next_exp block40 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row61 : Tile (screen (nextPrime 19 0 1492902442269 2972088345600) 63 386 = true) := ⟨by decide +kernel⟩
lemma row61 : screen (nextPrime 19 0 1492902442269 2972088345600) 63 386 = true := tile_row61.h

set_option maxHeartbeats 6400000 in
def tile_row62 : Tile (screen (nextPrime 19 0 1492902442269 2972088345600) 449 205 = true) := ⟨by decide +kernel⟩
lemma row62 : screen (nextPrime 19 0 1492902442269 2972088345600) 449 205 = true := tile_row62.h

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 63 1 [] 1492902442269 2972088345600 = true := by
  rw [slots]
  exact many_cert (L:=653) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=386) (n:=205) row61 row62)

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 19 63 1 [] 91067048978409 181345325990400 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 19 63 1 [] 91067048978409 181345325990400 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 63 1 [(61,1,false)] 24473810529 47936908800 = true := by
  rw [slots]
  refine next_exp block60 ?_
  refine next_exp block63 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 19 63 1 [(61,1,false)] 758688126399 1487542201200 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 19 63 1 [(61,1,false)] 758688126399 1487542201200 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 19 63 1 [(61,1,false)] 23519331918369 46115306265600 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 19 63 1 [(61,1,false)] 23519331918369 46115306265600 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 19 63 1 [(61,1,false)] 729099289469439 1429575992262000 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 19 63 1 [(61,1,false)] 729099289469439 1429575992262000 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 63 1 [(31,1,false),(61,1,false)] 789477759 1498028400 = true := by
  rw [slots]
  refine next_exp block59 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 22894855011 43492757880 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 19 63 1 [(31,1,false),(61,1,false)] 22894855011 43492757880 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 663950795319 1261339912800 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 19 63 1 [(31,1,false),(61,1,false)] 663950795319 1261339912800 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 19254573064251 36578907405480 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 19 63 1 [(31,1,false),(61,1,false)] 19254573064251 36578907405480 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 558382618863279 1060788364693200 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 19 63 1 [(31,1,false),(61,1,false)] 558382618863279 1060788364693200 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 27223371 49934280 = true := by
  rw [slots]
  refine next_exp block58 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 517244049 948758217 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 517244049 948758217 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 9827636931 18026413020 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 9827636931 18026413020 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 186725101689 342501854277 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 186725101689 342501854277 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 3547776932091 6507535238160 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 3547776932091 6507535238160 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 67407761709729 123643169531937 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 67407761709729 123643169531937 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 1280747472484851 2349220221113700 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 1280747472484851 2349220221113700 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block39 ?_
  refine next_exp block57 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row82 : Tile (screen (nextPrime 19 0 28948246803 57615360000) 63 178 = true) := ⟨by decide +kernel⟩
lemma row82 : screen (nextPrime 19 0 28948246803 57615360000) 63 178 = true := tile_row82.h

set_option maxHeartbeats 6400000 in
def tile_row83 : Tile (screen (nextPrime 19 0 28948246803 57615360000) 241 180 = true) := ⟨by decide +kernel⟩
lemma row83 : screen (nextPrime 19 0 28948246803 57615360000) 241 180 = true := tile_row83.h

set_option maxHeartbeats 6400000 in
def tile_row84 : Tile (screen (nextPrime 19 0 28948246803 57615360000) 421 197 = true) := ⟨by decide +kernel⟩
lemma row84 : screen (nextPrime 19 0 28948246803 57615360000) 421 197 = true := tile_row84.h

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 63 1 [] 28948246803 57615360000 = true := by
  rw [slots]
  exact many_cert (L:=617) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=178) (n:=377) row82 (window_cat (m:=180) (n:=197) row83 row84))

set_option maxHeartbeats 6400000 in
def tile_row86 : Tile (screen (nextPrime 19 0 1765843054983 3515466240000) 63 424 = true) := ⟨by decide +kernel⟩
lemma row86 : screen (nextPrime 19 0 1765843054983 3515466240000) 63 424 = true := tile_row86.h

set_option maxHeartbeats 6400000 in
def tile_row87 : Tile (screen (nextPrime 19 0 1765843054983 3515466240000) 487 167 = true) := ⟨by decide +kernel⟩
lemma row87 : screen (nextPrime 19 0 1765843054983 3515466240000) 487 167 = true := tile_row87.h

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 63 1 [] 1765843054983 3515466240000 = true := by
  rw [slots]
  exact many_cert (L:=653) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=424) (n:=167) row86 row87)

set_option maxHeartbeats 6400000 in
def tile_block88 : Tile (slots 19 63 1 [] 107716426353963 214444369920000 = true) := ⟨by decide +kernel⟩
lemma block88 : slots 19 63 1 [] 107716426353963 214444369920000 = true := tile_block88.h

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 63 1 [(61,1,false)] 474561423 929280000 = true := by
  rw [slots]
  refine next_exp block81 ?_
  refine next_exp block85 ?_
  refine next_exp block88 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row91 : Tile (screen (nextPrime 19 0 897395650893 1787876640000) 63 358 = true) := ⟨by decide +kernel⟩
lemma row91 : screen (nextPrime 19 0 897395650893 1787876640000) 63 358 = true := tile_row91.h

set_option maxHeartbeats 6400000 in
def tile_row92 : Tile (screen (nextPrime 19 0 897395650893 1787876640000) 421 358 = true) := ⟨by decide +kernel⟩
lemma row92 : screen (nextPrime 19 0 897395650893 1787876640000) 421 358 = true := tile_row92.h

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 63 1 [] 897395650893 1787876640000 = true := by
  rw [slots]
  exact many_cert (L:=778) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=358) (n:=358) row91 row92)

set_option maxHeartbeats 6400000 in
def tile_block93 : Tile (slots 19 63 1 [] 54741134704473 109089311760000 = true) := ⟨by decide +kernel⟩
lemma block93 : slots 19 63 1 [] 54741134704473 109089311760000 = true := tile_block93.h

set_option maxHeartbeats 6400000 in
def tile_block94 : Tile (slots 19 63 1 [] 3339209216972853 6654476854080000 = true) := ⟨by decide +kernel⟩
lemma block94 : slots 19 63 1 [] 3339209216972853 6654476854080000 = true := tile_block94.h

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 63 1 [(61,1,false)] 14711404113 28836720000 = true := by
  rw [slots]
  refine next_exp block90 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block95 : Tile (slots 19 63 1 [(61,1,false)] 456053527503 893967360000 = true) := ⟨by decide +kernel⟩
lemma block95 : slots 19 63 1 [(61,1,false)] 456053527503 893967360000 = true := tile_block95.h

set_option maxHeartbeats 6400000 in
def tile_block96 : Tile (slots 19 63 1 [(61,1,false)] 14137659352593 27713017200000 = true) := ⟨by decide +kernel⟩
lemma block96 : slots 19 63 1 [(61,1,false)] 14137659352593 27713017200000 = true := tile_block96.h

set_option maxHeartbeats 6400000 in
def tile_block97 : Tile (slots 19 63 1 [(61,1,false)] 438267439930383 859103562240000 = true) := ⟨by decide +kernel⟩
lemma block97 : slots 19 63 1 [(61,1,false)] 438267439930383 859103562240000 = true := tile_block97.h

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 63 1 [(31,1,false),(61,1,false)] 15308433 29040000 = true := by
  rw [slots]
  refine next_exp block80 ?_
  refine next_exp block89 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row101 : Tile (screen (nextPrime 19 0 839499157287 1672765952000) 63 358 = true) := ⟨by decide +kernel⟩
lemma row101 : screen (nextPrime 19 0 839499157287 1672765952000) 63 358 = true := tile_row101.h

set_option maxHeartbeats 6400000 in
def tile_row102 : Tile (screen (nextPrime 19 0 839499157287 1672765952000) 421 388 = true) := ⟨by decide +kernel⟩
lemma row102 : screen (nextPrime 19 0 839499157287 1672765952000) 421 388 = true := tile_row102.h

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 63 1 [] 839499157287 1672765952000 = true := by
  rw [slots]
  exact many_cert (L:=808) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=358) (n:=388) row101 row102)

set_option maxHeartbeats 6400000 in
def tile_block103 : Tile (slots 19 63 1 [] 51209448594507 102065703168000 = true) := ⟨by decide +kernel⟩
lemma block103 : slots 19 63 1 [] 51209448594507 102065703168000 = true := tile_block103.h

set_option maxHeartbeats 6400000 in
def tile_block104 : Tile (slots 19 63 1 [] 3123776364264927 6226034873344000 = true) := ⟨by decide +kernel⟩
lemma block104 : slots 19 63 1 [] 3123776364264927 6226034873344000 = true := tile_block104.h

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 63 1 [(61,1,false)] 13762281267 26980096000 = true := by
  rw [slots]
  refine next_exp block100 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block105 : Tile (slots 19 63 1 [(61,1,false)] 426630719277 837226104000 = true) := ⟨by decide +kernel⟩
lemma block105 : slots 19 63 1 [(61,1,false)] 426630719277 837226104000 = true := tile_block105.h

set_option maxHeartbeats 6400000 in
def tile_block106 : Tile (slots 19 63 1 [(61,1,false)] 13225552297587 25954852352000 = true) := ⟨by decide +kernel⟩
lemma block106 : slots 19 63 1 [(61,1,false)] 13225552297587 25954852352000 = true := tile_block106.h

set_option maxHeartbeats 6400000 in
def tile_block107 : Tile (slots 19 63 1 [(61,1,false)] 409992121225197 804601266040000 = true) := ⟨by decide +kernel⟩
lemma block107 : slots 19 63 1 [(61,1,false)] 409992121225197 804601266040000 = true := tile_block107.h

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 63 1 [(31,1,false),(61,1,false)] 443944557 843128000 = true := by
  rw [slots]
  refine next_exp block99 ?_
  refine next_exp block105 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block108 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 12874392153 24451680000 = true) := ⟨by decide +kernel⟩
lemma block108 : slots 19 63 1 [(31,1,false),(61,1,false)] 12874392153 24451680000 = true := tile_block108.h

set_option maxHeartbeats 6400000 in
def tile_block109 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 373357372437 709099688000 = true) := ⟨by decide +kernel⟩
lemma block109 : slots 19 63 1 [(31,1,false),(61,1,false)] 373357372437 709099688000 = true := tile_block109.h

set_option maxHeartbeats 6400000 in
def tile_block110 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 10827363800673 20563891920000 = true) := ⟨by decide +kernel⟩
lemma block110 : slots 19 63 1 [(31,1,false),(61,1,false)] 10827363800673 20563891920000 = true := tile_block110.h

set_option maxHeartbeats 6400000 in
def tile_block111 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 313993550219517 596352866648000 = true) := ⟨by decide +kernel⟩
lemma block111 : slots 19 63 1 [(31,1,false),(61,1,false)] 313993550219517 596352866648000 = true := tile_block111.h

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 527877 968000 = true := by
  rw [slots]
  refine next_exp block79 ?_
  refine next_exp block98 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row116 : Tile (screen (nextPrime 19 0 550016689257 1097572608000) 63 556 = true) := ⟨by decide +kernel⟩
lemma row116 : screen (nextPrime 19 0 550016689257 1097572608000) 63 556 = true := tile_row116.h

set_option maxHeartbeats 6400000 in
def tile_row117 : Tile (screen (nextPrime 19 0 550016689257 1097572608000) 619 300 = true) := ⟨by decide +kernel⟩
lemma row117 : screen (nextPrime 19 0 550016689257 1097572608000) 619 300 = true := tile_row117.h

set_option maxHeartbeats 6400000 in
def tile_row118 : Tile (screen (nextPrime 19 0 550016689257 1097572608000) 919 423 = true) := ⟨by decide +kernel⟩
lemma row118 : screen (nextPrime 19 0 550016689257 1097572608000) 919 423 = true := tile_row118.h

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 63 1 [] 550016689257 1097572608000 = true := by
  rw [slots]
  exact many_cert (L:=1341) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=556) (n:=723) row116 (window_cat (m:=300) (n:=423) row117 row118))

set_option maxHeartbeats 6400000 in
def tile_block119 : Tile (slots 19 63 1 [] 33551018044677 66969631872000 = true) := ⟨by decide +kernel⟩
lemma block119 : slots 19 63 1 [] 33551018044677 66969631872000 = true := tile_block119.h

set_option maxHeartbeats 6400000 in
def tile_block120 : Tile (slots 19 63 1 [] 2046612100725297 4085165246976000 = true) := ⟨by decide +kernel⟩
lemma block120 : slots 19 63 1 [] 2046612100725297 4085165246976000 = true := tile_block120.h

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 63 1 [(61,1,false)] 9016667037 17702784000 = true := by
  rw [slots]
  refine next_exp block115 ?_
  refine next_exp block119 ?_
  refine next_exp block120 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block121 : Tile (slots 19 63 1 [(61,1,false)] 279516678147 549339516000 = true) := ⟨by decide +kernel⟩
lemma block121 : slots 19 63 1 [(61,1,false)] 279516678147 549339516000 = true := tile_block121.h

set_option maxHeartbeats 6400000 in
def tile_block122 : Tile (slots 19 63 1 [(61,1,false)] 8665017022557 17030078208000 = true) := ⟨by decide +kernel⟩
lemma block122 : slots 19 63 1 [(61,1,false)] 8665017022557 17030078208000 = true := tile_block122.h

set_option maxHeartbeats 6400000 in
def tile_block123 : Tile (slots 19 63 1 [(61,1,false)] 268615527699267 527932977660000 = true) := ⟨by decide +kernel⟩
lemma block123 : slots 19 63 1 [(61,1,false)] 268615527699267 527932977660000 = true := tile_block123.h

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 63 1 [(31,1,false),(61,1,false)] 290860227 553212000 = true := by
  rw [slots]
  refine next_exp block114 ?_
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block124 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 8434946583 16061588400 = true) := ⟨by decide +kernel⟩
lemma block124 : slots 19 63 1 [(31,1,false),(61,1,false)] 8434946583 16061588400 = true := tile_block124.h

set_option maxHeartbeats 6400000 in
def tile_block125 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 244613450907 465804504000 = true) := ⟨by decide +kernel⟩
lemma block125 : slots 19 63 1 [(31,1,false),(61,1,false)] 244613450907 465804504000 = true := tile_block125.h

set_option maxHeartbeats 6400000 in
def tile_block126 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 7093790076303 13508349056400 = true) := ⟨by decide +kernel⟩
lemma block126 : slots 19 63 1 [(31,1,false),(61,1,false)] 7093790076303 13508349056400 = true := tile_block126.h

set_option maxHeartbeats 6400000 in
def tile_block127 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 205719912212787 391742141076000 = true) := ⟨by decide +kernel⟩
lemma block127 : slots 19 63 1 [(31,1,false),(61,1,false)] 205719912212787 391742141076000 = true := tile_block127.h

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 10029663 18440400 = true := by
  rw [slots]
  refine next_exp block113 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  refine next_exp block127 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block128 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 190563597 350416000 = true) := ⟨by decide +kernel⟩
lemma block128 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 190563597 350416000 = true := tile_block128.h

set_option maxHeartbeats 6400000 in
def tile_block129 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 3620708343 6657952400 = true) := ⟨by decide +kernel⟩
lemma block129 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 3620708343 6657952400 = true := tile_block129.h

set_option maxHeartbeats 6400000 in
def tile_block130 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 68793458517 126501144000 = true) := ⟨by decide +kernel⟩
lemma block130 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 68793458517 126501144000 = true := tile_block130.h

set_option maxHeartbeats 6400000 in
def tile_block131 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 1307075711823 2403521784400 = true) := ⟨by decide +kernel⟩
lemma block131 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 1307075711823 2403521784400 = true := tile_block131.h

set_option maxHeartbeats 6400000 in
def tile_block132 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 24834438524637 45666913952000 = true) := ⟨by decide +kernel⟩
lemma block132 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 24834438524637 45666913952000 = true := tile_block132.h

set_option maxHeartbeats 6400000 in
def tile_block133 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 471854331968103 867671365136400 = true) := ⟨by decide +kernel⟩
lemma block133 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 471854331968103 867671365136400 = true := tile_block133.h

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block78 ?_
  refine next_exp block112 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row139 : Tile (screen (nextPrime 19 0 202637727621 403451558400) 63 208 = true) := ⟨by decide +kernel⟩
lemma row139 : screen (nextPrime 19 0 202637727621 403451558400) 63 208 = true := tile_row139.h

set_option maxHeartbeats 6400000 in
def tile_row140 : Tile (screen (nextPrime 19 0 202637727621 403451558400) 271 396 = true) := ⟨by decide +kernel⟩
lemma row140 : screen (nextPrime 19 0 202637727621 403451558400) 271 396 = true := tile_row140.h

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 63 1 [] 202637727621 403451558400 = true := by
  rw [slots]
  exact many_cert (L:=666) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=208) (n:=396) row139 row140)

set_option maxHeartbeats 6400000 in
def tile_block141 : Tile (slots 19 63 1 [] 12360901384881 24617052345600 = true) := ⟨by decide +kernel⟩
lemma block141 : slots 19 63 1 [] 12360901384881 24617052345600 = true := tile_block141.h

set_option maxHeartbeats 6400000 in
def tile_block142 : Tile (slots 19 63 1 [] 754014984477741 1501646700364800 = true) := ⟨by decide +kernel⟩
lemma block142 : slots 19 63 1 [] 754014984477741 1501646700364800 = true := tile_block142.h

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 63 1 [(61,1,false)] 3321929961 6507283200 = true := by
  rw [slots]
  refine next_exp block138 ?_
  refine next_exp block141 ?_
  refine next_exp block142 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block143 : Tile (slots 19 63 1 [(61,1,false)] 102979828791 201929131800 = true) := ⟨by decide +kernel⟩
lemma block143 : slots 19 63 1 [(61,1,false)] 102979828791 201929131800 = true := tile_block143.h

set_option maxHeartbeats 6400000 in
def tile_block144 : Tile (slots 19 63 1 [(61,1,false)] 3192374692521 6260006438400 = true) := ⟨by decide +kernel⟩
lemma block144 : slots 19 63 1 [(61,1,false)] 3192374692521 6260006438400 = true := tile_block144.h

set_option maxHeartbeats 6400000 in
def tile_block145 : Tile (slots 19 63 1 [(61,1,false)] 98963615468151 194060402943000 = true) := ⟨by decide +kernel⟩
lemma block145 : slots 19 63 1 [(61,1,false)] 98963615468151 194060402943000 = true := tile_block145.h

set_option maxHeartbeats 6400000 in
def tile_block146 : Tile (slots 19 63 1 [(61,1,false)] 3067872079512681 6015872694585600 = true) := ⟨by decide +kernel⟩
lemma block146 : slots 19 63 1 [(61,1,false)] 3067872079512681 6015872694585600 = true := tile_block146.h

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 63 1 [(31,1,false),(61,1,false)] 107159031 203352600 = true := by
  rw [slots]
  refine next_exp block137 ?_
  refine next_exp block143 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block147 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 3107611899 5904003820 = true) := ⟨by decide +kernel⟩
lemma block147 : slots 19 63 1 [(31,1,false),(61,1,false)] 3107611899 5904003820 = true := tile_block147.h

set_option maxHeartbeats 6400000 in
def tile_block148 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 90120745071 171222889200 = true) := ⟨by decide +kernel⟩
lemma block148 : slots 19 63 1 [(31,1,false),(61,1,false)] 90120745071 171222889200 = true := tile_block148.h

set_option maxHeartbeats 6400000 in
def tile_block149 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 2613501607059 4965470565220 = true) := ⟨by decide +kernel⟩
lemma block149 : slots 19 63 1 [(31,1,false),(61,1,false)] 2613501607059 4965470565220 = true := tile_block149.h

set_option maxHeartbeats 6400000 in
def tile_block150 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 75791546604711 143998653169800 = true) := ⟨by decide +kernel⟩
lemma block150 : slots 19 63 1 [(31,1,false),(61,1,false)] 75791546604711 143998653169800 = true := tile_block150.h

set_option maxHeartbeats 6400000 in
def tile_block151 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 2197954851536619 4175960948702620 = true) := ⟨by decide +kernel⟩
lemma block151 : slots 19 63 1 [(31,1,false),(61,1,false)] 2197954851536619 4175960948702620 = true := tile_block151.h

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 3695139 6778420 = true := by
  rw [slots]
  refine next_exp block136 ?_
  refine next_exp block147 ?_
  refine next_exp block148 ?_
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  refine next_exp block151 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block152 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 70207641 129128901 = true) := ⟨by decide +kernel⟩
lemma block152 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 70207641 129128901 = true := tile_block152.h

set_option maxHeartbeats 6400000 in
def tile_block153 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 1333945179 2453788040 = true) := ⟨by decide +kernel⟩
lemma block153 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 1333945179 2453788040 = true := tile_block153.h

set_option maxHeartbeats 6400000 in
def tile_block154 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 25344958401 46622311681 = true) := ⟨by decide +kernel⟩
lemma block154 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 25344958401 46622311681 = true := tile_block154.h

set_option maxHeartbeats 6400000 in
def tile_block155 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 481554209619 885824260860 = true) := ⟨by decide +kernel⟩
lemma block155 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 481554209619 885824260860 = true := tile_block155.h

set_option maxHeartbeats 6400000 in
def tile_block156 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 9149529982761 16830661295261 = true) := ⟨by decide +kernel⟩
lemma block156 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 9149529982761 16830661295261 = true := tile_block156.h

set_option maxHeartbeats 6400000 in
def tile_block157 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 173841069672459 319782564948880 = true) := ⟨by decide +kernel⟩
lemma block157 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 173841069672459 319782564948880 = true := tile_block157.h

set_option maxHeartbeats 6400000 in
def tile_block158 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 3302980323776721 6075868734367641 = true) := ⟨by decide +kernel⟩
lemma block158 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 3302980323776721 6075868734367641 = true := tile_block158.h

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block135 ?_
  refine next_exp block152 ?_
  refine next_exp block153 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  refine next_exp block157 ?_
  refine next_exp block158 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row164 : Tile (screen (nextPrime 19 0 1418464093347 2824304947200) 63 376 = true) := ⟨by decide +kernel⟩
lemma row164 : screen (nextPrime 19 0 1418464093347 2824304947200) 63 376 = true := tile_row164.h

set_option maxHeartbeats 6400000 in
def tile_row165 : Tile (screen (nextPrime 19 0 1418464093347 2824304947200) 439 236 = true) := ⟨by decide +kernel⟩
lemma row165 : screen (nextPrime 19 0 1418464093347 2824304947200) 439 236 = true := tile_row165.h

set_option maxHeartbeats 6400000 in
lemma block163 : slots 19 63 1 [] 1418464093347 2824304947200 = true := by
  rw [slots]
  exact many_cert (L:=674) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=376) (n:=236) row164 row165)

set_option maxHeartbeats 6400000 in
def tile_block166 : Tile (slots 19 63 1 [] 86526309694167 172328155084800 = true) := ⟨by decide +kernel⟩
lemma block166 : slots 19 63 1 [] 86526309694167 172328155084800 = true := tile_block166.h

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 63 1 [(61,1,false)] 23253509727 45553305600 = true := by
  rw [slots]
  refine next_exp block163 ?_
  refine next_exp block166 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block167 : Tile (slots 19 63 1 [(61,1,false)] 720858801537 1413576014400 = true) := ⟨by decide +kernel⟩
lemma block167 : slots 19 63 1 [(61,1,false)] 720858801537 1413576014400 = true := tile_block167.h

set_option maxHeartbeats 6400000 in
def tile_block168 : Tile (slots 19 63 1 [(61,1,false)] 22346622847647 43822279987200 = true) := ⟨by decide +kernel⟩
lemma block168 : slots 19 63 1 [(61,1,false)] 22346622847647 43822279987200 = true := tile_block168.h

set_option maxHeartbeats 6400000 in
def tile_block169 : Tile (slots 19 63 1 [(61,1,false)] 692745308277057 1358492103144000 = true) := ⟨by decide +kernel⟩
lemma block169 : slots 19 63 1 [(61,1,false)] 692745308277057 1358492103144000 = true := tile_block169.h

set_option maxHeartbeats 6400000 in
lemma block161 : slots 19 63 1 [(31,1,false),(61,1,false)] 750113217 1423540800 = true := by
  rw [slots]
  refine next_exp block162 ?_
  refine next_exp block167 ?_
  refine next_exp block168 ?_
  refine next_exp block169 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block170 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 21753283293 41330134560 = true) := ⟨by decide +kernel⟩
lemma block170 : slots 19 63 1 [(31,1,false),(61,1,false)] 21753283293 41330134560 = true := tile_block170.h

set_option maxHeartbeats 6400000 in
def tile_block171 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 630845215497 1198621353600 = true) := ⟨by decide +kernel⟩
lemma block171 : slots 19 63 1 [(31,1,false),(61,1,false)] 630845215497 1198621353600 = true := tile_block171.h

set_option maxHeartbeats 6400000 in
def tile_block172 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 18294511249413 34760066705760 = true) := ⟨by decide +kernel⟩
lemma block172 : slots 19 63 1 [(31,1,false),(61,1,false)] 18294511249413 34760066705760 = true := tile_block172.h

set_option maxHeartbeats 6400000 in
def tile_block173 : Tile (slots 19 63 1 [(31,1,false),(61,1,false)] 530540826232977 1008041981918400 = true) := ⟨by decide +kernel⟩
lemma block173 : slots 19 63 1 [(31,1,false),(61,1,false)] 530540826232977 1008041981918400 = true := tile_block173.h

set_option maxHeartbeats 6400000 in
lemma block160 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 25865973 47451360 = true := by
  rw [slots]
  refine next_exp block161 ?_
  refine next_exp block170 ?_
  refine next_exp block171 ?_
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block174 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 491453487 903948408 = true) := ⟨by decide +kernel⟩
lemma block174 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 491453487 903948408 = true := tile_block174.h

set_option maxHeartbeats 6400000 in
def tile_block175 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 9337616253 17177392320 = true) := ⟨by decide +kernel⟩
lemma block175 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 9337616253 17177392320 = true := tile_block175.h

set_option maxHeartbeats 6400000 in
def tile_block176 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 177414708807 326372826648 = true) := ⟨by decide +kernel⟩
lemma block176 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 177414708807 326372826648 = true := tile_block176.h

set_option maxHeartbeats 6400000 in
def tile_block177 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 3370879467333 6201086078880 = true) := ⟨by decide +kernel⟩
lemma block177 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 3370879467333 6201086078880 = true := tile_block177.h

set_option maxHeartbeats 6400000 in
def tile_block178 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 64046709879327 117820637871288 = true) := ⟨by decide +kernel⟩
lemma block178 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 64046709879327 117820637871288 = true := tile_block178.h

set_option maxHeartbeats 6400000 in
def tile_block179 : Tile (slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 1216887487707213 2238592121927040 = true) := ⟨by decide +kernel⟩
lemma block179 : slots 19 63 1 [(29,1,false),(31,1,false),(61,1,false)] 1216887487707213 2238592121927040 = true := tile_block179.h

set_option maxHeartbeats 6400000 in
lemma block159 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block160 ?_
  refine next_exp block174 ?_
  refine next_exp block175 ?_
  refine next_exp block176 ?_
  refine next_exp block177 ?_
  refine next_exp block178 ?_
  refine next_exp block179 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block180 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 9529569 16608097 = true) := ⟨by decide +kernel⟩
lemma block180 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 9529569 16608097 = true := tile_block180.h

set_option maxHeartbeats 6400000 in
def tile_block181 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 66706983 116256800 = true) := ⟨by decide +kernel⟩
lemma block181 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 66706983 116256800 = true := tile_block181.h

set_option maxHeartbeats 6400000 in
def tile_block182 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 466948881 813797721 = true) := ⟨by decide +kernel⟩
lemma block182 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 466948881 813797721 = true := tile_block182.h

set_option maxHeartbeats 6400000 in
def tile_block183 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 3268642167 5696584168 = true) := ⟨by decide +kernel⟩
lemma block183 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 3268642167 5696584168 = true := tile_block183.h

set_option maxHeartbeats 6400000 in
def tile_block184 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 22880495169 39876089297 = true) := ⟨by decide +kernel⟩
lemma block184 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 22880495169 39876089297 = true := tile_block184.h

set_option maxHeartbeats 6400000 in
def tile_block185 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 160163466183 279132625200 = true) := ⟨by decide +kernel⟩
lemma block185 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 160163466183 279132625200 = true := tile_block185.h

set_option maxHeartbeats 6400000 in
def tile_block186 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 1121144263281 1953928376521 = true) := ⟨by decide +kernel⟩
lemma block186 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 1121144263281 1953928376521 = true := tile_block186.h

set_option maxHeartbeats 6400000 in
def tile_block187 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 7848009842967 13677498635768 = true) := ⟨by decide +kernel⟩
lemma block187 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 7848009842967 13677498635768 = true := tile_block187.h

set_option maxHeartbeats 6400000 in
def tile_block188 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 54936068900769 95742490450497 = true) := ⟨by decide +kernel⟩
lemma block188 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 54936068900769 95742490450497 = true := tile_block188.h

set_option maxHeartbeats 6400000 in
def tile_block189 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 384552482305383 670197433153600 = true) := ⟨by decide +kernel⟩
lemma block189 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 384552482305383 670197433153600 = true := tile_block189.h

set_option maxHeartbeats 6400000 in
def tile_block190 : Tile (slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 2691867376137681 4691382032075321 = true) := ⟨by decide +kernel⟩
lemma block190 : slots 19 63 1 [(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 2691867376137681 4691382032075321 = true := tile_block190.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 63 1 [(7,2,false),(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block77 ?_
  refine next_exp block134 ?_
  refine next_exp block159 ?_
  refine next_exp block180 ?_
  refine next_exp block181 ?_
  refine next_exp block182 ?_
  refine next_exp block183 ?_
  refine next_exp block184 ?_
  refine next_exp block185 ?_
  refine next_exp block186 ?_
  refine next_exp block187 ?_
  refine next_exp block188 ?_
  refine next_exp block189 ?_
  refine next_exp block190 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 63 1 [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(61,1,false)] 63 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 63 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (61:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(63^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=61) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 61 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 63 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=61) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 4135463829) res7 (by decide : 0 < (4135463829:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 61) dm4 res61 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 61 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 63) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part8

namespace Part9

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 49, 57, 63, 67, 81, 87, 93, 133, 147, 171, 189, 201, 203, 217, 261, 279, 399, 441, 469, 513, 551, 567, 589, 603, 609, 651, 783, 837, 899, 931, 1197, 1273, 1323, 1407, 1421, 1519, 1539, 1653, 1767, 1809, 1827, 1943, 1953, 2077, 2349, 2511, 2697, 2793, 3283, 3591, 3819, 3857, 3969, 4123, 4221, 4263, 4557, 4959, 5301, 5427, 5481, 5829, 5859, 6231, 6293, 8091, 8379, 8911, 9849, 10773, 11457, 11571, 12369, 12663, 12789, 13601, 13671, 14539, 14877, 15903, 16443, 17081, 17487, 17577, 18693, 18879, 24273, 25137, 26733, 26999, 28861, 29547, 34371, 34713, 36917, 37107, 37989, 38367, 39463, 40803, 41013, 43617, 44051, 44631, 47709, 51243, 52461, 56079, 56637, 60233, 62377, 72819, 75411, 80199, 80997, 86583, 88641, 95207, 101773, 103113, 104139, 110751, 111321, 115101, 118389, 119567, 122409, 123039, 130851, 132153, 153729, 157383, 168237, 169911, 180699, 187131, 240597, 242991, 258419, 259749, 265923, 276241, 285621, 305319, 312417, 332253, 333963, 355167, 358701, 367227, 392553, 396459, 421631, 461187, 509733, 542097, 561393, 721791, 728973, 775257, 779247, 828723, 836969, 856863, 915957, 996759, 1065501, 1076103, 1101681, 1144427, 1177659, 1189377, 1264893, 1383561, 1626291, 1684179, 1808933, 1933687, 2186919, 2325771, 2337741, 2486169, 2510907, 2570589, 2747871, 2951417, 2990277, 3196503, 3228309, 3433281, 3568131, 3794679, 4878873, 5052537, 5426799, 5801061, 6977313, 7458507, 7532721, 7711767, 8010989, 8243613, 8854251, 9684927, 10299843, 11384037, 16280397, 17403183, 20931939, 22375521, 22598163, 24032967, 26562753, 30899529, 34152111, 48841191, 52209549, 56076923, 67794489, 72098901, 79688259, 92698587, 146523573, 156628647, 168230769, 216296703, 239064777, 504692307, 648890109, 1514076921]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 4542230763 :=
  checked small middle 19 (4542230763/2) 79 4542230763 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 4542230763 7 13 :=
  rep_checked 4542230763 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 4542230763 19 37 :=
  rep_checked 4542230763 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 4542230763 29 47 :=
  rep_checked 4542230763 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 4542230763 31 76 :=
  rep_checked 4542230763 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 4542230763 67 85 :=
  rep_checked 4542230763 67 85 [1, 3, 7, 9, 19, 21, 27, 29] (fun i => ([0, 1, 69, 3, 4, 72, 73, 7, 8, 9, 10, 11, 12, 13, 81, 82, 16, 17, 85, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 4542230763 9004723200) 69 44 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 4542230763 9004723200) 69 44 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (checkP 19 513272076219 1026538444800) 115 30600 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (checkP 19 513272076219 1026538444800) 115 30600 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (checkP 19 513272076219 1026538444800) 30715 13425 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (checkP 19 513272076219 1026538444800) 30715 13425 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
lemma row10 : scan 19 0 115 513272076219 1026538444800 = true := by
  exact pair_cert (L:=44139) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=13425) row8 row9)

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (scan 19 0 115 57999744612747 116007848985600 = true) := ⟨by decide +kernel⟩
lemma row11 : scan 19 0 115 57999744612747 116007848985600 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
def tile_row12 : Tile (scan 19 0 115 6553971141240411 13108895940096000 = true) := ⟨by decide +kernel⟩
lemma row12 : scan 19 0 115 6553971141240411 13108895940096000 = true := tile_row12.h

set_option maxHeartbeats 6400000 in
lemma row13 : nextPrime 19 0 4542230763 9004723200 113 = true := by
  unfold nextPrime
  refine next_exp row10 ?_
  refine next_exp row11 ?_
  refine next_exp row12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row14 : screen (nextPrime 19 0 4542230763 9004723200) 113 1 = true := by
  exact window_one row13

set_option maxHeartbeats 6400000 in
def tile_row15 : Tile (screen (nextPrime 19 0 4542230763 9004723200) 114 155 = true) := ⟨by decide +kernel⟩
lemma row15 : screen (nextPrime 19 0 4542230763 9004723200) 114 155 = true := tile_row15.h

set_option maxHeartbeats 6400000 in
def tile_row16 : Tile (screen (nextPrime 19 0 4542230763 9004723200) 269 73 = true) := ⟨by decide +kernel⟩
lemma row16 : screen (nextPrime 19 0 4542230763 9004723200) 269 73 = true := tile_row16.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 69 1 [] 4542230763 9004723200 = true := by
  rw [slots]
  exact many_cert (L:=341) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=45) (n:=228) (window_cat (m:=44) (n:=1) row7 row14) (window_cat (m:=155) (n:=73) row15 row16))

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 19 69 1 [] 304329461121 603448876800 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 19 69 1 [] 304329461121 603448876800 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 19 69 1 [] 20390073895107 40431207168000 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 19 69 1 [] 20390073895107 40431207168000 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 69 1 [] 1366134950972169 2708891012678400 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 69 1 [] 1366134950972169 2708891012678400 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 69 1 [(67,1,false)] 67794489 132422400 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row22 : Tile (screen (nextPrime 19 0 140809153653 279427816800) 69 214 = true) := ⟨by decide +kernel⟩
lemma row22 : screen (nextPrime 19 0 140809153653 279427816800) 69 214 = true := tile_row22.h

set_option maxHeartbeats 6400000 in
def tile_row23 : Tile (screen (nextPrime 19 0 140809153653 279427816800) 283 103 = true) := ⟨by decide +kernel⟩
lemma row23 : screen (nextPrime 19 0 140809153653 279427816800) 283 103 = true := tile_row23.h

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 69 1 [] 140809153653 279427816800 = true := by
  rw [slots]
  exact many_cert (L:=385) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=214) (n:=103) row22 row23)

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 19 69 1 [] 9434213294751 18725772958200 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 19 69 1 [] 9434213294751 18725772958200 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 19 69 1 [] 632092290748317 1254630897432000 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 19 69 1 [] 632092290748317 1254630897432000 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 69 1 [(67,1,false)] 2101629159 4109232600 = true := by
  rw [slots]
  refine next_exp block21 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 19 69 1 [(67,1,false)] 65150503929 127390348800 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 19 69 1 [(67,1,false)] 65150503929 127390348800 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 19 69 1 [(67,1,false)] 2019665621799 3949104951000 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 19 69 1 [(67,1,false)] 2019665621799 3949104951000 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 19 69 1 [(67,1,false)] 62609634275769 122422257619200 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 19 69 1 [(67,1,false)] 62609634275769 122422257619200 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 19 69 1 [(67,1,false)] 1940898662548839 3795089990333400 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 19 69 1 [(67,1,false)] 1940898662548839 3795089990333400 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 69 1 [(31,1,false),(67,1,false)] 2186919 4138200 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block20 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row33 : Tile (screen (nextPrime 19 0 131724692127 261437130240) 69 160 = true) := ⟨by decide +kernel⟩
lemma row33 : screen (nextPrime 19 0 131724692127 261437130240) 69 160 = true := tile_row33.h

set_option maxHeartbeats 6400000 in
def tile_row34 : Tile (screen (nextPrime 19 0 131724692127 261437130240) 229 164 = true) := ⟨by decide +kernel⟩
lemma row34 : screen (nextPrime 19 0 131724692127 261437130240) 229 164 = true := tile_row34.h

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 69 1 [] 131724692127 261437130240 = true := by
  rw [slots]
  exact many_cert (L:=392) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=160) (n:=164) row33 row34)

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 19 69 1 [] 8825554372509 17520132389760 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 19 69 1 [] 8825554372509 17520132389760 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 19 69 1 [] 591312142958103 1173852714777600 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 19 69 1 [] 591312142958103 1173852714777600 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 69 1 [(67,1,false)] 1966040181 3844663680 = true := by
  rw [slots]
  refine next_exp block32 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 19 69 1 [(67,1,false)] 60947245611 119304719820 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 19 69 1 [(67,1,false)] 60947245611 119304719820 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 19 69 1 [(67,1,false)] 1889364613941 3698566460160 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 19 69 1 [(67,1,false)] 1889364613941 3698566460160 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 19 69 1 [(67,1,false)] 58570303032171 114655680410700 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 19 69 1 [(67,1,false)] 58570303032171 114655680410700 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 19 69 1 [(67,1,false)] 1815679393997301 3554326212877440 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 19 69 1 [(67,1,false)] 1815679393997301 3554326212877440 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 69 1 [(31,1,false),(67,1,false)] 63420651 120145740 = true := by
  rw [slots]
  refine next_exp block31 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 1839198879 3484364400 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 19 69 1 [(31,1,false),(67,1,false)] 1839198879 3484364400 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 53336767491 101046705540 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 19 69 1 [(31,1,false),(67,1,false)] 53336767491 101046705540 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 1546766257239 2930354598600 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 19 69 1 [(31,1,false),(67,1,false)] 1546766257239 2930354598600 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 44856221459931 84980283497340 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 19 69 1 [(31,1,false),(67,1,false)] 44856221459931 84980283497340 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 1300830422337999 2464428221560800 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 19 69 1 [(31,1,false),(67,1,false)] 1300830422337999 2464428221560800 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 75411 137940 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block30 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row50 : Tile (screen (nextPrime 19 0 86302384497 171539976960) 69 142 = true) := ⟨by decide +kernel⟩
lemma row50 : screen (nextPrime 19 0 86302384497 171539976960) 69 142 = true := tile_row50.h

set_option maxHeartbeats 6400000 in
def tile_row51 : Tile (screen (nextPrime 19 0 86302384497 171539976960) 211 276 = true) := ⟨by decide +kernel⟩
lemma row51 : screen (nextPrime 19 0 86302384497 171539976960) 211 276 = true := tile_row51.h

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 69 1 [] 86302384497 171539976960 = true := by
  rw [slots]
  exact many_cert (L:=486) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=142) (n:=276) row50 row51)

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 19 69 1 [] 5782259761299 11495701103040 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 19 69 1 [] 5782259761299 11495701103040 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 19 69 1 [] 387411404007033 770214496550400 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 19 69 1 [] 387411404007033 770214496550400 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 69 1 [(67,1,false)] 1288095291 2522646720 = true := by
  rw [slots]
  refine next_exp block49 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 19 69 1 [(67,1,false)] 39930954021 78280881030 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 19 69 1 [(67,1,false)] 39930954021 78280881030 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 19 69 1 [(67,1,false)] 1237859574651 2426786144640 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 19 69 1 [(67,1,false)] 1237859574651 2426786144640 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 19 69 1 [(67,1,false)] 38373646814181 75230449316550 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 19 69 1 [(67,1,false)] 38373646814181 75230449316550 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 19 69 1 [(67,1,false)] 1189583051239611 2332144007645760 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 19 69 1 [(67,1,false)] 1189583051239611 2332144007645760 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 69 1 [(31,1,false),(67,1,false)] 41551461 78832710 = true := by
  rw [slots]
  refine next_exp block48 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 1204992369 2288776347 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 19 69 1 [(31,1,false),(67,1,false)] 1204992369 2288776347 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 34944778701 66377141820 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 19 69 1 [(31,1,false),(67,1,false)] 34944778701 66377141820 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 1013398582329 1924939740537 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 19 69 1 [(31,1,false),(67,1,false)] 1013398582329 1924939740537 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 29388558887541 55823255103330 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 19 69 1 [(31,1,false),(67,1,false)] 29388558887541 55823255103330 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 852268207738689 1618874400624327 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 19 69 1 [(31,1,false),(67,1,false)] 852268207738689 1618874400624327 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 1432809 2627757 = true := by
  rw [slots]
  refine next_exp block47 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 27223371 49934280 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 27223371 49934280 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 517244049 948758217 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 517244049 948758217 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 9827636931 18026413020 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 9827636931 18026413020 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 186725101689 342501854277 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 186725101689 342501854277 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 3547776932091 6507535238160 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 3547776932091 6507535238160 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 67407761709729 123643169531937 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 67407761709729 123643169531937 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 1280747472484851 2349220221113700 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 1280747472484851 2349220221113700 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block46 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row75 : Tile (screen (nextPrime 19 0 31795615341 63191040000) 69 130 = true) := ⟨by decide +kernel⟩
lemma row75 : screen (nextPrime 19 0 31795615341 63191040000) 69 130 = true := tile_row75.h

set_option maxHeartbeats 6400000 in
def tile_row76 : Tile (screen (nextPrime 19 0 31795615341 63191040000) 199 278 = true) := ⟨by decide +kernel⟩
lemma row76 : screen (nextPrime 19 0 31795615341 63191040000) 199 278 = true := tile_row76.h

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 69 1 [] 31795615341 63191040000 = true := by
  rw [slots]
  exact many_cert (L:=476) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=130) (n:=278) row75 row76)

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 19 69 1 [] 2130306227847 4234728960000 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 19 69 1 [] 2130306227847 4234728960000 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 19 69 1 [] 142730517265749 283727769600000 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 19 69 1 [] 142730517265749 283727769600000 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 69 1 [(67,1,false)] 474561423 929280000 = true := by
  rw [slots]
  refine next_exp block74 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row81 : Tile (screen (nextPrime 19 0 985664075571 1960896960000) 69 350 = true) := ⟨by decide +kernel⟩
lemma row81 : screen (nextPrime 19 0 985664075571 1960896960000) 69 350 = true := tile_row81.h

set_option maxHeartbeats 6400000 in
def tile_row82 : Tile (screen (nextPrime 19 0 985664075571 1960896960000) 419 148 = true) := ⟨by decide +kernel⟩
lemma row82 : screen (nextPrime 19 0 985664075571 1960896960000) 419 148 = true := tile_row82.h

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 69 1 [] 985664075571 1960896960000 = true := by
  rw [slots]
  exact many_cert (L:=566) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=350) (n:=148) row81 row82)

set_option maxHeartbeats 6400000 in
def tile_block83 : Tile (slots 19 69 1 [] 66039493063257 131408933040000 = true) := ⟨by decide +kernel⟩
lemma block83 : slots 19 69 1 [] 66039493063257 131408933040000 = true := tile_block83.h

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 69 1 [(67,1,false)] 14711404113 28836720000 = true := by
  rw [slots]
  refine next_exp block80 ?_
  refine next_exp block83 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block84 : Tile (slots 19 69 1 [(67,1,false)] 456053527503 893967360000 = true) := ⟨by decide +kernel⟩
lemma block84 : slots 19 69 1 [(67,1,false)] 456053527503 893967360000 = true := tile_block84.h

set_option maxHeartbeats 6400000 in
def tile_block85 : Tile (slots 19 69 1 [(67,1,false)] 14137659352593 27713017200000 = true) := ⟨by decide +kernel⟩
lemma block85 : slots 19 69 1 [(67,1,false)] 14137659352593 27713017200000 = true := tile_block85.h

set_option maxHeartbeats 6400000 in
def tile_block86 : Tile (slots 19 69 1 [(67,1,false)] 438267439930383 859103562240000 = true) := ⟨by decide +kernel⟩
lemma block86 : slots 19 69 1 [(67,1,false)] 438267439930383 859103562240000 = true := tile_block86.h

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 69 1 [(31,1,false),(67,1,false)] 15308433 29040000 = true := by
  rw [slots]
  refine next_exp block73 ?_
  refine next_exp block79 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row90 : Tile (screen (nextPrime 19 0 922072844889 1834646528000) 69 364 = true) := ⟨by decide +kernel⟩
lemma row90 : screen (nextPrime 19 0 922072844889 1834646528000) 69 364 = true := tile_row90.h

set_option maxHeartbeats 6400000 in
def tile_row91 : Tile (screen (nextPrime 19 0 922072844889 1834646528000) 433 150 = true) := ⟨by decide +kernel⟩
lemma row91 : screen (nextPrime 19 0 922072844889 1834646528000) 433 150 = true := tile_row91.h

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 69 1 [] 922072844889 1834646528000 = true := by
  rw [slots]
  exact many_cert (L:=582) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=364) (n:=150) row90 row91)

set_option maxHeartbeats 6400000 in
def tile_block92 : Tile (slots 19 69 1 [] 61778880607563 122948297472000 = true) := ⟨by decide +kernel⟩
lemma block92 : slots 19 69 1 [] 61778880607563 122948297472000 = true := tile_block92.h

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 69 1 [(67,1,false)] 13762281267 26980096000 = true := by
  rw [slots]
  refine next_exp block89 ?_
  refine next_exp block92 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block93 : Tile (slots 19 69 1 [(67,1,false)] 426630719277 837226104000 = true) := ⟨by decide +kernel⟩
lemma block93 : slots 19 69 1 [(67,1,false)] 426630719277 837226104000 = true := tile_block93.h

set_option maxHeartbeats 6400000 in
def tile_block94 : Tile (slots 19 69 1 [(67,1,false)] 13225552297587 25954852352000 = true) := ⟨by decide +kernel⟩
lemma block94 : slots 19 69 1 [(67,1,false)] 13225552297587 25954852352000 = true := tile_block94.h

set_option maxHeartbeats 6400000 in
def tile_block95 : Tile (slots 19 69 1 [(67,1,false)] 409992121225197 804601266040000 = true) := ⟨by decide +kernel⟩
lemma block95 : slots 19 69 1 [(67,1,false)] 409992121225197 804601266040000 = true := tile_block95.h

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 69 1 [(31,1,false),(67,1,false)] 443944557 843128000 = true := by
  rw [slots]
  refine next_exp block88 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block96 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 12874392153 24451680000 = true) := ⟨by decide +kernel⟩
lemma block96 : slots 19 69 1 [(31,1,false),(67,1,false)] 12874392153 24451680000 = true := tile_block96.h

set_option maxHeartbeats 6400000 in
def tile_block97 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 373357372437 709099688000 = true) := ⟨by decide +kernel⟩
lemma block97 : slots 19 69 1 [(31,1,false),(67,1,false)] 373357372437 709099688000 = true := tile_block97.h

set_option maxHeartbeats 6400000 in
def tile_block98 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 10827363800673 20563891920000 = true) := ⟨by decide +kernel⟩
lemma block98 : slots 19 69 1 [(31,1,false),(67,1,false)] 10827363800673 20563891920000 = true := tile_block98.h

set_option maxHeartbeats 6400000 in
def tile_block99 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 313993550219517 596352866648000 = true) := ⟨by decide +kernel⟩
lemma block99 : slots 19 69 1 [(31,1,false),(67,1,false)] 313993550219517 596352866648000 = true := tile_block99.h

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 527877 968000 = true := by
  rw [slots]
  refine next_exp block72 ?_
  refine next_exp block87 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row104 : Tile (screen (nextPrime 19 0 604116691479 1203789312000) 69 328 = true) := ⟨by decide +kernel⟩
lemma row104 : screen (nextPrime 19 0 604116691479 1203789312000) 69 328 = true := tile_row104.h

set_option maxHeartbeats 6400000 in
def tile_row105 : Tile (screen (nextPrime 19 0 604116691479 1203789312000) 397 419 = true) := ⟨by decide +kernel⟩
lemma row105 : screen (nextPrime 19 0 604116691479 1203789312000) 397 419 = true := tile_row105.h

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 69 1 [] 604116691479 1203789312000 = true := by
  rw [slots]
  exact many_cert (L:=815) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=328) (n:=419) row104 row105)

set_option maxHeartbeats 6400000 in
def tile_block106 : Tile (slots 19 69 1 [] 40475818329093 80671586688000 = true) := ⟨by decide +kernel⟩
lemma block106 : slots 19 69 1 [] 40475818329093 80671586688000 = true := tile_block106.h

set_option maxHeartbeats 6400000 in
def tile_block107 : Tile (slots 19 69 1 [] 2711879828049231 5405014010880000 = true) := ⟨by decide +kernel⟩
lemma block107 : slots 19 69 1 [] 2711879828049231 5405014010880000 = true := tile_block107.h

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 69 1 [(67,1,false)] 9016667037 17702784000 = true := by
  rw [slots]
  refine next_exp block103 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block108 : Tile (slots 19 69 1 [(67,1,false)] 279516678147 549339516000 = true) := ⟨by decide +kernel⟩
lemma block108 : slots 19 69 1 [(67,1,false)] 279516678147 549339516000 = true := tile_block108.h

set_option maxHeartbeats 6400000 in
def tile_block109 : Tile (slots 19 69 1 [(67,1,false)] 8665017022557 17030078208000 = true) := ⟨by decide +kernel⟩
lemma block109 : slots 19 69 1 [(67,1,false)] 8665017022557 17030078208000 = true := tile_block109.h

set_option maxHeartbeats 6400000 in
def tile_block110 : Tile (slots 19 69 1 [(67,1,false)] 268615527699267 527932977660000 = true) := ⟨by decide +kernel⟩
lemma block110 : slots 19 69 1 [(67,1,false)] 268615527699267 527932977660000 = true := tile_block110.h

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 69 1 [(31,1,false),(67,1,false)] 290860227 553212000 = true := by
  rw [slots]
  refine next_exp block102 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block111 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 8434946583 16061588400 = true) := ⟨by decide +kernel⟩
lemma block111 : slots 19 69 1 [(31,1,false),(67,1,false)] 8434946583 16061588400 = true := tile_block111.h

set_option maxHeartbeats 6400000 in
def tile_block112 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 244613450907 465804504000 = true) := ⟨by decide +kernel⟩
lemma block112 : slots 19 69 1 [(31,1,false),(67,1,false)] 244613450907 465804504000 = true := tile_block112.h

set_option maxHeartbeats 6400000 in
def tile_block113 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 7093790076303 13508349056400 = true) := ⟨by decide +kernel⟩
lemma block113 : slots 19 69 1 [(31,1,false),(67,1,false)] 7093790076303 13508349056400 = true := tile_block113.h

set_option maxHeartbeats 6400000 in
def tile_block114 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 205719912212787 391742141076000 = true) := ⟨by decide +kernel⟩
lemma block114 : slots 19 69 1 [(31,1,false),(67,1,false)] 205719912212787 391742141076000 = true := tile_block114.h

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 10029663 18440400 = true := by
  rw [slots]
  refine next_exp block101 ?_
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block115 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 190563597 350416000 = true) := ⟨by decide +kernel⟩
lemma block115 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 190563597 350416000 = true := tile_block115.h

set_option maxHeartbeats 6400000 in
def tile_block116 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 3620708343 6657952400 = true) := ⟨by decide +kernel⟩
lemma block116 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 3620708343 6657952400 = true := tile_block116.h

set_option maxHeartbeats 6400000 in
def tile_block117 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 68793458517 126501144000 = true) := ⟨by decide +kernel⟩
lemma block117 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 68793458517 126501144000 = true := tile_block117.h

set_option maxHeartbeats 6400000 in
def tile_block118 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 1307075711823 2403521784400 = true) := ⟨by decide +kernel⟩
lemma block118 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 1307075711823 2403521784400 = true := tile_block118.h

set_option maxHeartbeats 6400000 in
def tile_block119 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 24834438524637 45666913952000 = true) := ⟨by decide +kernel⟩
lemma block119 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 24834438524637 45666913952000 = true := tile_block119.h

set_option maxHeartbeats 6400000 in
def tile_block120 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 471854331968103 867671365136400 = true) := ⟨by decide +kernel⟩
lemma block120 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 471854331968103 867671365136400 = true := tile_block120.h

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block71 ?_
  refine next_exp block100 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  refine next_exp block120 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row126 : Tile (screen (nextPrime 19 0 222569307387 442495257600) 69 224 = true) := ⟨by decide +kernel⟩
lemma row126 : screen (nextPrime 19 0 222569307387 442495257600) 69 224 = true := tile_row126.h

set_option maxHeartbeats 6400000 in
def tile_row127 : Tile (screen (nextPrime 19 0 222569307387 442495257600) 293 213 = true) := ⟨by decide +kernel⟩
lemma row127 : screen (nextPrime 19 0 222569307387 442495257600) 293 213 = true := tile_row127.h

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 69 1 [] 222569307387 442495257600 = true := by
  rw [slots]
  exact many_cert (L:=505) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=224) (n:=213) row126 row127)

set_option maxHeartbeats 6400000 in
def tile_block128 : Tile (slots 19 69 1 [] 14912143594929 29653689542400 = true) := ⟨by decide +kernel⟩
lemma block128 : slots 19 69 1 [] 14912143594929 29653689542400 = true := tile_block128.h

set_option maxHeartbeats 6400000 in
def tile_block129 : Tile (slots 19 69 1 [] 999113620860243 1986803706624000 = true) := ⟨by decide +kernel⟩
lemma block129 : slots 19 69 1 [] 999113620860243 1986803706624000 = true := tile_block129.h

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 69 1 [(67,1,false)] 3321929961 6507283200 = true := by
  rw [slots]
  refine next_exp block125 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block130 : Tile (slots 19 69 1 [(67,1,false)] 102979828791 201929131800 = true) := ⟨by decide +kernel⟩
lemma block130 : slots 19 69 1 [(67,1,false)] 102979828791 201929131800 = true := tile_block130.h

set_option maxHeartbeats 6400000 in
def tile_block131 : Tile (slots 19 69 1 [(67,1,false)] 3192374692521 6260006438400 = true) := ⟨by decide +kernel⟩
lemma block131 : slots 19 69 1 [(67,1,false)] 3192374692521 6260006438400 = true := tile_block131.h

set_option maxHeartbeats 6400000 in
def tile_block132 : Tile (slots 19 69 1 [(67,1,false)] 98963615468151 194060402943000 = true) := ⟨by decide +kernel⟩
lemma block132 : slots 19 69 1 [(67,1,false)] 98963615468151 194060402943000 = true := tile_block132.h

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 69 1 [(31,1,false),(67,1,false)] 107159031 203352600 = true := by
  rw [slots]
  refine next_exp block124 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block133 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 3107611899 5904003820 = true) := ⟨by decide +kernel⟩
lemma block133 : slots 19 69 1 [(31,1,false),(67,1,false)] 3107611899 5904003820 = true := tile_block133.h

set_option maxHeartbeats 6400000 in
def tile_block134 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 90120745071 171222889200 = true) := ⟨by decide +kernel⟩
lemma block134 : slots 19 69 1 [(31,1,false),(67,1,false)] 90120745071 171222889200 = true := tile_block134.h

set_option maxHeartbeats 6400000 in
def tile_block135 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 2613501607059 4965470565220 = true) := ⟨by decide +kernel⟩
lemma block135 : slots 19 69 1 [(31,1,false),(67,1,false)] 2613501607059 4965470565220 = true := tile_block135.h

set_option maxHeartbeats 6400000 in
def tile_block136 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 75791546604711 143998653169800 = true) := ⟨by decide +kernel⟩
lemma block136 : slots 19 69 1 [(31,1,false),(67,1,false)] 75791546604711 143998653169800 = true := tile_block136.h

set_option maxHeartbeats 6400000 in
def tile_block137 : Tile (slots 19 69 1 [(31,1,false),(67,1,false)] 2197954851536619 4175960948702620 = true) := ⟨by decide +kernel⟩
lemma block137 : slots 19 69 1 [(31,1,false),(67,1,false)] 2197954851536619 4175960948702620 = true := tile_block137.h

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 3695139 6778420 = true := by
  rw [slots]
  refine next_exp block123 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block138 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 70207641 129128901 = true) := ⟨by decide +kernel⟩
lemma block138 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 70207641 129128901 = true := tile_block138.h

set_option maxHeartbeats 6400000 in
def tile_block139 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 1333945179 2453788040 = true) := ⟨by decide +kernel⟩
lemma block139 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 1333945179 2453788040 = true := tile_block139.h

set_option maxHeartbeats 6400000 in
def tile_block140 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 25344958401 46622311681 = true) := ⟨by decide +kernel⟩
lemma block140 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 25344958401 46622311681 = true := tile_block140.h

set_option maxHeartbeats 6400000 in
def tile_block141 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 481554209619 885824260860 = true) := ⟨by decide +kernel⟩
lemma block141 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 481554209619 885824260860 = true := tile_block141.h

set_option maxHeartbeats 6400000 in
def tile_block142 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 9149529982761 16830661295261 = true) := ⟨by decide +kernel⟩
lemma block142 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 9149529982761 16830661295261 = true := tile_block142.h

set_option maxHeartbeats 6400000 in
def tile_block143 : Tile (slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 173841069672459 319782564948880 = true) := ⟨by decide +kernel⟩
lemma block143 : slots 19 69 1 [(29,1,false),(31,1,false),(67,1,false)] 173841069672459 319782564948880 = true := tile_block143.h

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block122 ?_
  refine next_exp block138 ?_
  refine next_exp block139 ?_
  refine next_exp block140 ?_
  refine next_exp block141 ?_
  refine next_exp block142 ?_
  refine next_exp block143 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block144 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 1361367 2372568 = true) := ⟨by decide +kernel⟩
lemma block144 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 1361367 2372568 = true := tile_block144.h

set_option maxHeartbeats 6400000 in
def tile_block145 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 9529569 16608097 = true) := ⟨by decide +kernel⟩
lemma block145 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 9529569 16608097 = true := tile_block145.h

set_option maxHeartbeats 6400000 in
def tile_block146 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 66706983 116256800 = true) := ⟨by decide +kernel⟩
lemma block146 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 66706983 116256800 = true := tile_block146.h

set_option maxHeartbeats 6400000 in
def tile_block147 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 466948881 813797721 = true) := ⟨by decide +kernel⟩
lemma block147 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 466948881 813797721 = true := tile_block147.h

set_option maxHeartbeats 6400000 in
def tile_block148 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 3268642167 5696584168 = true) := ⟨by decide +kernel⟩
lemma block148 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 3268642167 5696584168 = true := tile_block148.h

set_option maxHeartbeats 6400000 in
def tile_block149 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 22880495169 39876089297 = true) := ⟨by decide +kernel⟩
lemma block149 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 22880495169 39876089297 = true := tile_block149.h

set_option maxHeartbeats 6400000 in
def tile_block150 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 160163466183 279132625200 = true) := ⟨by decide +kernel⟩
lemma block150 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 160163466183 279132625200 = true := tile_block150.h

set_option maxHeartbeats 6400000 in
def tile_block151 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 1121144263281 1953928376521 = true) := ⟨by decide +kernel⟩
lemma block151 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 1121144263281 1953928376521 = true := tile_block151.h

set_option maxHeartbeats 6400000 in
def tile_block152 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 7848009842967 13677498635768 = true) := ⟨by decide +kernel⟩
lemma block152 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 7848009842967 13677498635768 = true := tile_block152.h

set_option maxHeartbeats 6400000 in
def tile_block153 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 54936068900769 95742490450497 = true) := ⟨by decide +kernel⟩
lemma block153 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 54936068900769 95742490450497 = true := tile_block153.h

set_option maxHeartbeats 6400000 in
def tile_block154 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 384552482305383 670197433153600 = true) := ⟨by decide +kernel⟩
lemma block154 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 384552482305383 670197433153600 = true := tile_block154.h

set_option maxHeartbeats 6400000 in
def tile_block155 : Tile (slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 2691867376137681 4691382032075321 = true) := ⟨by decide +kernel⟩
lemma block155 : slots 19 69 1 [(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 2691867376137681 4691382032075321 = true := tile_block155.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 69 1 [(7,2,false),(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block70 ?_
  refine next_exp block121 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  refine next_exp block147 ?_
  refine next_exp block148 ?_
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  refine next_exp block151 ?_
  refine next_exp block152 ?_
  refine next_exp block153 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all614 : slots 19 69 1 [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(67,1,false)] 69 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 69 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (67:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(69^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=67) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 67 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 69 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=67) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 4542230763) res7 (by decide : 0 < (4542230763:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 67) dm4 res67 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 67 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 69) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part9

namespace Part10

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [31, 49, 57, 63, 71, 81, 87, 93, 133, 147, 171, 189, 203, 213, 217, 261, 279, 399, 441, 497, 513, 551, 567, 589, 609, 639, 651, 783, 837, 899, 931, 1197, 1323, 1349, 1421, 1491, 1519, 1539, 1653, 1767, 1827, 1917, 1953, 2059, 2201, 2349, 2511, 2697, 2793, 3479, 3591, 3857, 3969, 4047, 4123, 4263, 4473, 4557, 4959, 5301, 5481, 5751, 5859, 6177, 6293, 6603, 8091, 8379, 9443, 10437, 10773, 11571, 12141, 12369, 12789, 13419, 13671, 14413, 14877, 15407, 15903, 16443, 17081, 17577, 18531, 18879, 19809, 24273, 25137, 26999, 28329, 28861, 31311, 34713, 36423, 37107, 38367, 39121, 40257, 41013, 41819, 43239, 44051, 44631, 46221, 47709, 51243, 55593, 56637, 59427, 63829, 66101, 72819, 75411, 80997, 84987, 86583, 93933, 100891, 104139, 107849, 109269, 111321, 115101, 117363, 119567, 123039, 125457, 129717, 132153, 138663, 153729, 166779, 169911, 178281, 191487, 198303, 242991, 254961, 259749, 273847, 281799, 292733, 302673, 312417, 323547, 333963, 352089, 358701, 376371, 389151, 396459, 415989, 446803, 461187, 509733, 574461, 594909, 728973, 764883, 779247, 821541, 836969, 878199, 908019, 970641, 1056267, 1076103, 1129113, 1167453, 1189377, 1212751, 1247967, 1340409, 1383561, 1723383, 1784727, 1916929, 2049131, 2186919, 2337741, 2464623, 2510907, 2634597, 2724057, 2911923, 3127621, 3168801, 3228309, 3387339, 3568131, 3638253, 4021227, 5170149, 5354181, 5750787, 6147393, 7393869, 7532721, 7903791, 8172171, 8489257, 8735769, 9382863, 9684927, 10914759, 12063681, 17252361, 18442179, 22181607, 22598163, 23711373, 25467771, 28148589, 32744277, 36191043, 51757083, 55326537, 59424799, 67794489, 76403313, 84445767, 98232831, 155271249, 165979611, 178274397, 229209939, 253337301, 534823191, 687629817, 1604469573]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 4813408719 :=
  checked small middle 19 (4813408719/2) 79 4813408719 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 4813408719 7 13 :=
  rep_checked 4813408719 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 4813408719 19 37 :=
  rep_checked 4813408719 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 4813408719 29 47 :=
  rep_checked 4813408719 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 4813408719 31 76 :=
  rep_checked 4813408719 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res71 : Rep 4813408719 71 89 :=
  rep_checked 4813408719 71 89 [1, 3, 7, 9, 19, 21, 27, 29] (fun i => ([0, 1, 73, 3, 4, 76, 77, 7, 8, 9, 10, 11, 12, 13, 85, 86, 16, 17, 89, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (nextPrime 19 0 4813408719 9534412800) 73 84 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (nextPrime 19 0 4813408719 9534412800) 73 84 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (nextPrime 19 0 4813408719 9534412800) 157 156 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (nextPrime 19 0 4813408719 9534412800) 157 156 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 73 1 [] 4813408719 9534412800 = true := by
  rw [slots]
  exact many_cert (L:=312) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=84) (n:=156) row7 row8)

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 19 73 1 [] 341752019049 677075731200 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 19 73 1 [] 341752019049 677075731200 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 19 73 1 [] 24264393352479 48072509337600 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 19 73 1 [] 24264393352479 48072509337600 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 19 73 1 [] 1722771928026009 3413148295392000 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 19 73 1 [] 1722771928026009 3413148295392000 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 73 1 [(71,1,false)] 67794489 132422400 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 19 73 1 [] 149215670289 295864747200 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 19 73 1 [] 149215670289 295864747200 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 19 73 1 [] 10594312590519 21010506283800 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 19 73 1 [] 10594312590519 21010506283800 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 19 73 1 [] 752196193926849 1491750055382400 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 19 73 1 [] 752196193926849 1491750055382400 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 73 1 [(71,1,false)] 2101629159 4109232600 = true := by
  rw [slots]
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 19 73 1 [(71,1,false)] 65150503929 127390348800 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 19 73 1 [(71,1,false)] 65150503929 127390348800 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 19 73 1 [(71,1,false)] 2019665621799 3949104951000 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 19 73 1 [(71,1,false)] 2019665621799 3949104951000 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 19 73 1 [(71,1,false)] 62609634275769 122422257619200 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 19 73 1 [(71,1,false)] 62609634275769 122422257619200 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 19 73 1 [(71,1,false)] 1940898662548839 3795089990333400 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 19 73 1 [(71,1,false)] 1940898662548839 3795089990333400 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 73 1 [(31,1,false),(71,1,false)] 2186919 4138200 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block12 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 19 73 1 [] 139588852851 276815784960 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 19 73 1 [] 139588852851 276815784960 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 19 73 1 [] 9910808552421 19657765395840 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 19 73 1 [] 9910808552421 19657765395840 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 19 73 1 [] 703667407221891 1395705187768320 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 19 73 1 [] 703667407221891 1395705187768320 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 73 1 [(71,1,false)] 1966040181 3844663680 = true := by
  rw [slots]
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 19 73 1 [(71,1,false)] 60947245611 119304719820 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 19 73 1 [(71,1,false)] 60947245611 119304719820 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 19 73 1 [(71,1,false)] 1889364613941 3698566460160 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 19 73 1 [(71,1,false)] 1889364613941 3698566460160 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 19 73 1 [(71,1,false)] 58570303032171 114655680410700 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 19 73 1 [(71,1,false)] 58570303032171 114655680410700 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 19 73 1 [(71,1,false)] 1815679393997301 3554326212877440 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 19 73 1 [(71,1,false)] 1815679393997301 3554326212877440 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 73 1 [(31,1,false),(71,1,false)] 63420651 120145740 = true := by
  rw [slots]
  refine next_exp block21 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 1839198879 3484364400 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 19 73 1 [(31,1,false),(71,1,false)] 1839198879 3484364400 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 53336767491 101046705540 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 19 73 1 [(31,1,false),(71,1,false)] 53336767491 101046705540 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 1546766257239 2930354598600 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 19 73 1 [(31,1,false),(71,1,false)] 1546766257239 2930354598600 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 44856221459931 84980283497340 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 19 73 1 [(31,1,false),(71,1,false)] 44856221459931 84980283497340 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 1300830422337999 2464428221560800 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 19 73 1 [(31,1,false),(71,1,false)] 1300830422337999 2464428221560800 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 75411 137940 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block20 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row38 : Tile (screen (nextPrime 19 0 91454765661 181630563840) 73 184 = true) := ⟨by decide +kernel⟩
lemma row38 : screen (nextPrime 19 0 91454765661 181630563840) 73 184 = true := tile_row38.h

set_option maxHeartbeats 6400000 in
def tile_row39 : Tile (screen (nextPrime 19 0 91454765661 181630563840) 257 173 = true) := ⟨by decide +kernel⟩
lemma row39 : screen (nextPrime 19 0 91454765661 181630563840) 257 173 = true := tile_row39.h

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 73 1 [] 91454765661 181630563840 = true := by
  rw [slots]
  exact many_cert (L:=429) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=184) (n:=173) row38 row39)

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 19 73 1 [] 6493288361931 12898292679360 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 19 73 1 [] 6493288361931 12898292679360 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 19 73 1 [] 461023473697101 915781302881280 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 19 73 1 [] 461023473697101 915781302881280 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 73 1 [(71,1,false)] 1288095291 2522646720 = true := by
  rw [slots]
  refine next_exp block37 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 19 73 1 [(71,1,false)] 39930954021 78280881030 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 19 73 1 [(71,1,false)] 39930954021 78280881030 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 19 73 1 [(71,1,false)] 1237859574651 2426786144640 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 19 73 1 [(71,1,false)] 1237859574651 2426786144640 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 19 73 1 [(71,1,false)] 38373646814181 75230449316550 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 19 73 1 [(71,1,false)] 38373646814181 75230449316550 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 19 73 1 [(71,1,false)] 1189583051239611 2332144007645760 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 19 73 1 [(71,1,false)] 1189583051239611 2332144007645760 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 73 1 [(31,1,false),(71,1,false)] 41551461 78832710 = true := by
  rw [slots]
  refine next_exp block36 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 1204992369 2288776347 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 19 73 1 [(31,1,false),(71,1,false)] 1204992369 2288776347 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 34944778701 66377141820 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 19 73 1 [(31,1,false),(71,1,false)] 34944778701 66377141820 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 1013398582329 1924939740537 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 19 73 1 [(31,1,false),(71,1,false)] 1013398582329 1924939740537 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 29388558887541 55823255103330 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 19 73 1 [(31,1,false),(71,1,false)] 29388558887541 55823255103330 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 852268207738689 1618874400624327 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 19 73 1 [(31,1,false),(71,1,false)] 852268207738689 1618874400624327 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 1432809 2627757 = true := by
  rw [slots]
  refine next_exp block35 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 27223371 49934280 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 27223371 49934280 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 517244049 948758217 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 517244049 948758217 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 9827636931 18026413020 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 9827636931 18026413020 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 186725101689 342501854277 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 186725101689 342501854277 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 3547776932091 6507535238160 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 3547776932091 6507535238160 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 67407761709729 123643169531937 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 67407761709729 123643169531937 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 1280747472484851 2349220221113700 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 1280747472484851 2349220221113700 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block34 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row63 : Tile (screen (nextPrime 19 0 33693861033 66908160000) 73 160 = true) := ⟨by decide +kernel⟩
lemma row63 : screen (nextPrime 19 0 33693861033 66908160000) 73 160 = true := tile_row63.h

set_option maxHeartbeats 6400000 in
def tile_row64 : Tile (screen (nextPrime 19 0 33693861033 66908160000) 233 189 = true) := ⟨by decide +kernel⟩
lemma row64 : screen (nextPrime 19 0 33693861033 66908160000) 233 189 = true := tile_row64.h

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 73 1 [] 33693861033 66908160000 = true := by
  rw [slots]
  exact many_cert (L:=421) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=160) (n:=189) row63 row64)

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 19 73 1 [] 2392264133343 4751408640000 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 19 73 1 [] 2392264133343 4751408640000 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 19 73 1 [] 169850753467353 337350942720000 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 19 73 1 [] 169850753467353 337350942720000 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 73 1 [(71,1,false)] 474561423 929280000 = true := by
  rw [slots]
  refine next_exp block62 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 19 73 1 [(71,1,false)] 14711404113 28836720000 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 19 73 1 [(71,1,false)] 14711404113 28836720000 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 19 73 1 [(71,1,false)] 456053527503 893967360000 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 19 73 1 [(71,1,false)] 456053527503 893967360000 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 19 73 1 [(71,1,false)] 14137659352593 27713017200000 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 19 73 1 [(71,1,false)] 14137659352593 27713017200000 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 19 73 1 [(71,1,false)] 438267439930383 859103562240000 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 19 73 1 [(71,1,false)] 438267439930383 859103562240000 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 73 1 [(31,1,false),(71,1,false)] 15308433 29040000 = true := by
  rw [slots]
  refine next_exp block61 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 19 73 1 [(71,1,false)] 13762281267 26980096000 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 19 73 1 [(71,1,false)] 13762281267 26980096000 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 19 73 1 [(71,1,false)] 426630719277 837226104000 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 19 73 1 [(71,1,false)] 426630719277 837226104000 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 19 73 1 [(71,1,false)] 13225552297587 25954852352000 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 19 73 1 [(71,1,false)] 13225552297587 25954852352000 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 19 73 1 [(71,1,false)] 409992121225197 804601266040000 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 19 73 1 [(71,1,false)] 409992121225197 804601266040000 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 73 1 [(31,1,false),(71,1,false)] 443944557 843128000 = true := by
  rw [slots]
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 12874392153 24451680000 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 19 73 1 [(31,1,false),(71,1,false)] 12874392153 24451680000 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 373357372437 709099688000 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 19 73 1 [(31,1,false),(71,1,false)] 373357372437 709099688000 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 10827363800673 20563891920000 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 19 73 1 [(31,1,false),(71,1,false)] 10827363800673 20563891920000 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
def tile_block79 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 313993550219517 596352866648000 = true) := ⟨by decide +kernel⟩
lemma block79 : slots 19 73 1 [(31,1,false),(71,1,false)] 313993550219517 596352866648000 = true := tile_block79.h

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 527877 968000 = true := by
  rw [slots]
  refine next_exp block60 ?_
  refine next_exp block71 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row84 : Tile (screen (nextPrime 19 0 640183359627 1274600448000) 73 264 = true) := ⟨by decide +kernel⟩
lemma row84 : screen (nextPrime 19 0 640183359627 1274600448000) 73 264 = true := tile_row84.h

set_option maxHeartbeats 6400000 in
def tile_row85 : Tile (screen (nextPrime 19 0 640183359627 1274600448000) 337 330 = true) := ⟨by decide +kernel⟩
lemma row85 : screen (nextPrime 19 0 640183359627 1274600448000) 337 330 = true := tile_row85.h

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 73 1 [] 640183359627 1274600448000 = true := by
  rw [slots]
  exact many_cert (L:=666) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=264) (n:=330) row84 row85)

set_option maxHeartbeats 6400000 in
def tile_block86 : Tile (slots 19 73 1 [] 45453018533517 90514334592000 = true) := ⟨by decide +kernel⟩
lemma block86 : slots 19 73 1 [] 45453018533517 90514334592000 = true := tile_block86.h

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 73 1 [(71,1,false)] 9016667037 17702784000 = true := by
  rw [slots]
  refine next_exp block83 ?_
  refine next_exp block86 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block87 : Tile (slots 19 73 1 [(71,1,false)] 279516678147 549339516000 = true) := ⟨by decide +kernel⟩
lemma block87 : slots 19 73 1 [(71,1,false)] 279516678147 549339516000 = true := tile_block87.h

set_option maxHeartbeats 6400000 in
def tile_block88 : Tile (slots 19 73 1 [(71,1,false)] 8665017022557 17030078208000 = true) := ⟨by decide +kernel⟩
lemma block88 : slots 19 73 1 [(71,1,false)] 8665017022557 17030078208000 = true := tile_block88.h

set_option maxHeartbeats 6400000 in
def tile_block89 : Tile (slots 19 73 1 [(71,1,false)] 268615527699267 527932977660000 = true) := ⟨by decide +kernel⟩
lemma block89 : slots 19 73 1 [(71,1,false)] 268615527699267 527932977660000 = true := tile_block89.h

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 73 1 [(31,1,false),(71,1,false)] 290860227 553212000 = true := by
  rw [slots]
  refine next_exp block82 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block90 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 8434946583 16061588400 = true) := ⟨by decide +kernel⟩
lemma block90 : slots 19 73 1 [(31,1,false),(71,1,false)] 8434946583 16061588400 = true := tile_block90.h

set_option maxHeartbeats 6400000 in
def tile_block91 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 244613450907 465804504000 = true) := ⟨by decide +kernel⟩
lemma block91 : slots 19 73 1 [(31,1,false),(71,1,false)] 244613450907 465804504000 = true := tile_block91.h

set_option maxHeartbeats 6400000 in
def tile_block92 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 7093790076303 13508349056400 = true) := ⟨by decide +kernel⟩
lemma block92 : slots 19 73 1 [(31,1,false),(71,1,false)] 7093790076303 13508349056400 = true := tile_block92.h

set_option maxHeartbeats 6400000 in
def tile_block93 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 205719912212787 391742141076000 = true) := ⟨by decide +kernel⟩
lemma block93 : slots 19 73 1 [(31,1,false),(71,1,false)] 205719912212787 391742141076000 = true := tile_block93.h

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 10029663 18440400 = true := by
  rw [slots]
  refine next_exp block81 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block94 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 190563597 350416000 = true) := ⟨by decide +kernel⟩
lemma block94 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 190563597 350416000 = true := tile_block94.h

set_option maxHeartbeats 6400000 in
def tile_block95 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 3620708343 6657952400 = true) := ⟨by decide +kernel⟩
lemma block95 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 3620708343 6657952400 = true := tile_block95.h

set_option maxHeartbeats 6400000 in
def tile_block96 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 68793458517 126501144000 = true) := ⟨by decide +kernel⟩
lemma block96 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 68793458517 126501144000 = true := tile_block96.h

set_option maxHeartbeats 6400000 in
def tile_block97 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 1307075711823 2403521784400 = true) := ⟨by decide +kernel⟩
lemma block97 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 1307075711823 2403521784400 = true := tile_block97.h

set_option maxHeartbeats 6400000 in
def tile_block98 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 24834438524637 45666913952000 = true) := ⟨by decide +kernel⟩
lemma block98 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 24834438524637 45666913952000 = true := tile_block98.h

set_option maxHeartbeats 6400000 in
def tile_block99 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 471854331968103 867671365136400 = true) := ⟨by decide +kernel⟩
lemma block99 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 471854331968103 867671365136400 = true := tile_block99.h

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block59 ?_
  refine next_exp block80 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row105 : Tile (screen (nextPrime 19 0 235857027231 468524390400) 73 190 = true) := ⟨by decide +kernel⟩
lemma row105 : screen (nextPrime 19 0 235857027231 468524390400) 73 190 = true := tile_row105.h

set_option maxHeartbeats 6400000 in
def tile_row106 : Tile (screen (nextPrime 19 0 235857027231 468524390400) 263 181 = true) := ⟨by decide +kernel⟩
lemma row106 : screen (nextPrime 19 0 235857027231 468524390400) 263 181 = true := tile_row106.h

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 73 1 [] 235857027231 468524390400 = true := by
  rw [slots]
  exact many_cert (L:=443) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=190) (n:=181) row105 row106)

set_option maxHeartbeats 6400000 in
def tile_block107 : Tile (slots 19 73 1 [] 16745848933401 33271739001600 = true) := ⟨by decide +kernel⟩
lemma block107 : slots 19 73 1 [] 16745848933401 33271739001600 = true := tile_block107.h

set_option maxHeartbeats 6400000 in
def tile_block108 : Tile (slots 19 73 1 [] 1188955274271471 2362299976396800 = true) := ⟨by decide +kernel⟩
lemma block108 : slots 19 73 1 [] 1188955274271471 2362299976396800 = true := tile_block108.h

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 73 1 [(71,1,false)] 3321929961 6507283200 = true := by
  rw [slots]
  refine next_exp block104 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block109 : Tile (slots 19 73 1 [(71,1,false)] 102979828791 201929131800 = true) := ⟨by decide +kernel⟩
lemma block109 : slots 19 73 1 [(71,1,false)] 102979828791 201929131800 = true := tile_block109.h

set_option maxHeartbeats 6400000 in
def tile_block110 : Tile (slots 19 73 1 [(71,1,false)] 3192374692521 6260006438400 = true) := ⟨by decide +kernel⟩
lemma block110 : slots 19 73 1 [(71,1,false)] 3192374692521 6260006438400 = true := tile_block110.h

set_option maxHeartbeats 6400000 in
def tile_block111 : Tile (slots 19 73 1 [(71,1,false)] 98963615468151 194060402943000 = true) := ⟨by decide +kernel⟩
lemma block111 : slots 19 73 1 [(71,1,false)] 98963615468151 194060402943000 = true := tile_block111.h

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 73 1 [(31,1,false),(71,1,false)] 107159031 203352600 = true := by
  rw [slots]
  refine next_exp block103 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block112 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 3107611899 5904003820 = true) := ⟨by decide +kernel⟩
lemma block112 : slots 19 73 1 [(31,1,false),(71,1,false)] 3107611899 5904003820 = true := tile_block112.h

set_option maxHeartbeats 6400000 in
def tile_block113 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 90120745071 171222889200 = true) := ⟨by decide +kernel⟩
lemma block113 : slots 19 73 1 [(31,1,false),(71,1,false)] 90120745071 171222889200 = true := tile_block113.h

set_option maxHeartbeats 6400000 in
def tile_block114 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 2613501607059 4965470565220 = true) := ⟨by decide +kernel⟩
lemma block114 : slots 19 73 1 [(31,1,false),(71,1,false)] 2613501607059 4965470565220 = true := tile_block114.h

set_option maxHeartbeats 6400000 in
def tile_block115 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 75791546604711 143998653169800 = true) := ⟨by decide +kernel⟩
lemma block115 : slots 19 73 1 [(31,1,false),(71,1,false)] 75791546604711 143998653169800 = true := tile_block115.h

set_option maxHeartbeats 6400000 in
def tile_block116 : Tile (slots 19 73 1 [(31,1,false),(71,1,false)] 2197954851536619 4175960948702620 = true) := ⟨by decide +kernel⟩
lemma block116 : slots 19 73 1 [(31,1,false),(71,1,false)] 2197954851536619 4175960948702620 = true := tile_block116.h

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 3695139 6778420 = true := by
  rw [slots]
  refine next_exp block102 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block117 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 70207641 129128901 = true) := ⟨by decide +kernel⟩
lemma block117 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 70207641 129128901 = true := tile_block117.h

set_option maxHeartbeats 6400000 in
def tile_block118 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 1333945179 2453788040 = true) := ⟨by decide +kernel⟩
lemma block118 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 1333945179 2453788040 = true := tile_block118.h

set_option maxHeartbeats 6400000 in
def tile_block119 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 25344958401 46622311681 = true) := ⟨by decide +kernel⟩
lemma block119 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 25344958401 46622311681 = true := tile_block119.h

set_option maxHeartbeats 6400000 in
def tile_block120 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 481554209619 885824260860 = true) := ⟨by decide +kernel⟩
lemma block120 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 481554209619 885824260860 = true := tile_block120.h

set_option maxHeartbeats 6400000 in
def tile_block121 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 9149529982761 16830661295261 = true) := ⟨by decide +kernel⟩
lemma block121 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 9149529982761 16830661295261 = true := tile_block121.h

set_option maxHeartbeats 6400000 in
def tile_block122 : Tile (slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 173841069672459 319782564948880 = true) := ⟨by decide +kernel⟩
lemma block122 : slots 19 73 1 [(29,1,false),(31,1,false),(71,1,false)] 173841069672459 319782564948880 = true := tile_block122.h

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block101 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  refine next_exp block120 ?_
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block123 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 1361367 2372568 = true) := ⟨by decide +kernel⟩
lemma block123 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 1361367 2372568 = true := tile_block123.h

set_option maxHeartbeats 6400000 in
def tile_block124 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 9529569 16608097 = true) := ⟨by decide +kernel⟩
lemma block124 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 9529569 16608097 = true := tile_block124.h

set_option maxHeartbeats 6400000 in
def tile_block125 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 66706983 116256800 = true) := ⟨by decide +kernel⟩
lemma block125 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 66706983 116256800 = true := tile_block125.h

set_option maxHeartbeats 6400000 in
def tile_block126 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 466948881 813797721 = true) := ⟨by decide +kernel⟩
lemma block126 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 466948881 813797721 = true := tile_block126.h

set_option maxHeartbeats 6400000 in
def tile_block127 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 3268642167 5696584168 = true) := ⟨by decide +kernel⟩
lemma block127 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 3268642167 5696584168 = true := tile_block127.h

set_option maxHeartbeats 6400000 in
def tile_block128 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 22880495169 39876089297 = true) := ⟨by decide +kernel⟩
lemma block128 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 22880495169 39876089297 = true := tile_block128.h

set_option maxHeartbeats 6400000 in
def tile_block129 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 160163466183 279132625200 = true) := ⟨by decide +kernel⟩
lemma block129 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 160163466183 279132625200 = true := tile_block129.h

set_option maxHeartbeats 6400000 in
def tile_block130 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 1121144263281 1953928376521 = true) := ⟨by decide +kernel⟩
lemma block130 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 1121144263281 1953928376521 = true := tile_block130.h

set_option maxHeartbeats 6400000 in
def tile_block131 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 7848009842967 13677498635768 = true) := ⟨by decide +kernel⟩
lemma block131 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 7848009842967 13677498635768 = true := tile_block131.h

set_option maxHeartbeats 6400000 in
def tile_block132 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 54936068900769 95742490450497 = true) := ⟨by decide +kernel⟩
lemma block132 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 54936068900769 95742490450497 = true := tile_block132.h

set_option maxHeartbeats 6400000 in
def tile_block133 : Tile (slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 384552482305383 670197433153600 = true) := ⟨by decide +kernel⟩
lemma block133 : slots 19 73 1 [(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 384552482305383 670197433153600 = true := tile_block133.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 73 1 [(7,2,false),(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block58 ?_
  refine next_exp block100 ?_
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
lemma all614 : slots 19 73 1 [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(71,1,false)] 73 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 73 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (71:ℕ)^t5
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
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all614 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=71) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 71 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 73 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=71) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 4813408719) res7 (by decide : 0 < (4813408719:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 71) dm4 res71 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 71 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 73) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part10

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  change (Close [(3,4,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(43,1,false)] 45 3 ∧
    Close [(3,4,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(47,1,false)] 49 3 ∧
    Close [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)] 61 4 ∧
    Close [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)] 73 4) → Close [(3,4,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false)] 33 4
  rintro ⟨h0,h1,h2,h3⟩
  exact (splitExp [(3,4,true)] (p:=7) (e:=1) (D:=[(19,1,false),(29,1,false),(31,1,false)]) (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=3) (D:=[(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part0.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part1.result (firstCut (p:=43) (r:=3) (D:=[(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,4,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(43,1,false)]) (L:=45) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=3) (D:=[(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,4,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(47,1,false)]) (L:=49) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h1) (noPrime (K:=49) (L:=53) (by decide +kernel) (firstCut (p:=53) (r:=3) (D:=[(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part2.result (noPrime (K:=55) (L:=59) (by decide +kernel) (firstCut (p:=59) (r:=3) (D:=[(3,4,true),(7,1,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part3.result h2))))))))))) (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part4.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part5.result (firstCut (p:=43) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,4,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(43,1,false)]) (L:=45) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,4,true),(7,1,false),(19,1,false),(29,1,false),(31,1,false),(47,1,false)]) (L:=49) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h1) (noPrime (K:=49) (L:=53) (by decide +kernel) (firstCut (p:=53) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part6.result (noPrime (K:=55) (L:=59) (by decide +kernel) (firstCut (p:=59) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part7.result (firstCut (p:=61) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part8.result (noPrime (K:=63) (L:=67) (by decide +kernel) (firstCut (p:=67) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part9.result (noPrime (K:=69) (L:=71) (by decide +kernel) (firstCut (p:=71) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part10.result h3)))))))))))))))))
