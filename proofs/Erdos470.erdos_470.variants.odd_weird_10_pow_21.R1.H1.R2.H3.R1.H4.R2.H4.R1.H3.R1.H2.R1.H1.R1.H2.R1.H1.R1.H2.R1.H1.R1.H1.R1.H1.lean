import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [31, 39, 51, 57, 87, 93, 117, 153, 171, 221, 247, 261, 279, 323, 351, 377, 403, 459, 493, 513, 527, 551, 589, 663, 741, 783, 837, 899, 969, 1131, 1209, 1479, 1581, 1653, 1767, 1989, 2223, 2697, 2907, 3393, 3627, 4199, 4437, 4743, 4959, 5301, 5967, 6409, 6669, 6851, 7163, 7657, 8091, 8721, 9367, 10013, 10179, 10881, 11687, 12597, 13311, 14229, 14877, 15283, 15903, 17081, 19227, 20553, 21489, 22971, 24273, 28101, 30039, 35061, 37791, 45849, 51243, 57681, 61659, 64467, 68913, 84303, 90117, 105183, 113373, 121771, 130169, 137547, 153729, 173043, 184977, 193401, 198679, 206739, 222053, 252909, 270351, 290377, 315549, 365313, 390507, 412641, 461187, 596037, 666159, 871131, 1095939, 1171521, 1788111, 1998477, 2613393, 3287817, 3514563, 3774901, 5364333, 5995431, 7840179, 11324703, 33974109]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 101922327 :=
  checked small middle 25 (101922327/2) 69 101922327 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 101922327 3 14 :=
  rep_checked 101922327 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 101922327 13 37 :=
  rep_checked 101922327 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 101922327 19 43 :=
  rep_checked 101922327 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 101922327 29 53 :=
  rep_checked 101922327 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 101922327 31 69 :=
  rep_checked 101922327 31 69 [1, 3, 9, 13, 17, 19, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 69, 39, 9, 10, 42, 12, 13, 14, 46, 16, 17, 18, 19, 20, 21, 22, 23, 55, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 113373 201600 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 33 1 [(29,1,false),(31,1,false)] 113373 201600 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 2154087 3840480 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 33 1 [(29,1,false),(31,1,false)] 2154087 3840480 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 40927653 72979200 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 33 1 [(29,1,false),(31,1,false)] 40927653 72979200 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 777625407 1386614880 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 33 1 [(29,1,false),(31,1,false)] 777625407 1386614880 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 14774882733 26345692800 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 33 1 [(29,1,false),(31,1,false)] 14774882733 26345692800 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 280722771927 500568173280 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 33 1 [(29,1,false),(31,1,false)] 280722771927 500568173280 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 5333732666613 9510795302400 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 33 1 [(29,1,false),(31,1,false)] 5333732666613 9510795302400 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 101340920665647 180705110755680 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 33 1 [(29,1,false),(31,1,false)] 101340920665647 180705110755680 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1925477492647293 3433397104368000 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 33 1 [(29,1,false),(31,1,false)] 1925477492647293 3433397104368000 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
lemma block3 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 5967 10080 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 351 560 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1473849 2635200 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 25 33 1 [(29,1,false),(31,1,false)] 1473849 2635200 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 28003131 50200560 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 25 33 1 [(29,1,false),(31,1,false)] 28003131 50200560 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 532059489 953942400 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 33 1 [(29,1,false),(31,1,false)] 532059489 953942400 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 10109130291 18125037360 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 33 1 [(29,1,false),(31,1,false)] 10109130291 18125037360 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 192073475529 344375841600 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 33 1 [(29,1,false),(31,1,false)] 192073475529 344375841600 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 3649396035051 6543141122160 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 33 1 [(29,1,false),(31,1,false)] 3649396035051 6543141122160 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 69338524665969 124319681452800 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 33 1 [(29,1,false),(31,1,false)] 69338524665969 124319681452800 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1317431968653411 2362073947734960 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 33 1 [(29,1,false),(31,1,false)] 1317431968653411 2362073947734960 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 25031207404414809 44879405007096000 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 33 1 [(29,1,false),(31,1,false)] 25031207404414809 44879405007096000 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
lemma block14 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 77571 131760 = true := by
  rw [slots]
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block13 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 4563 7320 = true := by
  rw [slots]
  exact unchanged block14

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 59319 95200 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 59319 95200 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 771147 1237640 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 771147 1237640 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 10024911 16089360 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 10024911 16089360 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 130323843 209161720 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 130323843 209161720 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1694209959 2719102400 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1694209959 2719102400 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 22024729467 35348331240 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 22024729467 35348331240 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 286321483071 459528306160 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 286321483071 459528306160 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3722179279923 5973867980120 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3722179279923 5973867980120 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 48388330638999 77660283741600 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 48388330638999 77660283741600 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 629048298306987 1009583688640840 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 629048298306987 1009583688640840 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 8177627877990831 13124587952330960 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 8177627877990831 13124587952330960 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 27 40 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block13 ?_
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

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 340119 609840 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 25 33 1 [(29,1,false),(31,1,false)] 340119 609840 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 6462261 11617452 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 25 33 1 [(29,1,false),(31,1,false)] 6462261 11617452 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 122782959 220762080 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 25 33 1 [(29,1,false),(31,1,false)] 122782959 220762080 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 2332876221 4194510012 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 25 33 1 [(29,1,false),(31,1,false)] 2332876221 4194510012 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 44324648199 79695720720 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 25 33 1 [(29,1,false),(31,1,false)] 44324648199 79695720720 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 842168315781 1514218724172 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 25 33 1 [(29,1,false),(31,1,false)] 842168315781 1514218724172 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 16001197999839 28770155789760 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 25 33 1 [(29,1,false),(31,1,false)] 16001197999839 28770155789760 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 304022761996941 546632960035932 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 25 33 1 [(29,1,false),(31,1,false)] 304022761996941 546632960035932 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 5776432477941879 10386026240713200 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 25 33 1 [(29,1,false),(31,1,false)] 5776432477941879 10386026240713200 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
lemma block37 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 17901 30492 = true := by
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block36 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1053 1694 = true := by
  rw [slots]
  exact unchanged block37

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 4421547 7971480 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 25 33 1 [(29,1,false),(31,1,false)] 4421547 7971480 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 84009393 151856694 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 25 33 1 [(29,1,false),(31,1,false)] 84009393 151856694 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1596178467 2885675760 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 25 33 1 [(29,1,false),(31,1,false)] 1596178467 2885675760 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 30327390873 54828238014 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 25 33 1 [(29,1,false),(31,1,false)] 30327390873 54828238014 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 576220426587 1041736920840 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 25 33 1 [(29,1,false),(31,1,false)] 576220426587 1041736920840 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 10948188105153 19793001894534 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 25 33 1 [(29,1,false),(31,1,false)] 10948188105153 19793001894534 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 208015573997907 376067036394720 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 25 33 1 [(29,1,false),(31,1,false)] 208015573997907 376067036394720 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 3952295905960233 7145273691898254 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 25 33 1 [(29,1,false),(31,1,false)] 3952295905960233 7145273691898254 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
lemma block48 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 232713 398574 = true := by
  rw [slots]
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block47 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 13689 22143 = true := by
  rw [slots]
  exact unchanged block48

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 57480111 103672800 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 25 33 1 [(29,1,false),(31,1,false)] 57480111 103672800 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1092122109 1974966840 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 25 33 1 [(29,1,false),(31,1,false)] 1092122109 1974966840 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 20750320071 37529553600 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 25 33 1 [(29,1,false),(31,1,false)] 20750320071 37529553600 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 394256081349 713066702040 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 25 33 1 [(29,1,false),(31,1,false)] 394256081349 713066702040 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 7490865545631 13548272522400 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 25 33 1 [(29,1,false),(31,1,false)] 7490865545631 13548272522400 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 142326445366989 257417183109240 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 25 33 1 [(29,1,false),(31,1,false)] 142326445366989 257417183109240 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 2704202461972791 4890926484259200 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 25 33 1 [(29,1,false),(31,1,false)] 2704202461972791 4890926484259200 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
lemma block58 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 3025269 5183640 = true := by
  rw [slots]
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block57 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 177957 287980 = true := by
  rw [slots]
  exact unchanged block58

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2313441 3743861 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2313441 3743861 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 30074733 48670314 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 30074733 48670314 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 390971529 632714203 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 390971529 632714203 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 5082629877 8225284760 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 5082629877 8225284760 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 66074188401 106928702001 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 66074188401 106928702001 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 858964449213 1390073126134 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 858964449213 1390073126134 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 11166537839769 18070950639863 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 11166537839769 18070950639863 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 145164991916997 234922358318340 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 145164991916997 234922358318340 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1887144894920961 3053990658138541 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1887144894920961 3053990658138541 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 24532883633972493 39701878555801154 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 24532883633972493 39701878555801154 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
lemma block35 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block36 ?_
  refine next_exp block47 ?_
  refine next_exp block57 ?_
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block79 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1020357 1834560 = true) := ⟨by decide +kernel⟩
lemma block79 : slots 25 33 1 [(29,1,false),(31,1,false)] 1020357 1834560 = true := tile_block79.h

set_option maxHeartbeats 6400000 in
def tile_block80 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 19386783 34948368 = true) := ⟨by decide +kernel⟩
lemma block80 : slots 25 33 1 [(29,1,false),(31,1,false)] 19386783 34948368 = true := tile_block80.h

set_option maxHeartbeats 6400000 in
def tile_block81 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 368348877 664110720 = true) := ⟨by decide +kernel⟩
lemma block81 : slots 25 33 1 [(29,1,false),(31,1,false)] 368348877 664110720 = true := tile_block81.h

set_option maxHeartbeats 6400000 in
def tile_block82 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 6998628663 12618195408 = true) := ⟨by decide +kernel⟩
lemma block82 : slots 25 33 1 [(29,1,false),(31,1,false)] 6998628663 12618195408 = true := tile_block82.h

set_option maxHeartbeats 6400000 in
def tile_block83 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 132973944597 239745804480 = true) := ⟨by decide +kernel⟩
lemma block83 : slots 25 33 1 [(29,1,false),(31,1,false)] 132973944597 239745804480 = true := tile_block83.h

set_option maxHeartbeats 6400000 in
def tile_block84 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 2526504947343 4555170376848 = true) := ⟨by decide +kernel⟩
lemma block84 : slots 25 33 1 [(29,1,false),(31,1,false)] 2526504947343 4555170376848 = true := tile_block84.h

set_option maxHeartbeats 6400000 in
def tile_block85 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 48003593999517 86548237251840 = true) := ⟨by decide +kernel⟩
lemma block85 : slots 25 33 1 [(29,1,false),(31,1,false)] 48003593999517 86548237251840 = true := tile_block85.h

set_option maxHeartbeats 6400000 in
def tile_block86 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 912068285990823 1644416507876688 = true) := ⟨by decide +kernel⟩
lemma block86 : slots 25 33 1 [(29,1,false),(31,1,false)] 912068285990823 1644416507876688 = true := tile_block86.h

set_option maxHeartbeats 6400000 in
def tile_block87 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 17329297433825637 31243913649748800 = true) := ⟨by decide +kernel⟩
lemma block87 : slots 25 33 1 [(29,1,false),(31,1,false)] 17329297433825637 31243913649748800 = true := tile_block87.h

set_option maxHeartbeats 6400000 in
lemma block78 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 53703 91728 = true := by
  rw [slots]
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
lemma block77 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3159 5096 = true := by
  rw [slots]
  exact unchanged block78

set_option maxHeartbeats 6400000 in
def tile_block90 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 13264641 23980320 = true) := ⟨by decide +kernel⟩
lemma block90 : slots 25 33 1 [(29,1,false),(31,1,false)] 13264641 23980320 = true := tile_block90.h

set_option maxHeartbeats 6400000 in
def tile_block91 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 252028179 456825096 = true) := ⟨by decide +kernel⟩
lemma block91 : slots 25 33 1 [(29,1,false),(31,1,false)] 252028179 456825096 = true := tile_block91.h

set_option maxHeartbeats 6400000 in
def tile_block92 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 4788535401 8680875840 = true) := ⟨by decide +kernel⟩
lemma block92 : slots 25 33 1 [(29,1,false),(31,1,false)] 4788535401 8680875840 = true := tile_block92.h

set_option maxHeartbeats 6400000 in
def tile_block93 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 90982172619 164937839976 = true) := ⟨by decide +kernel⟩
lemma block93 : slots 25 33 1 [(29,1,false),(31,1,false)] 90982172619 164937839976 = true := tile_block93.h

set_option maxHeartbeats 6400000 in
def tile_block94 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1728661279761 3133820158560 = true) := ⟨by decide +kernel⟩
lemma block94 : slots 25 33 1 [(29,1,false),(31,1,false)] 1728661279761 3133820158560 = true := tile_block94.h

set_option maxHeartbeats 6400000 in
def tile_block95 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 32844564315459 59542584211656 = true) := ⟨by decide +kernel⟩
lemma block95 : slots 25 33 1 [(29,1,false),(31,1,false)] 32844564315459 59542584211656 = true := tile_block95.h

set_option maxHeartbeats 6400000 in
def tile_block96 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 624046721993721 1131309101220480 = true) := ⟨by decide +kernel⟩
lemma block96 : slots 25 33 1 [(29,1,false),(31,1,false)] 624046721993721 1131309101220480 = true := tile_block96.h

set_option maxHeartbeats 6400000 in
def tile_block97 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 11856887717880699 21494872924388136 = true) := ⟨by decide +kernel⟩
lemma block97 : slots 25 33 1 [(29,1,false),(31,1,false)] 11856887717880699 21494872924388136 = true := tile_block97.h

set_option maxHeartbeats 6400000 in
lemma block89 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 698139 1199016 = true := by
  rw [slots]
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block88 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 41067 66612 = true := by
  rw [slots]
  exact unchanged block89

set_option maxHeartbeats 6400000 in
def tile_block98 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 533871 866320 = true) := ⟨by decide +kernel⟩
lemma block98 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 533871 866320 = true := tile_block98.h

set_option maxHeartbeats 6400000 in
def tile_block99 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 6940323 11262524 = true) := ⟨by decide +kernel⟩
lemma block99 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 6940323 11262524 = true := tile_block99.h

set_option maxHeartbeats 6400000 in
def tile_block100 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 90224199 146413176 = true) := ⟨by decide +kernel⟩
lemma block100 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 90224199 146413176 = true := tile_block100.h

set_option maxHeartbeats 6400000 in
def tile_block101 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1172914587 1903371652 = true) := ⟨by decide +kernel⟩
lemma block101 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1172914587 1903371652 = true := tile_block101.h

set_option maxHeartbeats 6400000 in
def tile_block102 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 15247889631 24743831840 = true) := ⟨by decide +kernel⟩
lemma block102 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 15247889631 24743831840 = true := tile_block102.h

set_option maxHeartbeats 6400000 in
def tile_block103 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 198222565203 321669814284 = true) := ⟨by decide +kernel⟩
lemma block103 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 198222565203 321669814284 = true := tile_block103.h

set_option maxHeartbeats 6400000 in
def tile_block104 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2576893347639 4181707586056 = true) := ⟨by decide +kernel⟩
lemma block104 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2576893347639 4181707586056 = true := tile_block104.h

set_option maxHeartbeats 6400000 in
def tile_block105 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 33499613519307 54362198619092 = true) := ⟨by decide +kernel⟩
lemma block105 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 33499613519307 54362198619092 = true := tile_block105.h

set_option maxHeartbeats 6400000 in
def tile_block106 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 435494975750991 706708582048560 = true) := ⟨by decide +kernel⟩
lemma block106 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 435494975750991 706708582048560 = true := tile_block106.h

set_option maxHeartbeats 6400000 in
def tile_block107 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 5661434684762883 9187211566631644 = true) := ⟨by decide +kernel⟩
lemma block107 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 5661434684762883 9187211566631644 = true := tile_block107.h

set_option maxHeartbeats 6400000 in
lemma block76 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block77 ?_
  refine next_exp block88 ?_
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block111 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 3061071 5508720 = true) := ⟨by decide +kernel⟩
lemma block111 : slots 25 33 1 [(29,1,false),(31,1,false)] 3061071 5508720 = true := tile_block111.h

set_option maxHeartbeats 6400000 in
def tile_block112 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 58160349 104941116 = true) := ⟨by decide +kernel⟩
lemma block112 : slots 25 33 1 [(29,1,false),(31,1,false)] 58160349 104941116 = true := tile_block112.h

set_option maxHeartbeats 6400000 in
def tile_block113 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1105046631 1994156640 = true) := ⟨by decide +kernel⟩
lemma block113 : slots 25 33 1 [(29,1,false),(31,1,false)] 1105046631 1994156640 = true := tile_block113.h

set_option maxHeartbeats 6400000 in
def tile_block114 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 20995885989 37889251596 = true) := ⟨by decide +kernel⟩
lemma block114 : slots 25 33 1 [(29,1,false),(31,1,false)] 20995885989 37889251596 = true := tile_block114.h

set_option maxHeartbeats 6400000 in
def tile_block115 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 398921833791 719896055760 = true) := ⟨by decide +kernel⟩
lemma block115 : slots 25 33 1 [(29,1,false),(31,1,false)] 398921833791 719896055760 = true := tile_block115.h

set_option maxHeartbeats 6400000 in
def tile_block116 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 7579514842029 13678025334876 = true) := ⟨by decide +kernel⟩
lemma block116 : slots 25 33 1 [(29,1,false),(31,1,false)] 7579514842029 13678025334876 = true := tile_block116.h

set_option maxHeartbeats 6400000 in
def tile_block117 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 144010781998551 259882481638080 = true) := ⟨by decide +kernel⟩
lemma block117 : slots 25 33 1 [(29,1,false),(31,1,false)] 144010781998551 259882481638080 = true := tile_block117.h

set_option maxHeartbeats 6400000 in
def tile_block118 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 2736204857972469 4937767151398956 = true) := ⟨by decide +kernel⟩
lemma block118 : slots 25 33 1 [(29,1,false),(31,1,false)] 2736204857972469 4937767151398956 = true := tile_block118.h

set_option maxHeartbeats 6400000 in
lemma block110 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 161109 275436 = true := by
  rw [slots]
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block109 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 9477 15302 = true := by
  rw [slots]
  exact unchanged block110

set_option maxHeartbeats 6400000 in
def tile_block121 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 39793923 72006840 = true) := ⟨by decide +kernel⟩
lemma block121 : slots 25 33 1 [(29,1,false),(31,1,false)] 39793923 72006840 = true := tile_block121.h

set_option maxHeartbeats 6400000 in
def tile_block122 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 756084537 1371730302 = true) := ⟨by decide +kernel⟩
lemma block122 : slots 25 33 1 [(29,1,false),(31,1,false)] 756084537 1371730302 = true := tile_block122.h

set_option maxHeartbeats 6400000 in
def tile_block123 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 14365606203 26066476080 = true) := ⟨by decide +kernel⟩
lemma block123 : slots 25 33 1 [(29,1,false),(31,1,false)] 14365606203 26066476080 = true := tile_block123.h

set_option maxHeartbeats 6400000 in
def tile_block124 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 272946517857 495266645862 = true) := ⟨by decide +kernel⟩
lemma block124 : slots 25 33 1 [(29,1,false),(31,1,false)] 272946517857 495266645862 = true := tile_block124.h

set_option maxHeartbeats 6400000 in
def tile_block125 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 5185983839283 9410069871720 = true) := ⟨by decide +kernel⟩
lemma block125 : slots 25 33 1 [(29,1,false),(31,1,false)] 5185983839283 9410069871720 = true := tile_block125.h

set_option maxHeartbeats 6400000 in
def tile_block126 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 98533692946377 178791331163022 = true) := ⟨by decide +kernel⟩
lemma block126 : slots 25 33 1 [(29,1,false),(31,1,false)] 98533692946377 178791331163022 = true := tile_block126.h

set_option maxHeartbeats 6400000 in
def tile_block127 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1872140165981163 3397035295697760 = true) := ⟨by decide +kernel⟩
lemma block127 : slots 25 33 1 [(29,1,false),(31,1,false)] 1872140165981163 3397035295697760 = true := tile_block127.h

set_option maxHeartbeats 6400000 in
lemma block120 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 2094417 3600342 = true := by
  rw [slots]
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  refine next_exp block127 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block119 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 123201 200019 = true := by
  rw [slots]
  exact unchanged block120

set_option maxHeartbeats 6400000 in
def tile_block128 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1601613 2601340 = true) := ⟨by decide +kernel⟩
lemma block128 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1601613 2601340 = true := tile_block128.h

set_option maxHeartbeats 6400000 in
def tile_block129 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 20820969 33818513 = true) := ⟨by decide +kernel⟩
lemma block129 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 20820969 33818513 = true := tile_block129.h

set_option maxHeartbeats 6400000 in
def tile_block130 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 270672597 439641762 = true) := ⟨by decide +kernel⟩
lemma block130 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 270672597 439641762 = true := tile_block130.h

set_option maxHeartbeats 6400000 in
def tile_block131 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3518743761 5715343999 = true) := ⟨by decide +kernel⟩
lemma block131 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3518743761 5715343999 = true := tile_block131.h

set_option maxHeartbeats 6400000 in
def tile_block132 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 45743668893 74299473080 = true) := ⟨by decide +kernel⟩
lemma block132 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 45743668893 74299473080 = true := tile_block132.h

set_option maxHeartbeats 6400000 in
def tile_block133 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 594667695609 965893151133 = true) := ⟨by decide +kernel⟩
lemma block133 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 594667695609 965893151133 = true := tile_block133.h

set_option maxHeartbeats 6400000 in
def tile_block134 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 7730680042917 12556610965822 = true) := ⟨by decide +kernel⟩
lemma block134 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 7730680042917 12556610965822 = true := tile_block134.h

set_option maxHeartbeats 6400000 in
def tile_block135 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 100498840557921 163235942556779 = true) := ⟨by decide +kernel⟩
lemma block135 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 100498840557921 163235942556779 = true := tile_block135.h

set_option maxHeartbeats 6400000 in
def tile_block136 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1306484927252973 2122067253239220 = true) := ⟨by decide +kernel⟩
lemma block136 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1306484927252973 2122067253239220 = true := tile_block136.h

set_option maxHeartbeats 6400000 in
def tile_block137 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 16984304054288649 27586874292110953 = true) := ⟨by decide +kernel⟩
lemma block137 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 16984304054288649 27586874292110953 = true := tile_block137.h

set_option maxHeartbeats 6400000 in
lemma block108 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block109 ?_
  refine next_exp block119 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block141 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 9183213 16531200 = true) := ⟨by decide +kernel⟩
lemma block141 : slots 25 33 1 [(29,1,false),(31,1,false)] 9183213 16531200 = true := tile_block141.h

set_option maxHeartbeats 6400000 in
def tile_block142 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 174481047 314919360 = true) := ⟨by decide +kernel⟩
lemma block142 : slots 25 33 1 [(29,1,false),(31,1,false)] 174481047 314919360 = true := tile_block142.h

set_option maxHeartbeats 6400000 in
def tile_block143 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 3315139893 5984294400 = true) := ⟨by decide +kernel⟩
lemma block143 : slots 25 33 1 [(29,1,false),(31,1,false)] 3315139893 5984294400 = true := tile_block143.h

set_option maxHeartbeats 6400000 in
def tile_block144 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 62987657967 113702420160 = true) := ⟨by decide +kernel⟩
lemma block144 : slots 25 33 1 [(29,1,false),(31,1,false)] 62987657967 113702420160 = true := tile_block144.h

set_option maxHeartbeats 6400000 in
def tile_block145 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1196765501373 2160346809600 = true) := ⟨by decide +kernel⟩
lemma block145 : slots 25 33 1 [(29,1,false),(31,1,false)] 1196765501373 2160346809600 = true := tile_block145.h

set_option maxHeartbeats 6400000 in
def tile_block146 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 22738544526087 41046590208960 = true) := ⟨by decide +kernel⟩
lemma block146 : slots 25 33 1 [(29,1,false),(31,1,false)] 22738544526087 41046590208960 = true := tile_block146.h

set_option maxHeartbeats 6400000 in
def tile_block147 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 432032345995653 779885214796800 = true) := ⟨by decide +kernel⟩
lemma block147 : slots 25 33 1 [(29,1,false),(31,1,false)] 432032345995653 779885214796800 = true := tile_block147.h

set_option maxHeartbeats 6400000 in
def tile_block148 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 8208614573917407 14817819081965760 = true) := ⟨by decide +kernel⟩
lemma block148 : slots 25 33 1 [(29,1,false),(31,1,false)] 8208614573917407 14817819081965760 = true := tile_block148.h

set_option maxHeartbeats 6400000 in
lemma block140 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 483327 826560 = true := by
  rw [slots]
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
lemma block139 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 28431 45920 = true := by
  rw [slots]
  exact unchanged block140

set_option maxHeartbeats 6400000 in
def tile_block151 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 119381769 216086400 = true) := ⟨by decide +kernel⟩
lemma block151 : slots 25 33 1 [(29,1,false),(31,1,false)] 119381769 216086400 = true := tile_block151.h

set_option maxHeartbeats 6400000 in
def tile_block152 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 2268253611 4116445920 = true) := ⟨by decide +kernel⟩
lemma block152 : slots 25 33 1 [(29,1,false),(31,1,false)] 2268253611 4116445920 = true := tile_block152.h

set_option maxHeartbeats 6400000 in
def tile_block153 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 43096818609 78223276800 = true) := ⟨by decide +kernel⟩
lemma block153 : slots 25 33 1 [(29,1,false),(31,1,false)] 43096818609 78223276800 = true := tile_block153.h

set_option maxHeartbeats 6400000 in
def tile_block154 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 818839553571 1486253063520 = true) := ⟨by decide +kernel⟩
lemma block154 : slots 25 33 1 [(29,1,false),(31,1,false)] 818839553571 1486253063520 = true := tile_block154.h

set_option maxHeartbeats 6400000 in
def tile_block155 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 15557951517849 28238819011200 = true) := ⟨by decide +kernel⟩
lemma block155 : slots 25 33 1 [(29,1,false),(31,1,false)] 15557951517849 28238819011200 = true := tile_block155.h

set_option maxHeartbeats 6400000 in
def tile_block156 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 295601078839131 536537572017120 = true) := ⟨by decide +kernel⟩
lemma block156 : slots 25 33 1 [(29,1,false),(31,1,false)] 295601078839131 536537572017120 = true := tile_block156.h

set_option maxHeartbeats 6400000 in
def tile_block157 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 5616420497943489 10194213879129600 = true) := ⟨by decide +kernel⟩
lemma block157 : slots 25 33 1 [(29,1,false),(31,1,false)] 5616420497943489 10194213879129600 = true := tile_block157.h

set_option maxHeartbeats 6400000 in
lemma block150 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 6283251 10804320 = true := by
  rw [slots]
  refine next_exp block151 ?_
  refine next_exp block152 ?_
  refine next_exp block153 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  refine next_exp block157 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block149 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 369603 600240 = true := by
  rw [slots]
  exact unchanged block150

set_option maxHeartbeats 6400000 in
def tile_block158 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 4804839 7806400 = true) := ⟨by decide +kernel⟩
lemma block158 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 4804839 7806400 = true := tile_block158.h

set_option maxHeartbeats 6400000 in
def tile_block159 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 62462907 101486480 = true) := ⟨by decide +kernel⟩
lemma block159 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 62462907 101486480 = true := tile_block159.h

set_option maxHeartbeats 6400000 in
def tile_block160 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 812017791 1319327520 = true) := ⟨by decide +kernel⟩
lemma block160 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 812017791 1319327520 = true := tile_block160.h

set_option maxHeartbeats 6400000 in
def tile_block161 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 10556231283 17151261040 = true) := ⟨by decide +kernel⟩
lemma block161 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 10556231283 17151261040 = true := tile_block161.h

set_option maxHeartbeats 6400000 in
def tile_block162 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 137231006679 222966396800 = true) := ⟨by decide +kernel⟩
lemma block162 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 137231006679 222966396800 = true := tile_block162.h

set_option maxHeartbeats 6400000 in
def tile_block163 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1784003086827 2898563161680 = true) := ⟨by decide +kernel⟩
lemma block163 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1784003086827 2898563161680 = true := tile_block163.h

set_option maxHeartbeats 6400000 in
def tile_block164 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 23192040128751 37681321105120 = true) := ⟨by decide +kernel⟩
lemma block164 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 23192040128751 37681321105120 = true := tile_block164.h

set_option maxHeartbeats 6400000 in
def tile_block165 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 301496521673763 489857174369840 = true) := ⟨by decide +kernel⟩
lemma block165 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 301496521673763 489857174369840 = true := tile_block165.h

set_option maxHeartbeats 6400000 in
def tile_block166 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3919454781758919 6368143266811200 = true) := ⟨by decide +kernel⟩
lemma block166 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3919454781758919 6368143266811200 = true := tile_block166.h

set_option maxHeartbeats 6400000 in
lemma block138 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2187 3280 = true := by
  rw [slots]
  refine next_exp block139 ?_
  refine next_exp block149 ?_
  refine next_exp block158 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  refine next_exp block161 ?_
  refine next_exp block162 ?_
  refine next_exp block163 ?_
  refine next_exp block164 ?_
  refine next_exp block165 ?_
  refine next_exp block166 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block170 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 27549639 49598640 = true) := ⟨by decide +kernel⟩
lemma block170 : slots 25 33 1 [(29,1,false),(31,1,false)] 27549639 49598640 = true := tile_block170.h

set_option maxHeartbeats 6400000 in
def tile_block171 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 523443141 944854092 = true) := ⟨by decide +kernel⟩
lemma block171 : slots 25 33 1 [(29,1,false),(31,1,false)] 523443141 944854092 = true := tile_block171.h

set_option maxHeartbeats 6400000 in
def tile_block172 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 9945419679 17954707680 = true) := ⟨by decide +kernel⟩
lemma block172 : slots 25 33 1 [(29,1,false),(31,1,false)] 9945419679 17954707680 = true := tile_block172.h

set_option maxHeartbeats 6400000 in
def tile_block173 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 188962973901 341141925852 = true) := ⟨by decide +kernel⟩
lemma block173 : slots 25 33 1 [(29,1,false),(31,1,false)] 188962973901 341141925852 = true := tile_block173.h

set_option maxHeartbeats 6400000 in
def tile_block174 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 3590296504119 6481699071120 = true) := ⟨by decide +kernel⟩
lemma block174 : slots 25 33 1 [(29,1,false),(31,1,false)] 3590296504119 6481699071120 = true := tile_block174.h

set_option maxHeartbeats 6400000 in
def tile_block175 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 68215633578261 123152284831212 = true) := ⟨by decide +kernel⟩
lemma block175 : slots 25 33 1 [(29,1,false),(31,1,false)] 68215633578261 123152284831212 = true := tile_block175.h

set_option maxHeartbeats 6400000 in
def tile_block176 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 1296097037986959 2339893414272960 = true) := ⟨by decide +kernel⟩
lemma block176 : slots 25 33 1 [(29,1,false),(31,1,false)] 1296097037986959 2339893414272960 = true := tile_block176.h

set_option maxHeartbeats 6400000 in
def tile_block177 : Tile (slots 25 33 1 [(29,1,false),(31,1,false)] 24625843721752221 44457974873666172 = true) := ⟨by decide +kernel⟩
lemma block177 : slots 25 33 1 [(29,1,false),(31,1,false)] 24625843721752221 44457974873666172 = true := tile_block177.h

set_option maxHeartbeats 6400000 in
lemma block169 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 1449981 2479932 = true := by
  rw [slots]
  refine next_exp block170 ?_
  refine next_exp block171 ?_
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  refine next_exp block174 ?_
  refine next_exp block175 ?_
  refine next_exp block176 ?_
  refine next_exp block177 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block168 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 85293 137774 = true := by
  rw [slots]
  exact unchanged block169

set_option maxHeartbeats 6400000 in
def tile_block178 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1108809 1800903 = true) := ⟨by decide +kernel⟩
lemma block178 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1108809 1800903 = true := tile_block178.h

set_option maxHeartbeats 6400000 in
def tile_block179 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 14414517 23421580 = true) := ⟨by decide +kernel⟩
lemma block179 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 14414517 23421580 = true := tile_block179.h

set_option maxHeartbeats 6400000 in
def tile_block180 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 187388721 304490381 = true) := ⟨by decide +kernel⟩
lemma block180 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 187388721 304490381 = true := tile_block180.h

set_option maxHeartbeats 6400000 in
def tile_block181 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2436053373 3958384794 = true) := ⟨by decide +kernel⟩
lemma block181 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2436053373 3958384794 = true := tile_block181.h

set_option maxHeartbeats 6400000 in
def tile_block182 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 31668693849 51459012163 = true) := ⟨by decide +kernel⟩
lemma block182 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 31668693849 51459012163 = true := tile_block182.h

set_option maxHeartbeats 6400000 in
def tile_block183 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 411693020037 668967167960 = true) := ⟨by decide +kernel⟩
lemma block183 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 411693020037 668967167960 = true := tile_block183.h

set_option maxHeartbeats 6400000 in
def tile_block184 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 5352009260481 8696573193321 = true) := ⟨by decide +kernel⟩
lemma block184 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 5352009260481 8696573193321 = true := tile_block184.h

set_option maxHeartbeats 6400000 in
def tile_block185 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 69576120386253 113055451523014 = true) := ⟨by decide +kernel⟩
lemma block185 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 69576120386253 113055451523014 = true := tile_block185.h

set_option maxHeartbeats 6400000 in
def tile_block186 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 904489565021289 1469720869809023 = true) := ⟨by decide +kernel⟩
lemma block186 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 904489565021289 1469720869809023 = true := tile_block186.h

set_option maxHeartbeats 6400000 in
def tile_block187 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 11758364345276757 19106371307527140 = true) := ⟨by decide +kernel⟩
lemma block187 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 11758364345276757 19106371307527140 = true := tile_block187.h

set_option maxHeartbeats 6400000 in
lemma block167 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 6561 9841 = true := by
  rw [slots]
  refine next_exp block168 ?_
  refine next_exp block178 ?_
  refine next_exp block179 ?_
  refine next_exp block180 ?_
  refine next_exp block181 ?_
  refine next_exp block182 ?_
  refine next_exp block183 ?_
  refine next_exp block184 ?_
  refine next_exp block185 ?_
  refine next_exp block186 ?_
  refine next_exp block187 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block189 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 255879 413336 = true) := ⟨by decide +kernel⟩
lemma block189 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 255879 413336 = true := tile_block189.h

set_option maxHeartbeats 6400000 in
def tile_block190 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3326427 5402892 = true) := ⟨by decide +kernel⟩
lemma block190 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3326427 5402892 = true := tile_block190.h

set_option maxHeartbeats 6400000 in
def tile_block191 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 43243551 70267120 = true) := ⟨by decide +kernel⟩
lemma block191 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 43243551 70267120 = true := tile_block191.h

set_option maxHeartbeats 6400000 in
def tile_block192 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 562166163 913502084 = true) := ⟨by decide +kernel⟩
lemma block192 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 562166163 913502084 = true := tile_block192.h

set_option maxHeartbeats 6400000 in
def tile_block193 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 7308160119 11875556616 = true) := ⟨by decide +kernel⟩
lemma block193 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 7308160119 11875556616 = true := tile_block193.h

set_option maxHeartbeats 6400000 in
def tile_block194 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 95006081547 154382265532 = true) := ⟨by decide +kernel⟩
lemma block194 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 95006081547 154382265532 = true := tile_block194.h

set_option maxHeartbeats 6400000 in
def tile_block195 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1235079060111 2006969481440 = true) := ⟨by decide +kernel⟩
lemma block195 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1235079060111 2006969481440 = true := tile_block195.h

set_option maxHeartbeats 6400000 in
def tile_block196 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 16056027781443 26090603288244 = true) := ⟨by decide +kernel⟩
lemma block196 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 16056027781443 26090603288244 = true := tile_block196.h

set_option maxHeartbeats 6400000 in
def tile_block197 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 208728361158759 339177842776696 = true) := ⟨by decide +kernel⟩
lemma block197 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 208728361158759 339177842776696 = true := tile_block197.h

set_option maxHeartbeats 6400000 in
def tile_block198 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2713468695063867 4409311956126572 = true) := ⟨by decide +kernel⟩
lemma block198 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2713468695063867 4409311956126572 = true := tile_block198.h

set_option maxHeartbeats 6400000 in
lemma block188 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 19683 29524 = true := by
  rw [slots]
  refine next_exp block189 ?_
  refine next_exp block190 ?_
  refine next_exp block191 ?_
  refine next_exp block192 ?_
  refine next_exp block193 ?_
  refine next_exp block194 ?_
  refine next_exp block195 ?_
  refine next_exp block196 ?_
  refine next_exp block197 ?_
  refine next_exp block198 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block200 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 767637 1240022 = true) := ⟨by decide +kernel⟩
lemma block200 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 767637 1240022 = true := tile_block200.h

set_option maxHeartbeats 6400000 in
def tile_block201 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 9979281 16208859 = true) := ⟨by decide +kernel⟩
lemma block201 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 9979281 16208859 = true := tile_block201.h

set_option maxHeartbeats 6400000 in
def tile_block202 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 129730653 210803740 = true) := ⟨by decide +kernel⟩
lemma block202 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 129730653 210803740 = true := tile_block202.h

set_option maxHeartbeats 6400000 in
def tile_block203 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1686498489 2740537193 = true) := ⟨by decide +kernel⟩
lemma block203 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1686498489 2740537193 = true := tile_block203.h

set_option maxHeartbeats 6400000 in
def tile_block204 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 21924480357 35627072082 = true) := ⟨by decide +kernel⟩
lemma block204 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 21924480357 35627072082 = true := tile_block204.h

set_option maxHeartbeats 6400000 in
def tile_block205 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 285018244641 463152025639 = true) := ⟨by decide +kernel⟩
lemma block205 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 285018244641 463152025639 = true := tile_block205.h

set_option maxHeartbeats 6400000 in
def tile_block206 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3705237180333 6020976421880 = true) := ⟨by decide +kernel⟩
lemma block206 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3705237180333 6020976421880 = true := tile_block206.h

set_option maxHeartbeats 6400000 in
def tile_block207 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 48168083344329 78272693573013 = true) := ⟨by decide +kernel⟩
lemma block207 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 48168083344329 78272693573013 = true := tile_block207.h

set_option maxHeartbeats 6400000 in
def tile_block208 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 626185083476277 1017545016537742 = true) := ⟨by decide +kernel⟩
lemma block208 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 626185083476277 1017545016537742 = true := tile_block208.h

set_option maxHeartbeats 6400000 in
def tile_block209 : Tile (slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 8140406085191601 13228085215079219 = true) := ⟨by decide +kernel⟩
lemma block209 : slots 25 33 1 [(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 8140406085191601 13228085215079219 = true := tile_block209.h

set_option maxHeartbeats 6400000 in
lemma block199 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 59049 88573 = true := by
  rw [slots]
  refine next_exp block200 ?_
  refine next_exp block201 ?_
  refine next_exp block202 ?_
  refine next_exp block203 ?_
  refine next_exp block204 ?_
  refine next_exp block205 ?_
  refine next_exp block206 ?_
  refine next_exp block207 ?_
  refine next_exp block208 ?_
  refine next_exp block209 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block210 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block210 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 177147 265720 = true := tile_block210.h

set_option maxHeartbeats 6400000 in
def tile_block211 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block211 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 531441 797161 = true := tile_block211.h

set_option maxHeartbeats 6400000 in
def tile_block212 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block212 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1594323 2391484 = true := tile_block212.h

set_option maxHeartbeats 6400000 in
def tile_block213 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block213 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 4782969 7174453 = true := tile_block213.h

set_option maxHeartbeats 6400000 in
def tile_block214 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block214 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 14348907 21523360 = true := tile_block214.h

set_option maxHeartbeats 6400000 in
def tile_block215 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block215 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 43046721 64570081 = true := tile_block215.h

set_option maxHeartbeats 6400000 in
def tile_block216 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block216 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 129140163 193710244 = true := tile_block216.h

set_option maxHeartbeats 6400000 in
def tile_block217 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block217 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 387420489 581130733 = true := tile_block217.h

set_option maxHeartbeats 6400000 in
def tile_block218 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block218 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1162261467 1743392200 = true := tile_block218.h

set_option maxHeartbeats 6400000 in
def tile_block219 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block219 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 3486784401 5230176601 = true := tile_block219.h

set_option maxHeartbeats 6400000 in
def tile_block220 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block220 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 10460353203 15690529804 = true := tile_block220.h

set_option maxHeartbeats 6400000 in
def tile_block221 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block221 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 31381059609 47071589413 = true := tile_block221.h

set_option maxHeartbeats 6400000 in
def tile_block222 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block222 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 94143178827 141214768240 = true := tile_block222.h

set_option maxHeartbeats 6400000 in
def tile_block223 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block223 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 282429536481 423644304721 = true := tile_block223.h

set_option maxHeartbeats 6400000 in
def tile_block224 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block224 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 847288609443 1270932914164 = true := tile_block224.h

set_option maxHeartbeats 6400000 in
def tile_block225 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block225 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 2541865828329 3812798742493 = true := tile_block225.h

set_option maxHeartbeats 6400000 in
def tile_block226 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block226 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 7625597484987 11438396227480 = true := tile_block226.h

set_option maxHeartbeats 6400000 in
def tile_block227 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block227 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 22876792454961 34315188682441 = true := tile_block227.h

set_option maxHeartbeats 6400000 in
def tile_block228 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block228 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 68630377364883 102945566047324 = true := tile_block228.h

set_option maxHeartbeats 6400000 in
def tile_block229 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block229 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 205891132094649 308836698141973 = true := tile_block229.h

set_option maxHeartbeats 6400000 in
def tile_block230 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 617673396283947 926510094425920 = true) := ⟨by decide +kernel⟩
lemma block230 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 617673396283947 926510094425920 = true := tile_block230.h

set_option maxHeartbeats 6400000 in
def tile_block231 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1853020188851841 2779530283277761 = true) := ⟨by decide +kernel⟩
lemma block231 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1853020188851841 2779530283277761 = true := tile_block231.h

set_option maxHeartbeats 6400000 in
def tile_block232 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 5559060566555523 8338590849833284 = true) := ⟨by decide +kernel⟩
lemma block232 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 5559060566555523 8338590849833284 = true := tile_block232.h

set_option maxHeartbeats 6400000 in
def tile_block233 : Tile (slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 16677181699666569 25015772549499853 = true) := ⟨by decide +kernel⟩
lemma block233 : slots 25 33 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 16677181699666569 25015772549499853 = true := tile_block233.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 33 1 [(3,3,false),(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block35 ?_
  refine next_exp block76 ?_
  refine next_exp block108 ?_
  refine next_exp block138 ?_
  refine next_exp block167 ?_
  refine next_exp block188 ?_
  refine next_exp block199 ?_
  refine next_exp block210 ?_
  refine next_exp block211 ?_
  refine next_exp block212 ?_
  refine next_exp block213 ?_
  refine next_exp block214 ?_
  refine next_exp block215 ?_
  refine next_exp block216 ?_
  refine next_exp block217 ?_
  refine next_exp block218 ?_
  refine next_exp block219 ?_
  refine next_exp block220 ?_
  refine next_exp block221 ?_
  refine next_exp block222 ?_
  refine next_exp block223 ?_
  refine next_exp block224 ?_
  refine next_exp block225 ?_
  refine next_exp block226 ?_
  refine next_exp block227 ?_
  refine next_exp block228 ?_
  refine next_exp block229 ?_
  refine next_exp block230 ?_
  refine next_exp block231 ?_
  refine next_exp block232 ?_
  refine next_exp block233 ?_
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(13,1,false),(17,1,true),(19,1,false),(29,1,false),(31,1,false)] 33 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 33 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^1 * (19:ℕ)^t3 * (29:ℕ)^t4 * (31:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(33^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=31) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 31 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=17) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 33 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega))).mul_left (cp (p:=31) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 101922327) res3 (by decide : 0 < (101922327:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 31) dm4 res31 po4 (by decide +kernel) (t5-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 19 1 t3 le3,factor 29 1 t4 le4,factor 31 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 33) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part0

namespace Part1

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [37, 39, 51, 57, 87, 111, 117, 153, 171, 221, 247, 261, 323, 333, 351, 377, 459, 481, 493, 513, 551, 629, 663, 703, 741, 783, 969, 999, 1073, 1131, 1443, 1479, 1653, 1887, 1989, 2109, 2223, 2907, 3219, 3393, 4199, 4329, 4437, 4959, 5661, 5967, 6327, 6409, 6669, 7163, 8177, 8721, 9139, 9367, 9657, 10179, 11951, 12597, 12987, 13311, 13949, 14877, 16983, 18241, 18981, 19227, 20387, 21489, 24531, 27417, 28101, 28971, 35853, 37791, 41847, 54723, 57681, 61161, 64467, 73593, 82251, 84303, 107559, 113373, 121771, 125541, 155363, 164169, 173043, 183483, 193401, 220779, 237133, 246753, 252909, 265031, 322677, 346579, 365313, 376623, 466089, 492507, 550449, 711399, 795093, 1039737, 1095939, 1398267, 2134197, 2385279, 3119211, 3287817, 4194801, 4505527, 6402591, 7155837, 9357633, 13516581, 40549743]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 121649229 :=
  checked small middle 25 (121649229/2) 69 121649229 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 121649229 3 14 :=
  rep_checked 121649229 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 121649229 13 37 :=
  rep_checked 121649229 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 121649229 19 43 :=
  rep_checked 121649229 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 121649229 29 53 :=
  rep_checked 121649229 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 121649229 37 61 :=
  rep_checked 121649229 37 61 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 39, 3, 4, 42, 43, 44, 45, 9, 10, 48, 12, 13, 14, 52, 16, 17, 18, 19, 20, 21, 22, 23, 61, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block2 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 351 560 = true) := ⟨by decide +kernel⟩
lemma block2 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 351 560 = true := tile_block2.h

set_option maxHeartbeats 6400000 in
def tile_block3 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 4563 7320 = true) := ⟨by decide +kernel⟩
lemma block3 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 4563 7320 = true := tile_block3.h

set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 59319 95200 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 59319 95200 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 771147 1237640 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 771147 1237640 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 10024911 16089360 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 10024911 16089360 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 130323843 209161720 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 130323843 209161720 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1694209959 2719102400 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1694209959 2719102400 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 22024729467 35348331240 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 22024729467 35348331240 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 286321483071 459528306160 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 286321483071 459528306160 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3722179279923 5973867980120 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3722179279923 5973867980120 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 48388330638999 77660283741600 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 48388330638999 77660283741600 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 629048298306987 1009583688640840 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 629048298306987 1009583688640840 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 8177627877990831 13124587952330960 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 8177627877990831 13124587952330960 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 27 40 = true := by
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1053 1694 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1053 1694 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 13689 22143 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 13689 22143 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 177957 287980 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 177957 287980 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 2313441 3743861 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 2313441 3743861 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 30074733 48670314 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 30074733 48670314 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 390971529 632714203 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 390971529 632714203 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 5082629877 8225284760 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 5082629877 8225284760 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 66074188401 106928702001 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 66074188401 106928702001 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 858964449213 1390073126134 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 858964449213 1390073126134 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 11166537839769 18070950639863 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 11166537839769 18070950639863 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 145164991916997 234922358318340 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 145164991916997 234922358318340 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1887144894920961 3053990658138541 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1887144894920961 3053990658138541 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
lemma block15 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 81 121 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3159 5096 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3159 5096 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 41067 66612 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 41067 66612 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 533871 866320 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 533871 866320 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 6940323 11262524 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 6940323 11262524 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 90224199 146413176 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 90224199 146413176 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1172914587 1903371652 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1172914587 1903371652 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 15247889631 24743831840 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 15247889631 24743831840 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 198222565203 321669814284 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 198222565203 321669814284 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 2576893347639 4181707586056 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 2576893347639 4181707586056 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 33499613519307 54362198619092 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 33499613519307 54362198619092 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 435494975750991 706708582048560 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 435494975750991 706708582048560 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 5661434684762883 9187211566631644 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 5661434684762883 9187211566631644 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
lemma block28 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 9477 15302 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 9477 15302 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 123201 200019 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 123201 200019 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1601613 2601340 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1601613 2601340 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 20820969 33818513 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 20820969 33818513 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 270672597 439641762 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 270672597 439641762 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3518743761 5715343999 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3518743761 5715343999 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 45743668893 74299473080 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 45743668893 74299473080 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 594667695609 965893151133 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 594667695609 965893151133 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 7730680042917 12556610965822 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 7730680042917 12556610965822 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 100498840557921 163235942556779 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 100498840557921 163235942556779 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1306484927252973 2122067253239220 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1306484927252973 2122067253239220 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
lemma block41 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 729 1093 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 28431 45920 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 28431 45920 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 369603 600240 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 369603 600240 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 4804839 7806400 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 4804839 7806400 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 62462907 101486480 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 62462907 101486480 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 812017791 1319327520 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 812017791 1319327520 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 10556231283 17151261040 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 10556231283 17151261040 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 137231006679 222966396800 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 137231006679 222966396800 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1784003086827 2898563161680 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1784003086827 2898563161680 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 23192040128751 37681321105120 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 23192040128751 37681321105120 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 301496521673763 489857174369840 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 301496521673763 489857174369840 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3919454781758919 6368143266811200 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3919454781758919 6368143266811200 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
lemma block53 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 2187 3280 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 85293 137774 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 85293 137774 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1108809 1800903 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1108809 1800903 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 14414517 23421580 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 14414517 23421580 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 187388721 304490381 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 187388721 304490381 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 2436053373 3958384794 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 2436053373 3958384794 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 31668693849 51459012163 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 31668693849 51459012163 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 411693020037 668967167960 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 411693020037 668967167960 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 5352009260481 8696573193321 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 5352009260481 8696573193321 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 69576120386253 113055451523014 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 69576120386253 113055451523014 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 904489565021289 1469720869809023 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 904489565021289 1469720869809023 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 11758364345276757 19106371307527140 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 25 39 1 [(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 11758364345276757 19106371307527140 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
lemma block65 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 6561 9841 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 19683 29524 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 19683 29524 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 59049 88573 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 59049 88573 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
def tile_block79 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block79 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 177147 265720 = true := tile_block79.h

set_option maxHeartbeats 6400000 in
def tile_block80 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block80 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 531441 797161 = true := tile_block80.h

set_option maxHeartbeats 6400000 in
def tile_block81 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block81 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1594323 2391484 = true := tile_block81.h

set_option maxHeartbeats 6400000 in
def tile_block82 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block82 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 4782969 7174453 = true := tile_block82.h

set_option maxHeartbeats 6400000 in
def tile_block83 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block83 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 14348907 21523360 = true := tile_block83.h

set_option maxHeartbeats 6400000 in
def tile_block84 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block84 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 43046721 64570081 = true := tile_block84.h

set_option maxHeartbeats 6400000 in
def tile_block85 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block85 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 129140163 193710244 = true := tile_block85.h

set_option maxHeartbeats 6400000 in
def tile_block86 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block86 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 387420489 581130733 = true := tile_block86.h

set_option maxHeartbeats 6400000 in
def tile_block87 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block87 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1162261467 1743392200 = true := tile_block87.h

set_option maxHeartbeats 6400000 in
def tile_block88 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block88 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 3486784401 5230176601 = true := tile_block88.h

set_option maxHeartbeats 6400000 in
def tile_block89 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block89 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 10460353203 15690529804 = true := tile_block89.h

set_option maxHeartbeats 6400000 in
def tile_block90 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block90 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 31381059609 47071589413 = true := tile_block90.h

set_option maxHeartbeats 6400000 in
def tile_block91 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block91 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 94143178827 141214768240 = true := tile_block91.h

set_option maxHeartbeats 6400000 in
def tile_block92 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block92 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 282429536481 423644304721 = true := tile_block92.h

set_option maxHeartbeats 6400000 in
def tile_block93 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block93 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 847288609443 1270932914164 = true := tile_block93.h

set_option maxHeartbeats 6400000 in
def tile_block94 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block94 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 2541865828329 3812798742493 = true := tile_block94.h

set_option maxHeartbeats 6400000 in
def tile_block95 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block95 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 7625597484987 11438396227480 = true := tile_block95.h

set_option maxHeartbeats 6400000 in
def tile_block96 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block96 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 22876792454961 34315188682441 = true := tile_block96.h

set_option maxHeartbeats 6400000 in
def tile_block97 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block97 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 68630377364883 102945566047324 = true := tile_block97.h

set_option maxHeartbeats 6400000 in
def tile_block98 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block98 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 205891132094649 308836698141973 = true := tile_block98.h

set_option maxHeartbeats 6400000 in
def tile_block99 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 617673396283947 926510094425920 = true) := ⟨by decide +kernel⟩
lemma block99 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 617673396283947 926510094425920 = true := tile_block99.h

set_option maxHeartbeats 6400000 in
def tile_block100 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1853020188851841 2779530283277761 = true) := ⟨by decide +kernel⟩
lemma block100 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1853020188851841 2779530283277761 = true := tile_block100.h

set_option maxHeartbeats 6400000 in
def tile_block101 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 5559060566555523 8338590849833284 = true) := ⟨by decide +kernel⟩
lemma block101 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 5559060566555523 8338590849833284 = true := tile_block101.h

set_option maxHeartbeats 6400000 in
def tile_block102 : Tile (slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 16677181699666569 25015772549499853 = true) := ⟨by decide +kernel⟩
lemma block102 : slots 25 39 1 [(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 16677181699666569 25015772549499853 = true := tile_block102.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 39 1 [(3,3,false),(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block15 ?_
  refine next_exp block28 ?_
  refine next_exp block41 ?_
  refine next_exp block53 ?_
  refine next_exp block65 ?_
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
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(13,1,false),(17,1,true),(19,1,false),(29,1,false),(37,1,false)] 39 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^1 * (19:ℕ)^t3 * (29:ℕ)^t4 * (37:ℕ)^t5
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
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=37) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 37 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=17) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega))).mul_left (cp (p:=37) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 121649229) res3 (by decide : 0 < (121649229:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 37) dm4 res37 po4 (by decide +kernel) (t5-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 19 1 t3 le3,factor 29 1 t4 le4,factor 37 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 39) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part1

namespace Part2

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [39, 51, 57, 87, 117, 153, 171, 221, 247, 261, 323, 351, 377, 459, 493, 513, 551, 663, 741, 783, 969, 1131, 1479, 1653, 1989, 2223, 2907, 3393, 4199, 4437, 4959, 5967, 6409, 6669, 7163, 8721, 9367, 10179, 12597, 13311, 14877, 19227, 21489, 28101, 37791, 57681, 64467, 84303, 113373, 121771, 173043, 193401, 252909, 365313, 1095939]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 3287817 :=
  checked small middle 25 (3287817/2) 69 3287817 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 3287817 3 14 :=
  rep_checked 3287817 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 3287817 13 37 :=
  rep_checked 3287817 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 3287817 19 43 :=
  rep_checked 3287817 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 3287817 29 53 :=
  rep_checked 3287817 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block1 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 27 40 = true) := ⟨by decide +kernel⟩
lemma block1 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 27 40 = true := tile_block1.h

set_option maxHeartbeats 6400000 in
def tile_block3 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1053 1694 = true) := ⟨by decide +kernel⟩
lemma block3 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1053 1694 = true := tile_block3.h

set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 13689 22143 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 13689 22143 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 177957 287980 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 177957 287980 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 2313441 3743861 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 2313441 3743861 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 30074733 48670314 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 30074733 48670314 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 390971529 632714203 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 390971529 632714203 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 5082629877 8225284760 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 5082629877 8225284760 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 66074188401 106928702001 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 66074188401 106928702001 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 858964449213 1390073126134 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 858964449213 1390073126134 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 11166537839769 18070950639863 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 11166537839769 18070950639863 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 145164991916997 234922358318340 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 145164991916997 234922358318340 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 81 121 = true := by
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 3159 5096 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 3159 5096 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 41067 66612 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 41067 66612 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 533871 866320 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 533871 866320 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 6940323 11262524 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 6940323 11262524 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 90224199 146413176 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 90224199 146413176 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1172914587 1903371652 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1172914587 1903371652 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 15247889631 24743831840 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 15247889631 24743831840 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 198222565203 321669814284 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 198222565203 321669814284 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 2576893347639 4181707586056 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 2576893347639 4181707586056 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 33499613519307 54362198619092 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 33499613519307 54362198619092 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
lemma block14 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 243 364 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 9477 15302 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 9477 15302 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 123201 200019 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 123201 200019 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1601613 2601340 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1601613 2601340 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 20820969 33818513 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 20820969 33818513 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 270672597 439641762 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 270672597 439641762 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 3518743761 5715343999 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 3518743761 5715343999 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 45743668893 74299473080 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 45743668893 74299473080 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 594667695609 965893151133 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 594667695609 965893151133 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 7730680042917 12556610965822 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 7730680042917 12556610965822 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 100498840557921 163235942556779 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 100498840557921 163235942556779 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
lemma block25 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 729 1093 = true := by
  rw [slots]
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

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 28431 45920 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 28431 45920 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 369603 600240 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 369603 600240 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 4804839 7806400 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 4804839 7806400 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 62462907 101486480 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 62462907 101486480 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 812017791 1319327520 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 812017791 1319327520 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 10556231283 17151261040 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 10556231283 17151261040 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 137231006679 222966396800 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 137231006679 222966396800 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1784003086827 2898563161680 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1784003086827 2898563161680 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 23192040128751 37681321105120 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 23192040128751 37681321105120 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
lemma block36 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 2187 3280 = true := by
  rw [slots]
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 85293 137774 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 85293 137774 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1108809 1800903 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 1108809 1800903 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 14414517 23421580 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 14414517 23421580 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 187388721 304490381 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 187388721 304490381 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 2436053373 3958384794 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 2436053373 3958384794 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 31668693849 51459012163 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 31668693849 51459012163 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 411693020037 668967167960 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 411693020037 668967167960 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 5352009260481 8696573193321 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 5352009260481 8696573193321 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 69576120386253 113055451523014 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 25 43 2 [(17,1,true),(19,1,false),(29,1,false)] 69576120386253 113055451523014 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
lemma block46 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 6561 9841 = true := by
  rw [slots]
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 19683 29524 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 19683 29524 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 59049 88573 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 59049 88573 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 177147 265720 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 531441 797161 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 1594323 2391484 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 4782969 7174453 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 14348907 21523360 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 43046721 64570081 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 129140163 193710244 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 387420489 581130733 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 1162261467 1743392200 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 3486784401 5230176601 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 10460353203 15690529804 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 31381059609 47071589413 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 94143178827 141214768240 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 282429536481 423644304721 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 847288609443 1270932914164 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 2541865828329 3812798742493 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 7625597484987 11438396227480 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 22876792454961 34315188682441 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 68630377364883 102945566047324 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 25 43 2 [(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 205891132094649 308836698141973 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 43 2 [(3,3,false),(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block2 ?_
  refine next_exp block14 ?_
  refine next_exp block25 ?_
  refine next_exp block36 ?_
  refine next_exp block46 ?_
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
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(13,1,false),(17,1,true),(19,1,false),(29,1,false)] 43 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^1 * (19:ℕ)^t3 * (29:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(43^4) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) 1 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 3287817) res3 (by decide : 0 < (3287817:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 19 1 t3 le3,factor 29 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=2) (by decide : 20 ≤ 43) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part2

namespace Part3

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [31, 37, 39, 51, 57, 87, 93, 111, 117, 153, 171, 221, 247, 261, 279, 289, 323, 333, 351, 377, 403, 459, 481, 493, 513, 527, 551, 589, 629, 663, 703, 741, 783, 837, 867, 899, 969, 999, 1073, 1131, 1147, 1209, 1443, 1479, 1581, 1653, 1767, 1887, 1989, 2109, 2223, 2601, 2697, 2907, 3219, 3393, 3441, 3627, 3757, 4199, 4329, 4437, 4743, 4959, 5301, 5491, 5661, 5967, 6327, 6409, 6669, 6851, 7163, 7657, 7803, 8091, 8177, 8381, 8721, 8959, 9139, 9367, 9657, 10013, 10179, 10323, 10693, 10881, 11271, 11687, 11951, 12597, 12987, 13311, 13949, 14229, 14877, 14911, 15283, 15903, 16473, 16983, 17081, 18241, 18981, 19227, 19499, 20387, 20553, 21489, 21793, 22971, 24273, 24531, 25143, 26877, 27417, 28101, 28971, 30039, 30969, 32079, 33263, 33813, 35061, 35853, 37791, 41847, 44733, 45849, 49419, 51243, 54723, 57681, 58497, 61161, 61659, 64467, 65379, 68913, 71383, 73593, 75429, 80631, 82251, 84303, 90117, 96237, 99789, 101439, 105183, 107559, 108953, 113373, 116467, 121771, 125541, 130169, 134199, 137547, 139009, 148257, 153729, 155363, 159239, 164169, 170221, 173043, 175491, 183483, 184977, 193401, 196137, 198679, 203167, 206739, 214149, 220779, 222053, 226287, 237133, 241893, 246753, 252909, 253487, 259811, 265031, 270351, 283309, 288711, 290377, 299367, 310097, 315549, 322677, 326859, 331483, 346579, 349401, 365313, 370481, 376623, 390507, 402597, 412641, 417027, 432419, 461187, 466089, 477717, 492507, 510663, 526473, 550449, 565471, 588411, 596037, 609501, 631997, 642447, 666159, 711399, 760461, 779433, 795093, 849927, 871131, 898101, 930291, 980577, 994449, 1039737, 1048203, 1095939, 1111443, 1171521, 1251081, 1297257, 1398267, 1433151, 1531989, 1696413, 1788111, 1828503, 1895991, 1927341, 1998477, 2070107, 2134197, 2212873, 2281383, 2338299, 2385279, 2549781, 2613393, 2641171, 2790873, 2941731, 2983347, 3119211, 3144609, 3287817, 3334329, 3377543, 3514563, 3753243, 3774901, 3891771, 4031261, 4194801, 4299453, 4309279, 4505527, 4595967, 4816253, 4936409, 5089239, 5364333, 5485509, 5687973, 5891843, 5995431, 6210321, 6298177, 6402591, 6638619, 6844149, 7014897, 7155837, 7351123, 7649343, 7840179, 7923513, 8215961, 8372619, 8950041, 9357633, 9613007, 10002987, 10132629, 10743949, 11324703, 11675313, 12093783, 12927837, 13516581, 14448759, 14809227, 15267717, 17063919, 17675529, 18630963, 18894531, 19915857, 22053369, 23770539, 24647883, 28839021, 30397887, 32231847, 33974109, 36281349, 38783511, 40549743, 43346277, 44427681, 53026587, 55892889, 56683593, 59747571, 64173317, 66160107, 71311617, 73943649, 76593959, 81876301, 86517063, 91193661, 96695541, 101922327, 108844047, 116350533, 121649229, 124969091, 130038831, 133283043, 139671337, 159079761, 170050779, 182647133, 192519951, 198480321, 221830947, 229781877, 245628903, 259551189, 290086623, 374907273, 419014011, 547941399, 577559853, 689345631, 736886709, 1124721819, 1257042033, 1643824197, 1732679559, 2068036893, 2210660127, 2374412729, 3374165457, 3771126099, 4931472591, 7123238187, 21369714561]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 64109143683 :=
  checked small middle 25 (64109143683/2) 69 64109143683 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 64109143683 3 14 :=
  rep_checked 64109143683 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 64109143683 13 37 :=
  rep_checked 64109143683 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 64109143683 19 43 :=
  rep_checked 64109143683 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 64109143683 29 53 :=
  rep_checked 64109143683 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 64109143683 31 69 :=
  rep_checked 64109143683 31 69 [1, 3, 9, 13, 17, 19, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 69, 39, 9, 10, 42, 12, 13, 14, 46, 16, 17, 18, 19, 20, 21, 22, 23, 55, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 64109143683 37 61 :=
  rep_checked 64109143683 37 61 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 39, 3, 4, 42, 43, 44, 45, 9, 10, 48, 12, 13, 14, 52, 16, 17, 18, 19, 20, 21, 22, 23, 61, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block1 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 27 40 = true) := ⟨by decide +kernel⟩
lemma block1 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 27 40 = true := tile_block1.h

set_option maxHeartbeats 6400000 in
def tile_block2 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 81 121 = true) := ⟨by decide +kernel⟩
lemma block2 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 81 121 = true := tile_block2.h

set_option maxHeartbeats 6400000 in
def tile_block3 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 243 364 = true) := ⟨by decide +kernel⟩
lemma block3 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 243 364 = true := tile_block3.h

set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 729 1093 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 729 1093 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 2187 3280 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 2187 3280 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 6561 9841 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 6561 9841 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 19683 29524 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 19683 29524 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 59049 88573 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 59049 88573 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 177147 265720 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 531441 797161 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1594323 2391484 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 4782969 7174453 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 14348907 21523360 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 43046721 64570081 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 129140163 193710244 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 387420489 581130733 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1162261467 1743392200 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 3486784401 5230176601 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 10460353203 15690529804 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 31381059609 47071589413 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 94143178827 141214768240 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 282429536481 423644304721 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 847288609443 1270932914164 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 2541865828329 3812798742493 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 7625597484987 11438396227480 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 22876792454961 34315188682441 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 68630377364883 102945566047324 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 205891132094649 308836698141973 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 617673396283947 926510094425920 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 617673396283947 926510094425920 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1853020188851841 2779530283277761 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1853020188851841 2779530283277761 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 5559060566555523 8338590849833284 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 5559060566555523 8338590849833284 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 16677181699666569 25015772549499853 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 16677181699666569 25015772549499853 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 50031545098999707 75047317648499560 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 50031545098999707 75047317648499560 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 150094635296999121 225141952945498681 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 150094635296999121 225141952945498681 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 450283905890997363 675425858836496044 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 25 39 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 450283905890997363 675425858836496044 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 39 0 [(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 1 1 = true := by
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
lemma result : Close [(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(37,1,false)] 39 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, ⟨_, t6, _, ⟨_, rfl, le6, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^2 * (19:ℕ)^t3 * (29:ℕ)^t4 * (31:ℕ)^t5 * (37:ℕ)^t6
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b7 : X*(39^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b7
  have b6 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t6 by positivity))).trans_lt b7
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=2) (e:=2) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=31) (r:=1) (by decide) tab5 le5 (by simp) b6
  have tab7 := pick_slot (p:=37) (r:=1) (by decide) tab6 le6 (by simp) b7
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 2
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 31 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp5 (by decide) (by decide))) su5 t5
  have hp6 : Nat.Prime 37 := by norm_num
  have su7 := sigma_mul hp6 (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp6 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp6 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp6 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp6 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp6 (by decide) (by decide))).mul_left (cp (p:=31) t5 hp6 (by decide) (by decide))) su6 t6
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact ((((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) 2 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega))).mul_left (cp (p:=31) t5 hx (by decide) (by omega))).mul_left (cp (p:=37) t6 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 64109143683) res3 (by decide : 0 < (64109143683:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 31) dm4 res31 po4 (by decide +kernel) (t5-1)
  obtain ⟨den6,dm6,po6⟩ := lift_dense den5 (by decide : 1 < 37) dm5 res37 po5 (by decide +kernel) (t6-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 19 1 t3 le3,factor 29 1 t4 le4,factor 31 1 t5 le5,factor 37 1 t6 le6]
    convert den6 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 39) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su7 full tab7 hn hw hd

end Part3

namespace Part4

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [31, 39, 41, 51, 57, 87, 93, 117, 123, 153, 171, 221, 247, 261, 279, 289, 323, 351, 369, 377, 403, 459, 493, 513, 527, 533, 551, 589, 663, 697, 741, 779, 783, 837, 867, 899, 969, 1107, 1131, 1189, 1209, 1271, 1479, 1581, 1599, 1653, 1767, 1989, 2091, 2223, 2337, 2601, 2697, 2907, 3393, 3567, 3627, 3757, 3813, 4199, 4437, 4743, 4797, 4959, 5301, 5491, 5967, 6273, 6409, 6669, 6851, 7011, 7163, 7657, 7803, 8091, 8381, 8721, 8959, 9061, 9367, 10013, 10127, 10179, 10701, 10881, 11271, 11439, 11687, 11849, 12597, 13243, 13311, 14229, 14391, 14877, 15283, 15457, 15903, 16473, 16523, 17081, 18819, 19227, 20213, 20553, 21033, 21489, 21607, 22591, 22971, 24149, 24273, 25143, 26877, 27183, 28101, 30039, 30381, 32103, 33813, 34317, 35061, 35547, 36859, 37791, 39729, 45849, 46371, 49419, 49569, 51243, 57681, 60639, 61659, 64467, 64821, 67773, 68913, 71383, 72447, 75429, 80631, 81549, 84303, 90117, 91143, 101439, 105183, 106641, 108953, 110577, 113373, 116467, 119187, 121771, 130169, 137547, 139113, 148257, 148707, 153729, 154037, 159239, 170221, 172159, 173043, 181917, 184977, 193401, 194463, 198679, 203319, 206739, 214149, 217341, 222053, 225131, 226287, 241893, 244647, 252909, 259811, 262769, 270351, 273429, 280891, 290377, 293683, 313937, 315549, 319923, 326859, 331731, 343621, 349401, 357561, 365313, 367319, 384047, 390507, 410533, 412641, 417339, 446121, 461187, 462111, 477717, 479167, 510663, 516477, 545751, 583389, 596037, 609957, 626603, 642447, 652023, 666159, 675393, 700321, 779433, 788307, 842673, 871131, 881049, 941811, 980577, 995193, 1030863, 1048203, 1095939, 1101957, 1152141, 1171521, 1231599, 1386333, 1433151, 1437501, 1531989, 1549431, 1788111, 1879809, 1927341, 1998477, 2026179, 2070107, 2100963, 2212873, 2338299, 2364921, 2528019, 2613393, 2643147, 2825433, 2926703, 2941731, 3092589, 3144609, 3287817, 3305871, 3377543, 3456423, 3514563, 3694797, 3774901, 4158999, 4299453, 4312503, 4467073, 4595967, 4648293, 4775147, 4936409, 4992611, 5336929, 5364333, 5639427, 5995431, 6078537, 6210321, 6302889, 6528799, 6638619, 6979061, 7014897, 7094763, 7584057, 7840179, 7929441, 8145839, 8476299, 8780109, 9104173, 9277767, 9917613, 10132629, 10369269, 10652251, 11084391, 11324703, 11905457, 12937509, 13401219, 14325441, 14809227, 14977833, 16010787, 16918281, 18630963, 18908667, 19586397, 19915857, 20937183, 24437517, 26340327, 27312519, 30397887, 31956753, 33974109, 35716371, 40203657, 42976323, 44427681, 44933499, 48032361, 55892889, 58759191, 59747571, 62811549, 64173317, 73312551, 79020981, 81937557, 84874387, 90727793, 91193661, 95870259, 101922327, 107149113, 120610971, 128928969, 133283043, 134800497, 138479263, 144097083, 154770941, 176277573, 188434647, 192519951, 202392769, 219937653, 245812671, 254623161, 272183379, 287610777, 321447339, 415437789, 464312823, 577559853, 607178307, 763869483, 816550137, 1246313367, 1392938469, 1732679559, 1821534921, 2291608449, 2449650411, 2631105997, 3738940101, 4178815407, 5464604763, 7893317991, 23679953973]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 71039861919 :=
  checked small middle 25 (71039861919/2) 69 71039861919 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 71039861919 3 14 :=
  rep_checked 71039861919 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 71039861919 13 37 :=
  rep_checked 71039861919 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 71039861919 19 43 :=
  rep_checked 71039861919 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 71039861919 29 53 :=
  rep_checked 71039861919 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 71039861919 31 69 :=
  rep_checked 71039861919 31 69 [1, 3, 9, 13, 17, 19, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 69, 39, 9, 10, 42, 12, 13, 14, 46, 16, 17, 18, 19, 20, 21, 22, 23, 55, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 71039861919 41 79 :=
  rep_checked 71039861919 41 79 [1, 3, 9, 13, 17, 19, 27, 29] (fun i => ([0, 1, 43, 3, 4, 46, 47, 48, 49, 9, 10, 52, 12, 13, 14, 56, 16, 17, 18, 19, 20, 21, 22, 23, 65, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 79, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block1 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 27 40 = true) := ⟨by decide +kernel⟩
lemma block1 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 27 40 = true := tile_block1.h

set_option maxHeartbeats 6400000 in
def tile_block2 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 81 121 = true) := ⟨by decide +kernel⟩
lemma block2 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 81 121 = true := tile_block2.h

set_option maxHeartbeats 6400000 in
def tile_block3 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 243 364 = true) := ⟨by decide +kernel⟩
lemma block3 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 243 364 = true := tile_block3.h

set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 729 1093 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 729 1093 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 2187 3280 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 2187 3280 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 6561 9841 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 6561 9841 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 19683 29524 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 19683 29524 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 59049 88573 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 59049 88573 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 177147 265720 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 531441 797161 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1594323 2391484 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 4782969 7174453 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 14348907 21523360 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 43046721 64570081 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 129140163 193710244 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 387420489 581130733 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1162261467 1743392200 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 3486784401 5230176601 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 10460353203 15690529804 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 31381059609 47071589413 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 94143178827 141214768240 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 282429536481 423644304721 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 847288609443 1270932914164 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 2541865828329 3812798742493 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 7625597484987 11438396227480 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 22876792454961 34315188682441 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 68630377364883 102945566047324 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 205891132094649 308836698141973 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 617673396283947 926510094425920 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 617673396283947 926510094425920 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1853020188851841 2779530283277761 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1853020188851841 2779530283277761 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 5559060566555523 8338590849833284 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 5559060566555523 8338590849833284 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 16677181699666569 25015772549499853 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 16677181699666569 25015772549499853 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 50031545098999707 75047317648499560 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 50031545098999707 75047317648499560 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 150094635296999121 225141952945498681 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 150094635296999121 225141952945498681 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 450283905890997363 675425858836496044 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 25 43 0 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 450283905890997363 675425858836496044 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 43 0 [(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 1 1 = true := by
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
lemma result : Close [(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false),(41,1,false)] 43 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, ⟨_, t6, _, ⟨_, rfl, le6, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^2 * (19:ℕ)^t3 * (29:ℕ)^t4 * (31:ℕ)^t5 * (41:ℕ)^t6
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b7 : X*(43^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b7
  have b6 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (41:ℕ)^t6 by positivity))).trans_lt b7
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=2) (e:=2) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=31) (r:=1) (by decide) tab5 le5 (by simp) b6
  have tab7 := pick_slot (p:=41) (r:=1) (by decide) tab6 le6 (by simp) b7
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 2
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 31 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp5 (by decide) (by decide))) su5 t5
  have hp6 : Nat.Prime 41 := by norm_num
  have su7 := sigma_mul hp6 (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp6 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp6 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp6 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp6 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp6 (by decide) (by decide))).mul_left (cp (p:=31) t5 hp6 (by decide) (by decide))) su6 t6
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact ((((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) 2 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega))).mul_left (cp (p:=31) t5 hx (by decide) (by omega))).mul_left (cp (p:=41) t6 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 71039861919) res3 (by decide : 0 < (71039861919:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 31) dm4 res31 po4 (by decide +kernel) (t5-1)
  obtain ⟨den6,dm6,po6⟩ := lift_dense den5 (by decide : 1 < 41) dm5 res41 po5 (by decide +kernel) (t6-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 19 1 t3 le3,factor 29 1 t4 le4,factor 31 1 t5 le5,factor 41 1 t6 le6]
    convert den6 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 43) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su7 full tab7 hn hw hd

end Part4

namespace Part5

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [37, 39, 51, 57, 87, 111, 117, 153, 171, 221, 247, 261, 289, 323, 333, 351, 377, 459, 481, 493, 513, 551, 629, 663, 703, 741, 783, 867, 969, 999, 1073, 1131, 1443, 1479, 1653, 1887, 1989, 2109, 2223, 2601, 2907, 3219, 3393, 3757, 4199, 4329, 4437, 4959, 5491, 5661, 5967, 6327, 6409, 6669, 7163, 7803, 8177, 8381, 8721, 9139, 9367, 9657, 10179, 10693, 11271, 11951, 12597, 12987, 13311, 13949, 14877, 16473, 16983, 18241, 18981, 19227, 20387, 21489, 24531, 25143, 27417, 28101, 28971, 32079, 33813, 35853, 37791, 41847, 49419, 54723, 57681, 61161, 64467, 71383, 73593, 75429, 82251, 84303, 96237, 101439, 107559, 108953, 113373, 121771, 125541, 139009, 148257, 155363, 159239, 164169, 173043, 183483, 193401, 203167, 214149, 220779, 226287, 237133, 246753, 252909, 265031, 288711, 310097, 322677, 326859, 346579, 365313, 376623, 417027, 466089, 477717, 492507, 550449, 609501, 642447, 711399, 795093, 930291, 980577, 1039737, 1095939, 1251081, 1398267, 1433151, 1828503, 1927341, 2070107, 2134197, 2385279, 2641171, 2790873, 2941731, 3119211, 3287817, 3753243, 4031261, 4194801, 4299453, 4505527, 5485509, 5891843, 6210321, 6402591, 7155837, 7923513, 8372619, 9357633, 12093783, 13516581, 17675529, 18630963, 23770539, 36281349, 40549743, 53026587, 55892889, 71311617, 76593959, 108844047, 121649229, 159079761, 229781877, 689345631]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 2068036893 :=
  checked small middle 25 (2068036893/2) 69 2068036893 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 2068036893 3 14 :=
  rep_checked 2068036893 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 2068036893 13 37 :=
  rep_checked 2068036893 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 2068036893 19 43 :=
  rep_checked 2068036893 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 2068036893 29 53 :=
  rep_checked 2068036893 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 2068036893 37 61 :=
  rep_checked 2068036893 37 61 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 39, 3, 4, 42, 43, 44, 45, 9, 10, 48, 12, 13, 14, 52, 16, 17, 18, 19, 20, 21, 22, 23, 61, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block2 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 351 560 = true) := ⟨by decide +kernel⟩
lemma block2 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 351 560 = true := tile_block2.h

set_option maxHeartbeats 6400000 in
def tile_block3 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 4563 7320 = true) := ⟨by decide +kernel⟩
lemma block3 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 4563 7320 = true := tile_block3.h

set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 59319 95200 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 59319 95200 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 771147 1237640 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 771147 1237640 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 10024911 16089360 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 10024911 16089360 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 130323843 209161720 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 130323843 209161720 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1694209959 2719102400 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1694209959 2719102400 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 22024729467 35348331240 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 22024729467 35348331240 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 286321483071 459528306160 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 286321483071 459528306160 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 3722179279923 5973867980120 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 3722179279923 5973867980120 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 48388330638999 77660283741600 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 48388330638999 77660283741600 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 629048298306987 1009583688640840 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 629048298306987 1009583688640840 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 8177627877990831 13124587952330960 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 8177627877990831 13124587952330960 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 27 40 = true := by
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1053 1694 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1053 1694 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 13689 22143 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 13689 22143 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 177957 287980 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 177957 287980 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 2313441 3743861 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 2313441 3743861 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 30074733 48670314 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 30074733 48670314 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 390971529 632714203 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 390971529 632714203 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 5082629877 8225284760 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 5082629877 8225284760 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 66074188401 106928702001 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 66074188401 106928702001 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 858964449213 1390073126134 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 858964449213 1390073126134 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 11166537839769 18070950639863 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 11166537839769 18070950639863 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 145164991916997 234922358318340 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 145164991916997 234922358318340 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1887144894920961 3053990658138541 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1887144894920961 3053990658138541 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
lemma block15 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 81 121 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 3159 5096 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 3159 5096 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 41067 66612 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 41067 66612 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 533871 866320 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 533871 866320 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 6940323 11262524 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 6940323 11262524 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 90224199 146413176 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 90224199 146413176 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1172914587 1903371652 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1172914587 1903371652 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 15247889631 24743831840 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 15247889631 24743831840 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 198222565203 321669814284 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 198222565203 321669814284 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 2576893347639 4181707586056 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 2576893347639 4181707586056 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 33499613519307 54362198619092 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 33499613519307 54362198619092 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 435494975750991 706708582048560 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 435494975750991 706708582048560 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 5661434684762883 9187211566631644 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 5661434684762883 9187211566631644 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
lemma block28 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 9477 15302 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 9477 15302 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 123201 200019 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 123201 200019 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1601613 2601340 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1601613 2601340 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 20820969 33818513 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 20820969 33818513 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 270672597 439641762 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 270672597 439641762 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 3518743761 5715343999 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 3518743761 5715343999 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 45743668893 74299473080 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 45743668893 74299473080 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 594667695609 965893151133 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 594667695609 965893151133 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 7730680042917 12556610965822 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 7730680042917 12556610965822 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 100498840557921 163235942556779 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 100498840557921 163235942556779 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1306484927252973 2122067253239220 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 25 39 1 [(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1306484927252973 2122067253239220 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
lemma block41 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 729 1093 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 2187 3280 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 2187 3280 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 6561 9841 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 6561 9841 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 19683 29524 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 19683 29524 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 59049 88573 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 59049 88573 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 177147 265720 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 531441 797161 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1594323 2391484 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 4782969 7174453 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 14348907 21523360 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 43046721 64570081 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 129140163 193710244 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 387420489 581130733 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1162261467 1743392200 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 3486784401 5230176601 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 10460353203 15690529804 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 31381059609 47071589413 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 94143178827 141214768240 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 282429536481 423644304721 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 847288609443 1270932914164 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 2541865828329 3812798742493 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 7625597484987 11438396227480 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 22876792454961 34315188682441 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 68630377364883 102945566047324 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 205891132094649 308836698141973 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 617673396283947 926510094425920 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 617673396283947 926510094425920 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1853020188851841 2779530283277761 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1853020188851841 2779530283277761 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
def tile_block79 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 5559060566555523 8338590849833284 = true) := ⟨by decide +kernel⟩
lemma block79 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 5559060566555523 8338590849833284 = true := tile_block79.h

set_option maxHeartbeats 6400000 in
def tile_block80 : Tile (slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 16677181699666569 25015772549499853 = true) := ⟨by decide +kernel⟩
lemma block80 : slots 25 39 1 [(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 16677181699666569 25015772549499853 = true := tile_block80.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 39 1 [(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block15 ?_
  refine next_exp block28 ?_
  refine next_exp block41 ?_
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
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false),(37,1,false)] 39 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^2 * (19:ℕ)^t3 * (29:ℕ)^t4 * (37:ℕ)^t5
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
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=2) (e:=2) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=37) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 2
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 37 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) 2 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega))).mul_left (cp (p:=37) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 2068036893) res3 (by decide : 0 < (2068036893:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 37) dm4 res37 po4 (by decide +kernel) (t5-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 19 1 t3 le3,factor 29 1 t4 le4,factor 37 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 39) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part5

namespace Part6

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [39, 51, 57, 87, 117, 153, 171, 221, 247, 261, 289, 323, 351, 377, 459, 493, 513, 551, 663, 741, 783, 867, 969, 1131, 1479, 1653, 1989, 2223, 2601, 2907, 3393, 3757, 4199, 4437, 4959, 5491, 5967, 6409, 6669, 7163, 7803, 8381, 8721, 9367, 10179, 11271, 12597, 13311, 14877, 16473, 19227, 21489, 25143, 28101, 33813, 37791, 49419, 57681, 64467, 71383, 75429, 84303, 101439, 108953, 113373, 121771, 148257, 159239, 173043, 193401, 214149, 226287, 252909, 326859, 365313, 477717, 642447, 980577, 1095939, 1433151, 1927341, 2070107, 2941731, 3287817, 4299453, 6210321, 18630963]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 55892889 :=
  checked small middle 25 (55892889/2) 69 55892889 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 55892889 3 14 :=
  rep_checked 55892889 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 55892889 13 37 :=
  rep_checked 55892889 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 55892889 19 43 :=
  rep_checked 55892889 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 55892889 29 53 :=
  rep_checked 55892889 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block1 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 27 40 = true) := ⟨by decide +kernel⟩
lemma block1 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 27 40 = true := tile_block1.h

set_option maxHeartbeats 6400000 in
def tile_block3 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 1053 1694 = true) := ⟨by decide +kernel⟩
lemma block3 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 1053 1694 = true := tile_block3.h

set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 13689 22143 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 13689 22143 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 177957 287980 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 177957 287980 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 2313441 3743861 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 2313441 3743861 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 30074733 48670314 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 30074733 48670314 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 390971529 632714203 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 390971529 632714203 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 5082629877 8225284760 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 5082629877 8225284760 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 66074188401 106928702001 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 66074188401 106928702001 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 858964449213 1390073126134 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 858964449213 1390073126134 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 11166537839769 18070950639863 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 11166537839769 18070950639863 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 145164991916997 234922358318340 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 145164991916997 234922358318340 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 81 121 = true := by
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 3159 5096 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 3159 5096 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 41067 66612 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 41067 66612 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 533871 866320 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 533871 866320 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 6940323 11262524 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 6940323 11262524 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 90224199 146413176 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 90224199 146413176 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 1172914587 1903371652 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 1172914587 1903371652 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 15247889631 24743831840 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 15247889631 24743831840 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 198222565203 321669814284 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 198222565203 321669814284 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 2576893347639 4181707586056 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 2576893347639 4181707586056 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 33499613519307 54362198619092 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 33499613519307 54362198619092 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
lemma block14 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 243 364 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 9477 15302 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 9477 15302 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 123201 200019 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 123201 200019 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 1601613 2601340 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 1601613 2601340 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 20820969 33818513 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 20820969 33818513 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 270672597 439641762 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 270672597 439641762 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 3518743761 5715343999 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 3518743761 5715343999 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 45743668893 74299473080 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 45743668893 74299473080 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 594667695609 965893151133 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 594667695609 965893151133 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 7730680042917 12556610965822 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 7730680042917 12556610965822 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 100498840557921 163235942556779 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 25 43 2 [(17,2,true),(19,1,false),(29,1,false)] 100498840557921 163235942556779 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
lemma block25 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 729 1093 = true := by
  rw [slots]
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

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 2187 3280 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 2187 3280 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 6561 9841 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 6561 9841 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 19683 29524 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 19683 29524 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 59049 88573 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 59049 88573 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 177147 265720 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 531441 797161 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 1594323 2391484 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 4782969 7174453 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 14348907 21523360 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 43046721 64570081 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 129140163 193710244 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 387420489 581130733 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 1162261467 1743392200 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 3486784401 5230176601 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 10460353203 15690529804 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 31381059609 47071589413 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 94143178827 141214768240 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 282429536481 423644304721 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 847288609443 1270932914164 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 2541865828329 3812798742493 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 7625597484987 11438396227480 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 22876792454961 34315188682441 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 68630377364883 102945566047324 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 25 43 2 [(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 205891132094649 308836698141973 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 43 2 [(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block2 ?_
  refine next_exp block14 ?_
  refine next_exp block25 ?_
  refine next_exp block36 ?_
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
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false)] 43 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^2 * (19:ℕ)^t3 * (29:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(43^4) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=2) (e:=2) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 2
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) 2 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 55892889) res3 (by decide : 0 < (55892889:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 19 1 t3 le3,factor 29 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=2) (by decide : 20 ≤ 43) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part6

namespace Part7

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [31, 39, 51, 57, 87, 93, 117, 153, 171, 221, 247, 261, 279, 289, 323, 351, 377, 403, 459, 493, 513, 527, 551, 589, 663, 741, 783, 837, 867, 899, 969, 1131, 1209, 1479, 1581, 1653, 1767, 1989, 2223, 2601, 2697, 2907, 3393, 3627, 3757, 4199, 4437, 4743, 4913, 4959, 5301, 5491, 5967, 6409, 6669, 6851, 7163, 7657, 7803, 8091, 8381, 8721, 8959, 9367, 10013, 10179, 10881, 11271, 11687, 12597, 13311, 14229, 14739, 14877, 15283, 15903, 16473, 17081, 19227, 20553, 21489, 22971, 24273, 25143, 26877, 28101, 30039, 33813, 35061, 37791, 44217, 45849, 49419, 51243, 57681, 61659, 63869, 64467, 68913, 71383, 75429, 80631, 84303, 90117, 93347, 101439, 105183, 108953, 113373, 116467, 121771, 130169, 132651, 137547, 142477, 148257, 152303, 153729, 159239, 170221, 173043, 184977, 191607, 193401, 198679, 206739, 214149, 222053, 226287, 241893, 252909, 259811, 270351, 280041, 290377, 315549, 326859, 349401, 365313, 390507, 412641, 427431, 456909, 461187, 477717, 510663, 574821, 596037, 642447, 666159, 779433, 840123, 871131, 980577, 1048203, 1095939, 1171521, 1213511, 1282293, 1370727, 1433151, 1531989, 1724463, 1788111, 1852201, 1927341, 1979939, 1998477, 2070107, 2212873, 2338299, 2520369, 2613393, 2707063, 2893757, 2941731, 3144609, 3287817, 3377543, 3514563, 3640533, 3774901, 3846879, 4112181, 4299453, 4416787, 4595967, 4936409, 5364333, 5556603, 5939817, 5995431, 6210321, 6638619, 7014897, 7840179, 8121189, 8681271, 10132629, 10921599, 11324703, 13250361, 14809227, 16669809, 17819451, 18630963, 19915857, 24363567, 26043813, 30397887, 32764797, 33974109, 35191819, 37618841, 39751083, 44427681, 50009427, 53458353, 55892889, 57418231, 59747571, 64173317, 73090701, 78131439, 83918953, 91193661, 101922327, 105575457, 112856523, 119253249, 133283043, 172254693, 192519951, 251756859, 316726371, 338569569, 516764079, 577559853, 755270577, 950179113, 1015708707, 1090946389, 1550292237, 1732679559, 2265811731, 3272839167, 9818517501]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 29455552503 :=
  checked small middle 25 (29455552503/2) 69 29455552503 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 29455552503 3 14 :=
  rep_checked 29455552503 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 29455552503 13 37 :=
  rep_checked 29455552503 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res17 : Rep 29455552503 17 41 :=
  rep_checked 29455552503 17 41 [1, 3, 9, 13, 19] (fun i => ([0, 1, 19, 3, 4, 22, 23, 41, 25, 9, 10, 28, 12, 13, 14, 32, 16] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 29455552503 19 43 :=
  rep_checked 29455552503 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 29455552503 29 53 :=
  rep_checked 29455552503 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 29455552503 31 69 :=
  rep_checked 29455552503 31 69 [1, 3, 9, 13, 17, 19, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 69, 39, 9, 10, 42, 12, 13, 14, 46, 16, 17, 18, 19, 20, 21, 22, 23, 55, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block2 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 351 560 = true) := ⟨by decide +kernel⟩
lemma block2 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 351 560 = true := tile_block2.h

set_option maxHeartbeats 6400000 in
def tile_block3 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 4563 7320 = true) := ⟨by decide +kernel⟩
lemma block3 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 4563 7320 = true := tile_block3.h

set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 59319 95200 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 59319 95200 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 771147 1237640 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 771147 1237640 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 10024911 16089360 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 10024911 16089360 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 130323843 209161720 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 130323843 209161720 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1694209959 2719102400 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1694209959 2719102400 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 22024729467 35348331240 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 22024729467 35348331240 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 286321483071 459528306160 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 286321483071 459528306160 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 3722179279923 5973867980120 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 3722179279923 5973867980120 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 48388330638999 77660283741600 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 48388330638999 77660283741600 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 629048298306987 1009583688640840 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 629048298306987 1009583688640840 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 8177627877990831 13124587952330960 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 8177627877990831 13124587952330960 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 27 40 = true := by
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 5173389 8842680 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 5173389 8842680 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 87947613 150327254 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 87947613 150327254 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 1495109421 2555565012 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 1495109421 2555565012 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 25416860157 43444606898 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 25416860157 43444606898 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 432086622669 738558318960 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 432086622669 738558318960 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 7345472585373 12555491424014 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 7345472585373 12555491424014 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 124873033951341 213443354209932 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 124873033951341 213443354209932 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 2122841577172797 3628537021570538 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 2122841577172797 3628537021570538 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
lemma block16 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1053 1694 = true := by
  rw [slots]
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 13689 22143 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 13689 22143 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 177957 287980 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 177957 287980 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 2313441 3743861 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 2313441 3743861 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 30074733 48670314 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 30074733 48670314 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 390971529 632714203 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 390971529 632714203 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 5082629877 8225284760 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 5082629877 8225284760 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 66074188401 106928702001 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 66074188401 106928702001 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 858964449213 1390073126134 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 858964449213 1390073126134 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 11166537839769 18070950639863 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 11166537839769 18070950639863 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 145164991916997 234922358318340 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 145164991916997 234922358318340 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1887144894920961 3053990658138541 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1887144894920961 3053990658138541 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 24532883633972493 39701878555801154 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 24532883633972493 39701878555801154 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
lemma block15 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block16 ?_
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
def tile_block39 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 15520167 26601120 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 15520167 26601120 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 263842839 452224136 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 263842839 452224136 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 4485328263 7687815408 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 4485328263 7687815408 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 76250580471 130692867032 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 76250580471 130692867032 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 1296259868007 2221778744640 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 1296259868007 2221778744640 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 22036417756119 37770238663976 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 22036417756119 37770238663976 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 374619101854023 642094057292688 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 374619101854023 642094057292688 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 6368524731518391 10915598973980792 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 25 33 1 [(19,1,false),(29,1,false),(31,1,false)] 6368524731518391 10915598973980792 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
lemma block38 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 3159 5096 = true := by
  rw [slots]
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 41067 66612 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 41067 66612 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 533871 866320 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 533871 866320 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 6940323 11262524 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 6940323 11262524 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 90224199 146413176 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 90224199 146413176 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1172914587 1903371652 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1172914587 1903371652 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 15247889631 24743831840 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 15247889631 24743831840 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 198222565203 321669814284 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 198222565203 321669814284 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 2576893347639 4181707586056 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 2576893347639 4181707586056 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 33499613519307 54362198619092 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 33499613519307 54362198619092 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 435494975750991 706708582048560 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 435494975750991 706708582048560 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 5661434684762883 9187211566631644 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 5661434684762883 9187211566631644 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
lemma block37 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block38 ?_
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 9477 15302 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 9477 15302 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 123201 200019 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 123201 200019 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1601613 2601340 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1601613 2601340 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 20820969 33818513 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 20820969 33818513 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 270672597 439641762 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 270672597 439641762 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 3518743761 5715343999 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 3518743761 5715343999 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 45743668893 74299473080 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 45743668893 74299473080 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 594667695609 965893151133 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 594667695609 965893151133 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 7730680042917 12556610965822 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 7730680042917 12556610965822 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 100498840557921 163235942556779 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 100498840557921 163235942556779 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1306484927252973 2122067253239220 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1306484927252973 2122067253239220 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
def tile_block70 : Tile (slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 16984304054288649 27586874292110953 = true) := ⟨by decide +kernel⟩
lemma block70 : slots 25 33 1 [(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 16984304054288649 27586874292110953 = true := tile_block70.h

set_option maxHeartbeats 6400000 in
lemma block58 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 729 1093 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block71 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 2187 3280 = true) := ⟨by decide +kernel⟩
lemma block71 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 2187 3280 = true := tile_block71.h

set_option maxHeartbeats 6400000 in
def tile_block72 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 6561 9841 = true) := ⟨by decide +kernel⟩
lemma block72 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 6561 9841 = true := tile_block72.h

set_option maxHeartbeats 6400000 in
def tile_block73 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 19683 29524 = true) := ⟨by decide +kernel⟩
lemma block73 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 19683 29524 = true := tile_block73.h

set_option maxHeartbeats 6400000 in
def tile_block74 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 59049 88573 = true) := ⟨by decide +kernel⟩
lemma block74 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 59049 88573 = true := tile_block74.h

set_option maxHeartbeats 6400000 in
def tile_block75 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block75 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 177147 265720 = true := tile_block75.h

set_option maxHeartbeats 6400000 in
def tile_block76 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block76 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 531441 797161 = true := tile_block76.h

set_option maxHeartbeats 6400000 in
def tile_block77 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block77 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1594323 2391484 = true := tile_block77.h

set_option maxHeartbeats 6400000 in
def tile_block78 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block78 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 4782969 7174453 = true := tile_block78.h

set_option maxHeartbeats 6400000 in
def tile_block79 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block79 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 14348907 21523360 = true := tile_block79.h

set_option maxHeartbeats 6400000 in
def tile_block80 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block80 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 43046721 64570081 = true := tile_block80.h

set_option maxHeartbeats 6400000 in
def tile_block81 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block81 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 129140163 193710244 = true := tile_block81.h

set_option maxHeartbeats 6400000 in
def tile_block82 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block82 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 387420489 581130733 = true := tile_block82.h

set_option maxHeartbeats 6400000 in
def tile_block83 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block83 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1162261467 1743392200 = true := tile_block83.h

set_option maxHeartbeats 6400000 in
def tile_block84 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block84 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 3486784401 5230176601 = true := tile_block84.h

set_option maxHeartbeats 6400000 in
def tile_block85 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block85 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 10460353203 15690529804 = true := tile_block85.h

set_option maxHeartbeats 6400000 in
def tile_block86 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block86 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 31381059609 47071589413 = true := tile_block86.h

set_option maxHeartbeats 6400000 in
def tile_block87 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block87 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 94143178827 141214768240 = true := tile_block87.h

set_option maxHeartbeats 6400000 in
def tile_block88 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block88 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 282429536481 423644304721 = true := tile_block88.h

set_option maxHeartbeats 6400000 in
def tile_block89 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block89 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 847288609443 1270932914164 = true := tile_block89.h

set_option maxHeartbeats 6400000 in
def tile_block90 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block90 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 2541865828329 3812798742493 = true := tile_block90.h

set_option maxHeartbeats 6400000 in
def tile_block91 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block91 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 7625597484987 11438396227480 = true := tile_block91.h

set_option maxHeartbeats 6400000 in
def tile_block92 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block92 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 22876792454961 34315188682441 = true := tile_block92.h

set_option maxHeartbeats 6400000 in
def tile_block93 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block93 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 68630377364883 102945566047324 = true := tile_block93.h

set_option maxHeartbeats 6400000 in
def tile_block94 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block94 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 205891132094649 308836698141973 = true := tile_block94.h

set_option maxHeartbeats 6400000 in
def tile_block95 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 617673396283947 926510094425920 = true) := ⟨by decide +kernel⟩
lemma block95 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 617673396283947 926510094425920 = true := tile_block95.h

set_option maxHeartbeats 6400000 in
def tile_block96 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1853020188851841 2779530283277761 = true) := ⟨by decide +kernel⟩
lemma block96 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1853020188851841 2779530283277761 = true := tile_block96.h

set_option maxHeartbeats 6400000 in
def tile_block97 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 5559060566555523 8338590849833284 = true) := ⟨by decide +kernel⟩
lemma block97 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 5559060566555523 8338590849833284 = true := tile_block97.h

set_option maxHeartbeats 6400000 in
def tile_block98 : Tile (slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 16677181699666569 25015772549499853 = true) := ⟨by decide +kernel⟩
lemma block98 : slots 25 33 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 16677181699666569 25015772549499853 = true := tile_block98.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 33 1 [(3,3,false),(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block15 ?_
  refine next_exp block37 ?_
  refine next_exp block58 ?_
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
  refine next_exp block84 ?_
  refine next_exp block85 ?_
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
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(13,1,false),(17,3,false),(19,1,false),(29,1,false),(31,1,false)] 33 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 33 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^t2 * (19:ℕ)^t3 * (29:ℕ)^t4 * (31:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(33^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=3) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=31) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 31 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=17) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 33 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) t2 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega))).mul_left (cp (p:=31) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 29455552503) res3 (by decide : 0 < (29455552503:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 17) dm1 res17 po1 (by decide +kernel) (t2-3)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 19) dm2 res19 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 31) dm4 res31 po4 (by decide +kernel) (t5-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 17 3 t2 le2,factor 19 1 t3 le3,factor 29 1 t4 le4,factor 31 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 33) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part7

namespace Part8

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [37, 39, 51, 57, 87, 111, 117, 153, 171, 221, 247, 261, 289, 323, 333, 351, 377, 459, 481, 493, 513, 551, 629, 663, 703, 741, 783, 867, 969, 999, 1073, 1131, 1443, 1479, 1653, 1887, 1989, 2109, 2223, 2601, 2907, 3219, 3393, 3757, 4199, 4329, 4437, 4913, 4959, 5491, 5661, 5967, 6327, 6409, 6669, 7163, 7803, 8177, 8381, 8721, 9139, 9367, 9657, 10179, 10693, 11271, 11951, 12597, 12987, 13311, 13949, 14739, 14877, 16473, 16983, 18241, 18981, 19227, 20387, 21489, 24531, 25143, 27417, 28101, 28971, 32079, 33813, 35853, 37791, 41847, 44217, 49419, 54723, 57681, 61161, 63869, 64467, 71383, 73593, 75429, 82251, 84303, 93347, 96237, 101439, 107559, 108953, 113373, 121771, 125541, 132651, 139009, 142477, 148257, 155363, 159239, 164169, 173043, 181781, 183483, 191607, 193401, 203167, 214149, 220779, 226287, 237133, 246753, 252909, 265031, 280041, 288711, 310097, 322677, 326859, 346579, 365313, 376623, 417027, 427431, 466089, 477717, 492507, 545343, 550449, 574821, 609501, 642447, 711399, 795093, 840123, 930291, 980577, 1039737, 1095939, 1213511, 1251081, 1282293, 1398267, 1433151, 1636029, 1724463, 1828503, 1852201, 1927341, 2070107, 2134197, 2363153, 2385279, 2520369, 2641171, 2707063, 2790873, 2941731, 3119211, 3287817, 3453839, 3640533, 3753243, 3846879, 4031261, 4194801, 4299453, 4505527, 4908087, 5271649, 5485509, 5556603, 5891843, 6210321, 6402591, 7089459, 7155837, 7923513, 8121189, 8372619, 9357633, 10361517, 10921599, 12093783, 13516581, 15814947, 16669809, 17675529, 18630963, 21268377, 23770539, 24363567, 31084551, 32764797, 35191819, 36281349, 40549743, 44899907, 47444841, 50009427, 53026587, 55892889, 63805131, 68531437, 71311617, 73090701, 76593959, 93253653, 100161331, 105575457, 108844047, 121649229, 134699721, 142334523, 159079761, 205594311, 229781877, 300483993, 316726371, 404099163, 616782933, 689345631, 901451979, 950179113, 1212297489, 1302097303, 1850348799, 2068036893, 2704355937, 3906291909, 11718875727]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 35156627181 :=
  checked small middle 25 (35156627181/2) 69 35156627181 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 35156627181 3 14 :=
  rep_checked 35156627181 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 35156627181 13 37 :=
  rep_checked 35156627181 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res17 : Rep 35156627181 17 41 :=
  rep_checked 35156627181 17 41 [1, 3, 9, 13, 19] (fun i => ([0, 1, 19, 3, 4, 22, 23, 41, 25, 9, 10, 28, 12, 13, 14, 32, 16] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 35156627181 19 43 :=
  rep_checked 35156627181 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 35156627181 29 53 :=
  rep_checked 35156627181 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 35156627181 37 61 :=
  rep_checked 35156627181 37 61 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 39, 3, 4, 42, 43, 44, 45, 9, 10, 48, 12, 13, 14, 52, 16, 17, 18, 19, 20, 21, 22, 23, 61, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block2 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 351 560 = true) := ⟨by decide +kernel⟩
lemma block2 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 351 560 = true := tile_block2.h

set_option maxHeartbeats 6400000 in
def tile_block3 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 4563 7320 = true) := ⟨by decide +kernel⟩
lemma block3 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 4563 7320 = true := tile_block3.h

set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 59319 95200 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 59319 95200 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 771147 1237640 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 771147 1237640 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 10024911 16089360 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 10024911 16089360 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 130323843 209161720 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 130323843 209161720 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1694209959 2719102400 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1694209959 2719102400 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 22024729467 35348331240 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 22024729467 35348331240 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 286321483071 459528306160 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 286321483071 459528306160 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 3722179279923 5973867980120 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 3722179279923 5973867980120 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 48388330638999 77660283741600 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 48388330638999 77660283741600 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 629048298306987 1009583688640840 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 629048298306987 1009583688640840 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 8177627877990831 13124587952330960 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 8177627877990831 13124587952330960 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
lemma block1 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 27 40 = true := by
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1053 1694 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1053 1694 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 13689 22143 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 13689 22143 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 177957 287980 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 177957 287980 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 2313441 3743861 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 2313441 3743861 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 30074733 48670314 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 30074733 48670314 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 390971529 632714203 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 390971529 632714203 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 5082629877 8225284760 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 5082629877 8225284760 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 66074188401 106928702001 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 66074188401 106928702001 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 858964449213 1390073126134 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 858964449213 1390073126134 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 11166537839769 18070950639863 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 11166537839769 18070950639863 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 145164991916997 234922358318340 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 145164991916997 234922358318340 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1887144894920961 3053990658138541 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1887144894920961 3053990658138541 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
lemma block15 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 81 121 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 3159 5096 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 3159 5096 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 41067 66612 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 41067 66612 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 533871 866320 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 533871 866320 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 6940323 11262524 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 6940323 11262524 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 90224199 146413176 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 90224199 146413176 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1172914587 1903371652 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1172914587 1903371652 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 15247889631 24743831840 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 15247889631 24743831840 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 198222565203 321669814284 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 198222565203 321669814284 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 2576893347639 4181707586056 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 2576893347639 4181707586056 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 33499613519307 54362198619092 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 33499613519307 54362198619092 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 435494975750991 706708582048560 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 435494975750991 706708582048560 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
def tile_block40 : Tile (slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 5661434684762883 9187211566631644 = true) := ⟨by decide +kernel⟩
lemma block40 : slots 25 39 1 [(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 5661434684762883 9187211566631644 = true := tile_block40.h

set_option maxHeartbeats 6400000 in
lemma block28 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block41 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 729 1093 = true) := ⟨by decide +kernel⟩
lemma block41 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 729 1093 = true := tile_block41.h

set_option maxHeartbeats 6400000 in
def tile_block42 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 2187 3280 = true) := ⟨by decide +kernel⟩
lemma block42 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 2187 3280 = true := tile_block42.h

set_option maxHeartbeats 6400000 in
def tile_block43 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 6561 9841 = true) := ⟨by decide +kernel⟩
lemma block43 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 6561 9841 = true := tile_block43.h

set_option maxHeartbeats 6400000 in
def tile_block44 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 19683 29524 = true) := ⟨by decide +kernel⟩
lemma block44 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 19683 29524 = true := tile_block44.h

set_option maxHeartbeats 6400000 in
def tile_block45 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 59049 88573 = true) := ⟨by decide +kernel⟩
lemma block45 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 59049 88573 = true := tile_block45.h

set_option maxHeartbeats 6400000 in
def tile_block46 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block46 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 177147 265720 = true := tile_block46.h

set_option maxHeartbeats 6400000 in
def tile_block47 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block47 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 531441 797161 = true := tile_block47.h

set_option maxHeartbeats 6400000 in
def tile_block48 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block48 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1594323 2391484 = true := tile_block48.h

set_option maxHeartbeats 6400000 in
def tile_block49 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block49 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 4782969 7174453 = true := tile_block49.h

set_option maxHeartbeats 6400000 in
def tile_block50 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block50 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 14348907 21523360 = true := tile_block50.h

set_option maxHeartbeats 6400000 in
def tile_block51 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block51 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 43046721 64570081 = true := tile_block51.h

set_option maxHeartbeats 6400000 in
def tile_block52 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block52 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 129140163 193710244 = true := tile_block52.h

set_option maxHeartbeats 6400000 in
def tile_block53 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block53 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 387420489 581130733 = true := tile_block53.h

set_option maxHeartbeats 6400000 in
def tile_block54 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block54 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1162261467 1743392200 = true := tile_block54.h

set_option maxHeartbeats 6400000 in
def tile_block55 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block55 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 3486784401 5230176601 = true := tile_block55.h

set_option maxHeartbeats 6400000 in
def tile_block56 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block56 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 10460353203 15690529804 = true := tile_block56.h

set_option maxHeartbeats 6400000 in
def tile_block57 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block57 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 31381059609 47071589413 = true := tile_block57.h

set_option maxHeartbeats 6400000 in
def tile_block58 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block58 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 94143178827 141214768240 = true := tile_block58.h

set_option maxHeartbeats 6400000 in
def tile_block59 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block59 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 282429536481 423644304721 = true := tile_block59.h

set_option maxHeartbeats 6400000 in
def tile_block60 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block60 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 847288609443 1270932914164 = true := tile_block60.h

set_option maxHeartbeats 6400000 in
def tile_block61 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block61 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 2541865828329 3812798742493 = true := tile_block61.h

set_option maxHeartbeats 6400000 in
def tile_block62 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block62 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 7625597484987 11438396227480 = true := tile_block62.h

set_option maxHeartbeats 6400000 in
def tile_block63 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block63 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 22876792454961 34315188682441 = true := tile_block63.h

set_option maxHeartbeats 6400000 in
def tile_block64 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block64 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 68630377364883 102945566047324 = true := tile_block64.h

set_option maxHeartbeats 6400000 in
def tile_block65 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block65 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 205891132094649 308836698141973 = true := tile_block65.h

set_option maxHeartbeats 6400000 in
def tile_block66 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 617673396283947 926510094425920 = true) := ⟨by decide +kernel⟩
lemma block66 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 617673396283947 926510094425920 = true := tile_block66.h

set_option maxHeartbeats 6400000 in
def tile_block67 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1853020188851841 2779530283277761 = true) := ⟨by decide +kernel⟩
lemma block67 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1853020188851841 2779530283277761 = true := tile_block67.h

set_option maxHeartbeats 6400000 in
def tile_block68 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 5559060566555523 8338590849833284 = true) := ⟨by decide +kernel⟩
lemma block68 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 5559060566555523 8338590849833284 = true := tile_block68.h

set_option maxHeartbeats 6400000 in
def tile_block69 : Tile (slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 16677181699666569 25015772549499853 = true) := ⟨by decide +kernel⟩
lemma block69 : slots 25 39 1 [(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 16677181699666569 25015772549499853 = true := tile_block69.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 39 1 [(3,3,false),(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block15 ?_
  refine next_exp block28 ?_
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
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(13,1,false),(17,3,false),(19,1,false),(29,1,false),(37,1,false)] 39 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^t2 * (19:ℕ)^t3 * (29:ℕ)^t4 * (37:ℕ)^t5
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
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=3) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=37) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 37 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=17) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) t2 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega))).mul_left (cp (p:=37) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 35156627181) res3 (by decide : 0 < (35156627181:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 17) dm1 res17 po1 (by decide +kernel) (t2-3)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 19) dm2 res19 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 37) dm4 res37 po4 (by decide +kernel) (t5-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 17 3 t2 le2,factor 19 1 t3 le3,factor 29 1 t4 le4,factor 37 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 39) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part8

namespace Part9

def small : List ℕ := [1, 3, 9, 13, 17, 19, 27, 29]
def middle : List ℕ := [39, 51, 57, 87, 117, 153, 171, 221, 247, 261, 289, 323, 351, 377, 459, 493, 513, 551, 663, 741, 783, 867, 969, 1131, 1479, 1653, 1989, 2223, 2601, 2907, 3393, 3757, 4199, 4437, 4913, 4959, 5491, 5967, 6409, 6669, 7163, 7803, 8381, 8721, 9367, 10179, 11271, 12597, 13311, 14739, 14877, 16473, 19227, 21489, 25143, 28101, 33813, 37791, 44217, 49419, 57681, 63869, 64467, 71383, 75429, 84303, 93347, 101439, 108953, 113373, 121771, 132651, 142477, 148257, 159239, 173043, 191607, 193401, 214149, 226287, 252909, 280041, 326859, 365313, 427431, 477717, 574821, 642447, 840123, 980577, 1095939, 1213511, 1282293, 1433151, 1724463, 1852201, 1927341, 2070107, 2520369, 2707063, 2941731, 3287817, 3640533, 3846879, 4299453, 5556603, 6210321, 8121189, 10921599, 16669809, 18630963, 24363567, 32764797, 35191819, 50009427, 55892889, 73090701, 105575457, 316726371]

set_option maxHeartbeats 1600000 in
lemma start : Dense 25 950179113 :=
  checked small middle 25 (950179113/2) 69 950179113 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 950179113 3 14 :=
  rep_checked 950179113 3 14 [1, 13] (fun i => ([0, 1, 14] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res13 : Rep 950179113 13 37 :=
  rep_checked 950179113 13 37 [1, 3, 9, 17, 19] (fun i => ([0, 1, 28, 3, 4, 18, 19, 20, 21, 9, 10, 37, 12] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res17 : Rep 950179113 17 41 :=
  rep_checked 950179113 17 41 [1, 3, 9, 13, 19] (fun i => ([0, 1, 19, 3, 4, 22, 23, 41, 25, 9, 10, 28, 12, 13, 14, 32, 16] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 950179113 19 43 :=
  rep_checked 950179113 19 43 [1, 3, 9, 13, 17] (fun i => ([0, 1, 21, 3, 4, 43, 25, 26, 27, 9, 10, 30, 12, 13, 14, 34, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 950179113 29 53 :=
  rep_checked 950179113 29 53 [1, 3, 9, 13, 17, 19] (fun i => ([0, 1, 31, 3, 4, 34, 35, 36, 37, 9, 10, 40, 12, 13, 14, 44, 16, 17, 18, 19, 20, 21, 22, 23, 53, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
def tile_block1 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 27 40 = true) := ⟨by decide +kernel⟩
lemma block1 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 27 40 = true := tile_block1.h

set_option maxHeartbeats 6400000 in
def tile_block3 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 1053 1694 = true) := ⟨by decide +kernel⟩
lemma block3 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 1053 1694 = true := tile_block3.h

set_option maxHeartbeats 6400000 in
def tile_block4 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 13689 22143 = true) := ⟨by decide +kernel⟩
lemma block4 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 13689 22143 = true := tile_block4.h

set_option maxHeartbeats 6400000 in
def tile_block5 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 177957 287980 = true) := ⟨by decide +kernel⟩
lemma block5 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 177957 287980 = true := tile_block5.h

set_option maxHeartbeats 6400000 in
def tile_block6 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 2313441 3743861 = true) := ⟨by decide +kernel⟩
lemma block6 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 2313441 3743861 = true := tile_block6.h

set_option maxHeartbeats 6400000 in
def tile_block7 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 30074733 48670314 = true) := ⟨by decide +kernel⟩
lemma block7 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 30074733 48670314 = true := tile_block7.h

set_option maxHeartbeats 6400000 in
def tile_block8 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 390971529 632714203 = true) := ⟨by decide +kernel⟩
lemma block8 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 390971529 632714203 = true := tile_block8.h

set_option maxHeartbeats 6400000 in
def tile_block9 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 5082629877 8225284760 = true) := ⟨by decide +kernel⟩
lemma block9 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 5082629877 8225284760 = true := tile_block9.h

set_option maxHeartbeats 6400000 in
def tile_block10 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 66074188401 106928702001 = true) := ⟨by decide +kernel⟩
lemma block10 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 66074188401 106928702001 = true := tile_block10.h

set_option maxHeartbeats 6400000 in
def tile_block11 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 858964449213 1390073126134 = true) := ⟨by decide +kernel⟩
lemma block11 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 858964449213 1390073126134 = true := tile_block11.h

set_option maxHeartbeats 6400000 in
def tile_block12 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 11166537839769 18070950639863 = true) := ⟨by decide +kernel⟩
lemma block12 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 11166537839769 18070950639863 = true := tile_block12.h

set_option maxHeartbeats 6400000 in
def tile_block13 : Tile (slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 145164991916997 234922358318340 = true) := ⟨by decide +kernel⟩
lemma block13 : slots 25 43 2 [(17,3,false),(19,1,false),(29,1,false)] 145164991916997 234922358318340 = true := tile_block13.h

set_option maxHeartbeats 6400000 in
lemma block2 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 81 121 = true := by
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_block14 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 243 364 = true) := ⟨by decide +kernel⟩
lemma block14 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 243 364 = true := tile_block14.h

set_option maxHeartbeats 6400000 in
def tile_block15 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 729 1093 = true) := ⟨by decide +kernel⟩
lemma block15 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 729 1093 = true := tile_block15.h

set_option maxHeartbeats 6400000 in
def tile_block16 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 2187 3280 = true) := ⟨by decide +kernel⟩
lemma block16 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 2187 3280 = true := tile_block16.h

set_option maxHeartbeats 6400000 in
def tile_block17 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 6561 9841 = true) := ⟨by decide +kernel⟩
lemma block17 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 6561 9841 = true := tile_block17.h

set_option maxHeartbeats 6400000 in
def tile_block18 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 19683 29524 = true) := ⟨by decide +kernel⟩
lemma block18 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 19683 29524 = true := tile_block18.h

set_option maxHeartbeats 6400000 in
def tile_block19 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 59049 88573 = true) := ⟨by decide +kernel⟩
lemma block19 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 59049 88573 = true := tile_block19.h

set_option maxHeartbeats 6400000 in
def tile_block20 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 177147 265720 = true) := ⟨by decide +kernel⟩
lemma block20 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 177147 265720 = true := tile_block20.h

set_option maxHeartbeats 6400000 in
def tile_block21 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 531441 797161 = true) := ⟨by decide +kernel⟩
lemma block21 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 531441 797161 = true := tile_block21.h

set_option maxHeartbeats 6400000 in
def tile_block22 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 1594323 2391484 = true) := ⟨by decide +kernel⟩
lemma block22 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 1594323 2391484 = true := tile_block22.h

set_option maxHeartbeats 6400000 in
def tile_block23 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 4782969 7174453 = true) := ⟨by decide +kernel⟩
lemma block23 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 4782969 7174453 = true := tile_block23.h

set_option maxHeartbeats 6400000 in
def tile_block24 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 14348907 21523360 = true) := ⟨by decide +kernel⟩
lemma block24 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 14348907 21523360 = true := tile_block24.h

set_option maxHeartbeats 6400000 in
def tile_block25 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 43046721 64570081 = true) := ⟨by decide +kernel⟩
lemma block25 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 43046721 64570081 = true := tile_block25.h

set_option maxHeartbeats 6400000 in
def tile_block26 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 129140163 193710244 = true) := ⟨by decide +kernel⟩
lemma block26 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 129140163 193710244 = true := tile_block26.h

set_option maxHeartbeats 6400000 in
def tile_block27 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 387420489 581130733 = true) := ⟨by decide +kernel⟩
lemma block27 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 387420489 581130733 = true := tile_block27.h

set_option maxHeartbeats 6400000 in
def tile_block28 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 1162261467 1743392200 = true) := ⟨by decide +kernel⟩
lemma block28 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 1162261467 1743392200 = true := tile_block28.h

set_option maxHeartbeats 6400000 in
def tile_block29 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 3486784401 5230176601 = true) := ⟨by decide +kernel⟩
lemma block29 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 3486784401 5230176601 = true := tile_block29.h

set_option maxHeartbeats 6400000 in
def tile_block30 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 10460353203 15690529804 = true) := ⟨by decide +kernel⟩
lemma block30 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 10460353203 15690529804 = true := tile_block30.h

set_option maxHeartbeats 6400000 in
def tile_block31 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 31381059609 47071589413 = true) := ⟨by decide +kernel⟩
lemma block31 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 31381059609 47071589413 = true := tile_block31.h

set_option maxHeartbeats 6400000 in
def tile_block32 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 94143178827 141214768240 = true) := ⟨by decide +kernel⟩
lemma block32 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 94143178827 141214768240 = true := tile_block32.h

set_option maxHeartbeats 6400000 in
def tile_block33 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 282429536481 423644304721 = true) := ⟨by decide +kernel⟩
lemma block33 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 282429536481 423644304721 = true := tile_block33.h

set_option maxHeartbeats 6400000 in
def tile_block34 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 847288609443 1270932914164 = true) := ⟨by decide +kernel⟩
lemma block34 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 847288609443 1270932914164 = true := tile_block34.h

set_option maxHeartbeats 6400000 in
def tile_block35 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 2541865828329 3812798742493 = true) := ⟨by decide +kernel⟩
lemma block35 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 2541865828329 3812798742493 = true := tile_block35.h

set_option maxHeartbeats 6400000 in
def tile_block36 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 7625597484987 11438396227480 = true) := ⟨by decide +kernel⟩
lemma block36 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 7625597484987 11438396227480 = true := tile_block36.h

set_option maxHeartbeats 6400000 in
def tile_block37 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 22876792454961 34315188682441 = true) := ⟨by decide +kernel⟩
lemma block37 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 22876792454961 34315188682441 = true := tile_block37.h

set_option maxHeartbeats 6400000 in
def tile_block38 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 68630377364883 102945566047324 = true) := ⟨by decide +kernel⟩
lemma block38 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 68630377364883 102945566047324 = true := tile_block38.h

set_option maxHeartbeats 6400000 in
def tile_block39 : Tile (slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 205891132094649 308836698141973 = true) := ⟨by decide +kernel⟩
lemma block39 : slots 25 43 2 [(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 205891132094649 308836698141973 = true := tile_block39.h

set_option maxHeartbeats 6400000 in
lemma all790 : slots 25 43 2 [(3,3,false),(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block2 ?_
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
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(13,1,false),(17,3,false),(19,1,false),(29,1,false)] 43 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^t0 * (13:ℕ)^t1 * (17:ℕ)^t2 * (19:ℕ)^t3 * (29:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(43^4) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (17:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (13:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all790 le0 (by simp) b1
  have tab2 := pick_slot (p:=13) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=17) (r:=3) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 13 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 17 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=17) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=13) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=17) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=13) t1 hx (by decide) (by omega))).mul_left (cp (p:=17) t2 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 950179113) res3 (by decide : 0 < (950179113:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 13) dm0 res13 po0 (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 17) dm1 res17 po1 (by decide +kernel) (t2-3)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 19) dm2 res19 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  have full : Dense 25 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 13 1 t1 le1,factor 17 3 t2 le2,factor 19 1 t3 le3,factor 29 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=2) (by decide : 20 ≤ 43) (by decide : 0 < 25) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part9

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  change (Close [(3,3,false),(13,1,false),(17,1,false),(19,1,false),(29,1,false),(41,1,false)] 43 3 ∧
    Close [(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false)] 43 3) → Close [(3,3,false),(13,1,false),(17,1,false),(19,1,false),(29,1,false)] 31 4
  rintro ⟨h0,h1⟩
  exact (splitExp [(3,3,false),(13,1,false)] (p:=17) (e:=1) (D:=[(19,1,false),(29,1,false)]) (firstCut (p:=31) (r:=3) (D:=[(3,3,false),(13,1,false),(17,1,true),(19,1,false),(29,1,false)]) (by decide) Part0.result (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=3) (D:=[(3,3,false),(13,1,false),(17,1,true),(19,1,false),(29,1,false)]) (by decide) Part1.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,3,false),(13,1,false),(17,1,true),(19,1,false),(29,1,false)]) (by decide) (subsume (B:=[(3,3,false),(13,1,false),(17,1,false),(19,1,false),(29,1,false),(41,1,false)]) (L:=43) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) Part2.result))))) (splitExp [(3,3,false),(13,1,false)] (p:=17) (e:=2) (D:=[(19,1,false),(29,1,false)]) (firstCut (p:=31) (r:=3) (D:=[(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false)]) (by decide) (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=2) (D:=[(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part3.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=2) (D:=[(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false),(31,1,false)]) (by decide) Part4.result h1)))) (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=3) (D:=[(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false)]) (by decide) Part5.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,3,false),(13,1,false),(17,2,true),(19,1,false),(29,1,false)]) (by decide) (subsume (B:=[(3,3,false),(13,1,false),(17,1,false),(19,1,false),(29,1,false),(41,1,false)]) (L:=43) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) Part6.result))))) (firstCut (p:=31) (r:=3) (D:=[(3,3,false),(13,1,false),(17,3,false),(19,1,false),(29,1,false)]) (by decide) Part7.result (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=3) (D:=[(3,3,false),(13,1,false),(17,3,false),(19,1,false),(29,1,false)]) (by decide) Part8.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,3,false),(13,1,false),(17,3,false),(19,1,false),(29,1,false)]) (by decide) (subsume (B:=[(3,3,false),(13,1,false),(17,1,false),(19,1,false),(29,1,false),(41,1,false)]) (L:=43) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) Part9.result)))))))
