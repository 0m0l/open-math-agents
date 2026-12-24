import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
First certify a consecutive interval of subset sums of the proper
divisors of the minimum fixed part. To raise an exponent, scale all
these sums by the prime and add a small representative of each residue
class from the divisors avoiding that prime. This preserves coverage
up to half the number.

Next check divisor sums by a bounded search through exponents and the
penultimate prime. For A times the last prime power q^b, set T = σ(A)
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

def table (C B S K n : ℕ) : Bool :=
  (List.range (n/125+1)).all fun i => (List.range 125).all fun j =>
    let off := i*125+j
    if n ≤ off then true else checkP C B S (K+off)

def two (C K B S : ℕ) : Bool :=
  if 2*B ≤ S then true
  else
    let L := min ((2*B+S)/(2*B-S)) (Nat.sqrt ((lim-1)/B))
    Nat.ble (2*(C+L+C*L)) B && table C B S K (L+1-K)

abbrev Slot := ℕ × ℕ × Bool

def slots (C K : ℕ) : List Slot → ℕ → ℕ → Bool
  | [], B, S => two C K B S
  | (p,e,same)::l, B,S =>
    powers (slots C K l) same (K*K) p S 46 (B*p^e) (S*geo p e)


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

lemma pick_slot {same : Bool} {l : List Slot} (hp : 0 < p)
    (h : slots C K ((p,r,same)::l) B S = true)
    (hle : r ≤ e) (he : same = true → r=e) (hb : B*p^e*(K*K) < lim) :
    slots C K l (B*p^e) (S*geo p e) = true := by
  rw [slots] at h
  exact pick_pow hp h hle he hb

lemma pick_two (h : slots C K [] B S = true) : two C K B S = true := h

lemma lookup (ht : table C B S K L = true) (hk : K ≤ p) (hl : p < K+L) :
    checkP C B S p = true := by
  have hh : (p-K)/125 < L/125+1 := by omega
  have a := List.all_eq_true.mp ht _ (List.mem_range.mpr hh)
  have b := List.all_eq_true.mp a _ (List.mem_range.mpr (Nat.mod_lt (p-K) (by decide : 0<125)))
  have x : (p-K)/125*125+(p-K)%125 = p-K := by omega
  simpa only [x,if_neg (by omega : ¬L ≤ p-K), Nat.add_sub_of_le hk] using b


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

lemma read_two (h : two C K B S = true) (hp : 1 < p) (pq : p < q) (hk : K ≤ p)
    (ha : 0 < a) (hb : 0 < b) (eqa : A = B*p^a) (eqt : T = S*geo p a)
    (hm : A*q^b < lim) (ht : T < 2*A) (he : 0 < E) (hf : Falls T q E b (2*A-T)) :
    2*(C+p+C*p) ≤ B ∧ 8*C ≤ 2*A-T ∧ C ≤ E ∧ E ≤ T := by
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
  have ck := lookup h.2 hk (by omega)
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

lemma solve (hp : Nat.Prime p) (hq : Nat.Prime q) (k : 5 ≤ p)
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
  obtain ⟨gap,bd,lo,hi⟩ := read_two calcOK hp.one_lt pq hk ha hb
    (show A = B*p^a from rfl) (show T = S*geo p a from rfl) hm ht ep hf
  have r := Band.reps dense hp.pos (hp.coprime_iff_not_dvd.mp co.symm) (by omega)
  have hA : Dense C A := dense.raise hp.one_lt (dvd_refl B) r b0 gap a
  have h₂ : 2 ≤ A := by
    have v : B ≤ A := Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)
    omega
  exact finish w (Nat.mul_pos ad (Nat.pow_pos hq.pos)) (ee.trans sq.symm)
    (cover h₂ hA hc hq (by omega) hb cop ht ep hf bd lo hi)


def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 29, 31, 37, 63, 69, 87, 93, 111, 161, 189, 203, 207, 217, 259, 261, 279, 333, 483, 609, 621, 651, 667, 713, 777, 783, 837, 851, 899, 999, 1073, 1147, 1449, 1827, 1953, 2001, 2139, 2331, 2553, 2697, 3219, 3441, 4347, 4669, 4991, 5481, 5859, 5957, 6003, 6293, 6417, 6993, 7511, 7659, 8029, 8091, 9657, 10323, 14007, 14973, 17871, 18009, 18879, 19251, 20677, 22533, 22977, 24087, 24273, 24679, 26381, 28971, 30969, 33263, 42021, 44919, 53613, 56637, 62031, 67599, 72261, 74037, 79143, 99789, 126063, 134757, 144739, 160839, 169911, 172753, 184667, 186093, 202797, 216783, 222111, 232841, 237429, 299367, 434217, 518259, 554001, 558279, 666333, 698523, 712287, 765049, 898101, 1302651, 1554777, 1662003, 2095569, 2295147, 3907953, 4664331, 4986009, 5355343, 6286707, 6885441, 16066029, 20656323, 48198087]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 144594261 :=
  checked small middle 19 (144594261/2) 27 144594261 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 144594261 3 8 :=
  rep_checked 144594261 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res7 : Rep 144594261 7 13 :=
  rep_checked 144594261 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 144594261 23 41 :=
  rep_checked 144594261 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 144594261 29 47 :=
  rep_checked 144594261 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 144594261 31 49 :=
  rep_checked 144594261 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 144594261 37 55 :=
  rep_checked 144594261 37 55 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 39, 3, 4, 42, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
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


set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 4347 7680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 99981 176960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2299563 4070400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 52889949 93619520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1216468827 2153249280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 27978783021 49524733760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 643512009483 1139068876800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 14800776218109 26198584166720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 340417853016507 602567435834880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 7829610619379661 13859051024202560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 180081044245732203 318758173556659200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 189 320 = true := by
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
lemma block15 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 30429 54720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 699867 1260840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 16096941 29001600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 370229643 667039080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 8515281789 15341901120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 195851481147 352863728040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 4504584066381 8115865747200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 103605433526763 186664912187880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2382924971115549 4293292980323520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 54807274335657627 98745738547443240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1323 2280 = true := by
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
lemma block26 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 213003 384000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 4899069 8848000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 112678587 203520000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2591607501 4680976000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 59606972523 107662464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1370960368029 2476236688000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 31532088464667 56953443840000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 725238034687341 1309929208336000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 16680474797808843 30128371791744000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 383650920349603389 692952551210128000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 9261 16000 = true := by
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
lemma block37 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1491021 2688960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 34293483 61958120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 788750109 1425148800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 18141252507 32778534440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 417248807661 753906404160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 9596722576203 17339847407720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 220724619252669 398816490489600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 5076666242811387 9172779281372840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 116763323584661901 210973923471687360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 64827 112040 = true := by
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
lemma block46 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 453789 784320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 3176523 5490280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 22235661 38432000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 155649627 269024040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1089547389 1883168320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 7626831723 13182178280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 53387822061 92275248000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 373714754427 645926736040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2616003280989 4521487152320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 18312022966923 31650410066280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 128184160768461 221552870464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 897289125379227 1550870093248040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 6281023877654589 10856090652736320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 43967167143582123 75992634569154280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 307770170005074861 531948441984080000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 27 40 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block14 ?_
  refine next_exp block25 ?_
  refine next_exp block36 ?_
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 13041 23232 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 299943 535304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 6898689 12312960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 158669847 283199048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 3649406481 6513579072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 83936349063 149812319624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1930536028449 3445683352320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 44402328654327 79250717104328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1021253559049521 1822766493400512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 23488831858138983 41923629348212744 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 540243132737196609 964243475008894080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 567 968 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 39 [(31,1,false),(37,1,false)] 2647323 4965840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 39 [(31,1,false),(37,1,false)] 76772367 144174888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 39 [(31,1,false),(37,1,false)] 2226398643 4181237280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 39 [(31,1,false),(37,1,false)] 64565560647 121256046648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 39 [(31,1,false),(37,1,false)] 1872401258763 3516425518320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 39 [(31,1,false),(37,1,false)] 54299636504127 101976340196808 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 39 [(31,1,false),(37,1,false)] 1574689458619683 2957313865872960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 39 [(31,1,false),(37,1,false)] 45665994299970807 85762102110481368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 91287 165528 = true := by
  rw [slots]
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 39 [(31,1,false),(37,1,false)] 60888429 114421230 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 39 [(31,1,false),(37,1,false)] 1765764441 3322029711 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 39 [(31,1,false),(37,1,false)] 51207168789 96342675660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 39 [(31,1,false),(37,1,false)] 1485007894881 2793941408181 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 39 [(31,1,false),(37,1,false)] 43065228951549 81024304651290 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 39 [(31,1,false),(37,1,false)] 1248891639594921 2349704838701451 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 39 [(31,1,false),(37,1,false)] 36217857548252709 68141440326156120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2099601 3814041 = true := by
  rw [slots]
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 48290823 87729840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1110688929 2017793217 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 25545845367 46409250888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 587554443441 1067412777321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 13513752199143 24550493885280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 310816300580289 564661359368337 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 7148774913346647 12987211265478648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 164421823006972881 298705859106015801 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block75 ?_
  refine next_exp block84 ?_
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
lemma block102 : slots 19 39 [(31,1,false),(37,1,false)] 18531261 34848000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 39 [(31,1,false),(37,1,false)] 537406569 1011753600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 39 [(31,1,false),(37,1,false)] 15584790501 29342016000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 39 [(31,1,false),(37,1,false)] 451958924529 850919625600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 39 [(31,1,false),(37,1,false)] 13106808811341 24676670304000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 39 [(31,1,false),(37,1,false)] 380097455528889 715623439977600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 39 [(31,1,false),(37,1,false)] 11022826210337781 20753079760512000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 39 [(31,1,false),(37,1,false)] 319661960099795649 601839313056009600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 639009 1161600 = true := by
  rw [slots]
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 39 [(37,1,false)] 13212789093 25694592000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 39 [(37,1,false)] 409596461883 797335308000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 39 [(37,1,false)] 12697490318373 24718197504000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 39 [(37,1,false)] 393622199869563 766264925580000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 39 [(37,1,false)] 12202288195956453 23754213495936000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 39 [(37,1,false)] 378270934074650043 736380619176972000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 39 [(31,1,false),(37,1,false)] 426219003 802956000 = true := by
  rw [slots]
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 39 [(31,1,false),(37,1,false)] 12360351087 23312489200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 39 [(31,1,false),(37,1,false)] 358450181523 676088952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 39 [(31,1,false),(37,1,false)] 10395055264167 19606606373200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 39 [(31,1,false),(37,1,false)] 301456602660843 568591611588000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 39 [(31,1,false),(37,1,false)] 8742241477164447 16489156762817200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 39 [(31,1,false),(37,1,false)] 253525002837768963 478185546148464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 14697207 26765200 = true := by
  rw [slots]
  refine next_exp block111 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  refine next_exp block120 ?_
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 338035761 615648000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 7774822503 14159952400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 178820917569 325678953600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 4112881104087 7490615981200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 94596265394001 172284167616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2175714104062023 3962535855216400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 50041424393426529 91138324670025600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block101 ?_
  refine next_exp block110 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  refine next_exp block127 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block133 : slots 19 39 [(31,1,false),(37,1,false)] 129718827 244023120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 39 [(31,1,false),(37,1,false)] 3761845983 7084804584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 39 [(31,1,false),(37,1,false)] 109093533507 205467467040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 39 [(31,1,false),(37,1,false)] 3163712471703 5958564678264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 39 [(31,1,false),(37,1,false)] 91747661679387 172798383803760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 39 [(31,1,false),(37,1,false)] 2660682188702223 5011153138443144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 19 39 [(31,1,false),(37,1,false)] 77159783472364467 145323441022985280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 4473063 8134104 = true := by
  rw [slots]
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  refine next_exp block138 ?_
  refine next_exp block139 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block140 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 102880449 187423313 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block141 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2366250327 4311075120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block142 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 54423757521 99155066681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block143 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1251746422983 2280566872584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block144 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 28790167728609 52453038408353 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 662173857758007 1206419883731040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block146 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 15229998728434161 27747657326152841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block147 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 350289970753985703 638196118501854264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block132 ?_
  refine next_exp block140 ?_
  refine next_exp block141 ?_
  refine next_exp block142 ?_
  refine next_exp block143 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  refine next_exp block147 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block149 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 31311441 56941632 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block150 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 720163143 1312030104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block151 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 16563752289 30179064960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block152 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 380966302647 694120866648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block153 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 8762224960881 15964782305472 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block154 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 201531174100263 367189995398424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block155 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 4635217004306049 8445369896536320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block156 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 106609991099039127 194243507622707928 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block148 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  refine next_exp block151 ?_
  refine next_exp block152 ?_
  refine next_exp block153 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block157 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block158 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block159 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block165 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block166 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block167 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2691867376137681 4691382032075321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block168 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 18843071632963767 32839674224527368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block169 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 131901501430746369 229877719571691697 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block62 ?_
  refine next_exp block74 ?_
  refine next_exp block100 ?_
  refine next_exp block131 ?_
  refine next_exp block148 ?_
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block172 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 39123 69888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block173 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 899829 1610336 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block174 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 20696067 37040640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block175 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 476009541 851937632 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block176 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 10948219443 19594568448 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block177 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 251809047189 450675077216 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block178 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 5791608085347 10365526778880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block179 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 133206985962981 238407115917152 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block180 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 3063760677148563 5483363666097408 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block181 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 70466495574416949 126117364320243296 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block171 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1701 2912 = true := by
  rw [slots]
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  refine next_exp block174 ?_
  refine next_exp block175 ?_
  refine next_exp block176 ?_
  refine next_exp block177 ?_
  refine next_exp block178 ?_
  refine next_exp block179 ?_
  refine next_exp block180 ?_
  refine next_exp block181 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block185 : slots 19 39 [(37,1,false)] 246201039 478033920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block186 : slots 19 39 [(37,1,false)] 7632232209 14833990080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block187 : slots 19 39 [(37,1,false)] 236599198479 459868631040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block188 : slots 19 39 [(37,1,false)] 7334575152849 14255942500800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block189 : slots 19 39 [(37,1,false)] 227371829738319 441934232463360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block190 : slots 19 39 [(37,1,false)] 7048526721887889 13699961221302720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block191 : slots 19 39 [(37,1,false)] 218504328378524559 424698797875322880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block184 : slots 19 39 [(31,1,false),(37,1,false)] 7941969 14938560 = true := by
  rw [slots]
  refine next_exp block185 ?_
  refine next_exp block186 ?_
  refine next_exp block187 ?_
  refine next_exp block188 ?_
  refine next_exp block189 ?_
  refine next_exp block190 ?_
  refine next_exp block191 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block193 : slots 19 39 [(37,1,false)] 7139830131 13878918144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block194 : slots 19 39 [(37,1,false)] 221334734061 430680178656 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block195 : slots 19 39 [(37,1,false)] 6861376755891 13351519254528 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block196 : slots 19 39 [(37,1,false)] 212702679432621 413897530606560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block197 : slots 19 39 [(37,1,false)] 6593783062411251 12830823882519552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block198 : slots 19 39 [(37,1,false)] 204407274934748781 397755540791822304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block192 : slots 19 39 [(31,1,false),(37,1,false)] 230317101 433716192 = true := by
  rw [slots]
  refine next_exp block193 ?_
  refine next_exp block194 ?_
  refine next_exp block195 ?_
  refine next_exp block196 ?_
  refine next_exp block197 ?_
  refine next_exp block198 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block199 : slots 19 39 [(31,1,false),(37,1,false)] 6679195929 12578267520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block200 : slots 19 39 [(31,1,false),(37,1,false)] 193696681941 364770256032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block201 : slots 19 39 [(31,1,false),(37,1,false)] 5617203776289 10578337922880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block202 : slots 19 39 [(31,1,false),(37,1,false)] 162898909512381 306771800261472 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block203 : slots 19 39 [(31,1,false),(37,1,false)] 4724068375859049 8896382208080640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block204 : slots 19 39 [(31,1,false),(37,1,false)] 136997982899912421 257995084034836512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block183 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 273861 497952 = true := by
  rw [slots]
  refine next_exp block184 ?_
  refine next_exp block192 ?_
  refine next_exp block199 ?_
  refine next_exp block200 ?_
  refine next_exp block201 ?_
  refine next_exp block202 ?_
  refine next_exp block203 ?_
  refine next_exp block204 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block207 : slots 19 39 [(37,1,false)] 5662623897 11014698240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block209 : slots 19 39 [] 6495029609859 12988394480880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block210 : slots 19 39 [] 240316095564783 480912395647320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block211 : slots 19 39 [] 8891695535896971 17794100438805600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block212 : slots 19 39 [] 328992734828187927 658382058035661960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block208 : slots 19 39 [(37,1,false)] 175541340807 341799854760 = true := by
  rw [slots]
  refine next_exp block209 ?_
  refine next_exp block210 ?_
  refine next_exp block211 ?_
  refine next_exp block212 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block213 : slots 19 39 [(37,1,false)] 5441781565017 10596139706880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block214 : slots 19 39 [(37,1,false)] 168695228515527 328480675122600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block215 : slots 19 39 [(37,1,false)] 5229552083981337 10182901273009920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block216 : slots 19 39 [(37,1,false)] 162116114603421447 315669939807516840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block206 : slots 19 39 [(31,1,false),(37,1,false)] 182665287 344209320 = true := by
  rw [slots]
  refine next_exp block207 ?_
  refine next_exp block208 ?_
  refine next_exp block213 ?_
  refine next_exp block214 ?_
  refine next_exp block215 ?_
  refine next_exp block216 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block217 : slots 19 39 [(31,1,false),(37,1,false)] 5297293323 9993543924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block218 : slots 19 39 [(31,1,false),(37,1,false)] 153621506367 289824247440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block219 : slots 19 39 [(31,1,false),(37,1,false)] 4455023684643 8404914649404 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block220 : slots 19 39 [(31,1,false),(37,1,false)] 129195686854647 243742536306360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block221 : slots 19 39 [(31,1,false),(37,1,false)] 3746674918784763 7068533564358084 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block222 : slots 19 39 [(31,1,false),(37,1,false)] 108653572644758127 204987473377858080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block205 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 6298803 11473644 = true := by
  rw [slots]
  refine next_exp block206 ?_
  refine next_exp block217 ?_
  refine next_exp block218 ?_
  refine next_exp block219 ?_
  refine next_exp block220 ?_
  refine next_exp block221 ?_
  refine next_exp block222 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block223 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 144872469 263914560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block224 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 3332066787 6070055628 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block225 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 76637536101 139611300192 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block226 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1762663330323 3211059925164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block227 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 40541256597429 73854378299520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block228 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 932448901740867 1698650700909708 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block229 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 21446324740039941 39068966120944032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block230 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 493265469020918643 898586220781733484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block182 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 11907 20748 = true := by
  rw [slots]
  refine next_exp block183 ?_
  refine next_exp block205 ?_
  refine next_exp block223 ?_
  refine next_exp block224 ?_
  refine next_exp block225 ?_
  refine next_exp block226 ?_
  refine next_exp block227 ?_
  refine next_exp block228 ?_
  refine next_exp block229 ?_
  refine next_exp block230 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block231 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 83349 145600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block236 : slots 19 39 [] 446362483707 892648673280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block237 : slots 19 39 [] 16515411897159 33051491665920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block238 : slots 19 39 [] 611070240194883 1222928682393600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block239 : slots 19 39 [] 22609598887210671 45248384739317760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block235 : slots 19 39 [(37,1,false)] 12063850911 23490754560 = true := by
  rw [slots]
  refine next_exp block236 ?_
  refine next_exp block237 ?_
  refine next_exp block238 ?_
  refine next_exp block239 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block240 : slots 19 39 [(37,1,false)] 373979378241 728947477440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block241 : slots 19 39 [(37,1,false)] 11593360725471 22598105886720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block242 : slots 19 39 [(37,1,false)] 359394182489601 700542016574400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block243 : slots 19 39 [(37,1,false)] 11141219657177631 21716803247892480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block244 : slots 19 39 [(37,1,false)] 345377809372506561 673220901418752960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block234 : slots 19 39 [(31,1,false),(37,1,false)] 389156481 734086080 = true := by
  rw [slots]
  refine next_exp block235 ?_
  refine next_exp block240 ?_
  refine next_exp block241 ?_
  refine next_exp block242 ?_
  refine next_exp block243 ?_
  refine next_exp block244 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block245 : slots 19 39 [(31,1,false),(37,1,false)] 11285537949 21312965856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block246 : slots 19 39 [(31,1,false),(37,1,false)] 327280600521 618100479360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block247 : slots 19 39 [(31,1,false),(37,1,false)] 9491137415109 17924938370976 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block248 : slots 19 39 [(31,1,false),(37,1,false)] 275242985038161 519823237227840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block249 : slots 19 39 [(31,1,false),(37,1,false)] 7982046566106669 15074873904076896 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block250 : slots 19 39 [(31,1,false),(37,1,false)] 231479350417093401 437171343242699520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block233 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 13419189 24469536 = true := by
  rw [slots]
  refine next_exp block234 ?_
  refine next_exp block245 ?_
  refine next_exp block246 ?_
  refine next_exp block247 ?_
  refine next_exp block248 ?_
  refine next_exp block249 ?_
  refine next_exp block250 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block251 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 308641347 563818892 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block252 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 7098750981 12968854080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block253 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 163271272563 298284663404 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block254 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 3755239268949 6860548277856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block255 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 86370503185827 157792611410252 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block256 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1986521573274021 3629230063455360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block257 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 45689996185302483 83472291460492844 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block232 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 583443 1019564 = true := by
  rw [slots]
  refine next_exp block233 ?_
  refine next_exp block251 ?_
  refine next_exp block252 ?_
  refine next_exp block253 ?_
  refine next_exp block254 ?_
  refine next_exp block255 ?_
  refine next_exp block256 ?_
  refine next_exp block257 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block262 : slots 19 39 [] 3124537385949 6248859402240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block263 : slots 19 39 [] 115607883280113 231372241551360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block264 : slots 19 39 [] 4277491681364181 8560937381068800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block265 : slots 19 39 [] 158267192210474697 316754847543214080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block261 : slots 19 39 [(37,1,false)] 84446956377 164443668480 = true := by
  rw [slots]
  refine next_exp block262 ?_
  refine next_exp block263 ?_
  refine next_exp block264 ?_
  refine next_exp block265 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block266 : slots 19 39 [(37,1,false)] 2617855647687 5102892587520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block267 : slots 19 39 [(37,1,false)] 81153525078297 158194809077760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block268 : slots 19 39 [(37,1,false)] 2515759277427207 4904044220275200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block269 : slots 19 39 [(37,1,false)] 77988537600243417 152025375967395840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block260 : slots 19 39 [(31,1,false),(37,1,false)] 2724095367 5138864640 = true := by
  rw [slots]
  refine next_exp block261 ?_
  refine next_exp block266 ?_
  refine next_exp block267 ?_
  refine next_exp block268 ?_
  refine next_exp block269 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block270 : slots 19 39 [(31,1,false),(37,1,false)] 78998765643 149198370048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block271 : slots 19 39 [(31,1,false),(37,1,false)] 2290964203647 4326924026880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block272 : slots 19 39 [(31,1,false),(37,1,false)] 66437961905763 125480968075008 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block273 : slots 19 39 [(31,1,false),(37,1,false)] 1926700895267127 3638948245470720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block274 : slots 19 39 [(31,1,false),(37,1,false)] 55874325962746683 105529499289946368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block259 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 93934323 171295488 = true := by
  rw [slots]
  refine next_exp block260 ?_
  refine next_exp block270 ?_
  refine next_exp block271 ?_
  refine next_exp block272 ?_
  refine next_exp block273 ?_
  refine next_exp block274 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block275 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2160489429 3946933536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block276 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 49691256867 90786608640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block277 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1142898907941 2088099136032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block278 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 26286674882643 48026287266048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block279 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 604593522300789 1104604614256416 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block280 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 13905651012918147 25405906135034880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block281 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 319829973297117381 584335841112939552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block258 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 4084101 7137312 = true := by
  rw [slots]
  refine next_exp block259 ?_
  refine next_exp block275 ?_
  refine next_exp block276 ?_
  refine next_exp block277 ?_
  refine next_exp block278 ?_
  refine next_exp block279 ?_
  refine next_exp block280 ?_
  refine next_exp block281 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block282 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 28588707 49961548 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block283 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 200120949 349731200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block284 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1400846643 2448118764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block285 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 9805926501 17136831712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block286 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 68641485507 119957822348 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block287 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 480490398549 839704756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block288 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 3363432789843 5877933297964 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block289 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 23544029528901 41145533086112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block290 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 164808206702307 288018731603148 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block291 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1153657446916149 2016131121222400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block292 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 8075602128413043 14112917848557164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block293 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 56529214898891301 98790424939900512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block294 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 395704504292239107 691532974579303948 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block170 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block171 ?_
  refine next_exp block182 ?_
  refine next_exp block231 ?_
  refine next_exp block232 ?_
  refine next_exp block258 ?_
  refine next_exp block282 ?_
  refine next_exp block283 ?_
  refine next_exp block284 ?_
  refine next_exp block285 ?_
  refine next_exp block286 ?_
  refine next_exp block287 ?_
  refine next_exp block288 ?_
  refine next_exp block289 ?_
  refine next_exp block290 ?_
  refine next_exp block291 ?_
  refine next_exp block292 ?_
  refine next_exp block293 ?_
  refine next_exp block294 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block297 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 117369 209856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block298 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2699487 4835432 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block299 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 62088201 111223680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block300 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1428028623 2558153384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block301 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 32844658329 58837536576 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block302 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 755427141567 1353263349992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block303 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 17374824256041 31125057058560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block304 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 399620957888943 715876312355624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block305 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 9191282031445689 16465155184188096 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block306 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 211399486723250847 378698569236334952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block296 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 5103 8744 = true := by
  rw [slots]
  refine next_exp block297 ?_
  refine next_exp block298 ?_
  refine next_exp block299 ?_
  refine next_exp block300 ?_
  refine next_exp block301 ?_
  refine next_exp block302 ?_
  refine next_exp block303 ?_
  refine next_exp block304 ?_
  refine next_exp block305 ?_
  refine next_exp block306 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block310 : slots 19 39 [(37,1,false)] 738603117 1435415040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block311 : slots 19 39 [(37,1,false)] 22896696627 44542722960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block312 : slots 19 39 [(37,1,false)] 709797595437 1380869268480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block313 : slots 19 39 [(37,1,false)] 22003725458547 42806992179600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block314 : slots 19 39 [(37,1,false)] 682115489214957 1327016802424320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block315 : slots 19 39 [(37,1,false)] 21145580165663667 41137520920010640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block316 : slots 19 39 [(37,1,false)] 655512985135573677 1275263148565186560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block309 : slots 19 39 [(31,1,false),(37,1,false)] 23825907 44856720 = true := by
  rw [slots]
  refine next_exp block310 ?_
  refine next_exp block311 ?_
  refine next_exp block312 ?_
  refine next_exp block313 ?_
  refine next_exp block314 ?_
  refine next_exp block315 ?_
  refine next_exp block316 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block317 : slots 19 39 [(31,1,false),(37,1,false)] 690951303 1302340104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block318 : slots 19 39 [(31,1,false),(37,1,false)] 20037587787 37769358240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block319 : slots 19 39 [(31,1,false),(37,1,false)] 581090045823 1095312884184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block320 : slots 19 39 [(31,1,false),(37,1,false)] 16851611328867 31764075136560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block321 : slots 19 39 [(31,1,false),(37,1,false)] 488696728537143 921158180455464 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block322 : slots 19 39 [(31,1,false),(37,1,false)] 14172205127577147 26713587234703680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block323 : slots 19 39 [(31,1,false),(37,1,false)] 410993948699737263 774694029807901944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block308 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 821583 1495224 = true := by
  rw [slots]
  refine next_exp block309 ?_
  refine next_exp block317 ?_
  refine next_exp block318 ?_
  refine next_exp block319 ?_
  refine next_exp block320 ?_
  refine next_exp block321 ?_
  refine next_exp block322 ?_
  refine next_exp block323 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block324 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 18896409 34452453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block325 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 434617407 792468720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block326 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 9996200361 18226842861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block327 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 229912608303 419217448104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block328 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 5287989990969 9642001368693 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block329 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 121623769792287 221766031542240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block330 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2797346705222601 5100618725533821 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block331 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 64338974220119823 117314230687340184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block307 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 35721 62301 = true := by
  rw [slots]
  refine next_exp block308 ?_
  refine next_exp block324 ?_
  refine next_exp block325 ?_
  refine next_exp block326 ?_
  refine next_exp block327 ?_
  refine next_exp block328 ?_
  refine next_exp block329 ?_
  refine next_exp block330 ?_
  refine next_exp block331 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block332 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 250047 437200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block333 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1750329 3061493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block334 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 12252303 21431544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block335 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 85766121 150021901 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block336 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block337 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block338 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block339 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block340 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block341 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 10090298369529 17649948062293 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block342 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 70632088586703 123549636437144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block343 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 494424620106921 864847455061101 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block344 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 3460972340748447 6053932185428800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block345 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 24226806385239129 42377525298002693 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block346 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 169587644696673903 296642677086019944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block295 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block296 ?_
  refine next_exp block307 ?_
  refine next_exp block332 ?_
  refine next_exp block333 ?_
  refine next_exp block334 ?_
  refine next_exp block335 ?_
  refine next_exp block336 ?_
  refine next_exp block337 ?_
  refine next_exp block338 ?_
  refine next_exp block339 ?_
  refine next_exp block340 ?_
  refine next_exp block341 ?_
  refine next_exp block342 ?_
  refine next_exp block343 ?_
  refine next_exp block344 ?_
  refine next_exp block345 ?_
  refine next_exp block346 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block349 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 352107 629760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block350 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 8098461 14510720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block351 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 186264603 333772800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block352 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 4284085869 7676800640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block353 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 98533974987 176566440960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block354 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2266281424701 4061028168320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block355 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 52124472768123 93403647897600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block356 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1198862873666829 2148283901671040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block357 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 27573846094337067 49410529738460160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block358 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 634198460169752541 1136442183984609920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block348 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 15309 26240 = true := by
  rw [slots]
  refine next_exp block349 ?_
  refine next_exp block350 ?_
  refine next_exp block351 ?_
  refine next_exp block352 ?_
  refine next_exp block353 ?_
  refine next_exp block354 ?_
  refine next_exp block355 ?_
  refine next_exp block356 ?_
  refine next_exp block357 ?_
  refine next_exp block358 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block362 : slots 19 39 [(37,1,false)] 2215809351 4307558400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block363 : slots 19 39 [(37,1,false)] 68690089881 133668921600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block364 : slots 19 39 [(37,1,false)] 2129392786311 4143871180800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block365 : slots 19 39 [(37,1,false)] 66011176375641 128460141216000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block366 : slots 19 39 [(37,1,false)] 2046346467644871 3982264512307200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block367 : slots 19 39 [(37,1,false)] 63436740496991001 123450200016134400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block361 : slots 19 39 [(31,1,false),(37,1,false)] 71477721 134611200 = true := by
  rw [slots]
  refine next_exp block362 ?_
  refine next_exp block363 ?_
  refine next_exp block364 ?_
  refine next_exp block365 ?_
  refine next_exp block366 ?_
  refine next_exp block367 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block368 : slots 19 39 [(31,1,false),(37,1,false)] 2072853909 3908211840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block369 : slots 19 39 [(31,1,false),(37,1,false)] 60112763361 113342630400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block370 : slots 19 39 [(31,1,false),(37,1,false)] 1743270137469 3286940768640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block371 : slots 19 39 [(31,1,false),(37,1,false)] 50554833986601 95321286777600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block372 : slots 19 39 [(31,1,false),(37,1,false)] 1466090185611429 2764317321037440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block373 : slots 19 39 [(31,1,false),(37,1,false)] 42516615382731441 80165202314572800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block360 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2464749 4487040 = true := by
  rw [slots]
  refine next_exp block361 ?_
  refine next_exp block368 ?_
  refine next_exp block369 ?_
  refine next_exp block370 ?_
  refine next_exp block371 ?_
  refine next_exp block372 ?_
  refine next_exp block373 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block374 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 56689227 103388880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block375 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1303852221 2378131200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block376 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 29988601083 54697204560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block377 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 689737824909 1258035891840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block378 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 15863969972907 28934825699280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block379 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 364871309376861 665500991270400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block380 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 8392040115667803 15306522799406160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block381 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 193016922660359469 352050024386528640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block359 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 107163 186960 = true := by
  rw [slots]
  refine next_exp block360 ?_
  refine next_exp block374 ?_
  refine next_exp block375 ?_
  refine next_exp block376 ?_
  refine next_exp block377 ?_
  refine next_exp block378 ?_
  refine next_exp block379 ?_
  refine next_exp block380 ?_
  refine next_exp block381 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block382 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 750141 1312000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block383 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 5250987 9187280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block384 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 36756909 64314240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block385 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 257298363 450202960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block386 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1801088541 3151424000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block387 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 12607619787 22059971280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block388 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 88253338509 154419802240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block389 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 617773369563 1080938618960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block390 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 4324413586941 7566570336000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block391 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 30270895108587 52965992355280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block392 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 211896265760109 370761946490240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block393 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1483273860320763 2595333625434960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block394 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 10382917022245341 18167335378048000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block395 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 72680419155717387 127171347646339280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block396 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 508762934090021709 890199433524378240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block347 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2187 3280 = true := by
  rw [slots]
  refine next_exp block348 ?_
  refine next_exp block359 ?_
  refine next_exp block382 ?_
  refine next_exp block383 ?_
  refine next_exp block384 ?_
  refine next_exp block385 ?_
  refine next_exp block386 ?_
  refine next_exp block387 ?_
  refine next_exp block388 ?_
  refine next_exp block389 ?_
  refine next_exp block390 ?_
  refine next_exp block391 ?_
  refine next_exp block392 ?_
  refine next_exp block393 ?_
  refine next_exp block394 ?_
  refine next_exp block395 ?_
  refine next_exp block396 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block398 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 45927 78728 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block402 : slots 19 39 [(37,1,false)] 6647428053 12923988480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block403 : slots 19 39 [(37,1,false)] 206070269643 401047517520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block404 : slots 19 39 [(37,1,false)] 6388178358933 12432876917760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block405 : slots 19 39 [(37,1,false)] 198033529126923 385419588325200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block406 : slots 19 39 [(37,1,false)] 6139039402934613 11948007641955840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block407 : slots 19 39 [(37,1,false)] 190310221490973003 370388237304505680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block401 : slots 19 39 [(31,1,false),(37,1,false)] 214433163 403874640 = true := by
  rw [slots]
  refine next_exp block402 ?_
  refine next_exp block403 ?_
  refine next_exp block404 ?_
  refine next_exp block405 ?_
  refine next_exp block406 ?_
  refine next_exp block407 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block408 : slots 19 39 [(31,1,false),(37,1,false)] 6218561727 11725827048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block409 : slots 19 39 [(31,1,false),(37,1,false)] 180338290083 340062446880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block410 : slots 19 39 [(31,1,false),(37,1,false)] 5229810412407 9861824422008 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block411 : slots 19 39 [(31,1,false),(37,1,false)] 151664501959803 285992921700720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block412 : slots 19 39 [(31,1,false),(37,1,false)] 4398270556834287 8293794742783368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block413 : slots 19 39 [(31,1,false),(37,1,false)] 127549846148194323 240520047554180160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block400 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 7394247 13462488 = true := by
  rw [slots]
  refine next_exp block401 ?_
  refine next_exp block408 ?_
  refine next_exp block409 ?_
  refine next_exp block410 ?_
  refine next_exp block411 ?_
  refine next_exp block412 ?_
  refine next_exp block413 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block414 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 170067681 310198161 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block415 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 3911556663 7135118640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block416 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 89965803249 164108289657 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block417 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 2069213474727 3774491223048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block418 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 47591909918721 86813298691041 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block419 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1094613928130583 1996705870454880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block420 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 25176120347003409 45924235021023177 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block421 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 579050767981078407 1056257405484094008 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block399 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 321489 560937 = true := by
  rw [slots]
  refine next_exp block400 ?_
  refine next_exp block414 ?_
  refine next_exp block415 ?_
  refine next_exp block416 ?_
  refine next_exp block417 ?_
  refine next_exp block418 ?_
  refine next_exp block419 ?_
  refine next_exp block420 ?_
  refine next_exp block421 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block422 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2250423 3936400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block423 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 15752961 27564641 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block424 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 110270727 192962328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block425 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 771895089 1350746137 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block426 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 5403265623 9455232800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block427 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 37822859361 66186639441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block428 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 264760015527 463306485928 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block429 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1853320108689 3243145411337 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block430 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 12973240760823 22702017889200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block431 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 90812685325761 158914125234241 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block432 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 635688797280327 1112398876649528 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block433 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 4449821580962289 7786792136556537 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block434 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 31148751066736023 54507544955905600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block435 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 218041257467152161 381552814691349041 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block397 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 6561 9841 = true := by
  rw [slots]
  refine next_exp block398 ?_
  refine next_exp block399 ?_
  refine next_exp block422 ?_
  refine next_exp block423 ?_
  refine next_exp block424 ?_
  refine next_exp block425 ?_
  refine next_exp block426 ?_
  refine next_exp block427 ?_
  refine next_exp block428 ?_
  refine next_exp block429 ?_
  refine next_exp block430 ?_
  refine next_exp block431 ?_
  refine next_exp block432 ?_
  refine next_exp block433 ?_
  refine next_exp block434 ?_
  refine next_exp block435 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block437 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 137781 236192 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block440 : slots 19 39 [(31,1,false),(37,1,false)] 643299489 1211664960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block441 : slots 19 39 [(31,1,false),(37,1,false)] 18655685181 35178672672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block442 : slots 19 39 [(31,1,false),(37,1,false)] 541014870249 1020221896320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block443 : slots 19 39 [(31,1,false),(37,1,false)] 15689431237221 29586475382112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block444 : slots 19 39 [(31,1,false),(37,1,false)] 454993505879409 858007826470080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block445 : slots 19 39 [(31,1,false),(37,1,false)] 13194811670502861 24882227008021152 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block446 : slots 19 39 [(31,1,false),(37,1,false)] 382649538444582969 721584583273002240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block439 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 22182741 40388832 = true := by
  rw [slots]
  refine next_exp block440 ?_
  refine next_exp block441 ?_
  refine next_exp block442 ?_
  refine next_exp block443 ?_
  refine next_exp block444 ?_
  refine next_exp block445 ?_
  refine next_exp block446 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block447 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 510203043 930626004 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block448 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 11734669989 21406080960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block449 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 269897409747 492341544948 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block450 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 6207640424181 11323857216672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block451 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 142775729756163 260448717666324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block452 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 3283841784391749 5990320508008320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block453 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 75528361041010227 137777371685874228 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block438 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 964467 1682868 = true := by
  rw [slots]
  refine next_exp block439 ?_
  refine next_exp block447 ?_
  refine next_exp block448 ?_
  refine next_exp block449 ?_
  refine next_exp block450 ?_
  refine next_exp block451 ?_
  refine next_exp block452 ?_
  refine next_exp block453 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block454 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 6751269 11809600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block455 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 47258883 82696724 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block456 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 330812181 578906592 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block457 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2315685267 4052375668 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block458 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 16209796869 28366659200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block459 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 113468578083 198566643924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block460 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 794280046581 1389966536992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block461 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 5559960326067 9729765788468 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block462 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 38919722282469 68108360548800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block463 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 272438055977283 476758523871124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block464 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1907066391840981 3337309667127392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block465 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 13349464742886867 23361167669921268 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block466 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 93446253200208069 163528173689478400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block467 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 654123772401456483 1144697215826378324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block436 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 19683 29524 = true := by
  rw [slots]
  refine next_exp block437 ?_
  refine next_exp block438 ?_
  refine next_exp block454 ?_
  refine next_exp block455 ?_
  refine next_exp block456 ?_
  refine next_exp block457 ?_
  refine next_exp block458 ?_
  refine next_exp block459 ?_
  refine next_exp block460 ?_
  refine next_exp block461 ?_
  refine next_exp block462 ?_
  refine next_exp block463 ?_
  refine next_exp block464 ?_
  refine next_exp block465 ?_
  refine next_exp block466 ?_
  refine next_exp block467 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block469 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 413343 708584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block472 : slots 19 39 [(31,1,false),(37,1,false)] 1929898467 3635035920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block473 : slots 19 39 [(31,1,false),(37,1,false)] 55967055543 105537209544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block474 : slots 19 39 [(31,1,false),(37,1,false)] 1623044610747 3060700244640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block475 : slots 19 39 [(31,1,false),(37,1,false)] 47068293711663 88760428262424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block476 : slots 19 39 [(31,1,false),(37,1,false)] 1364980517638227 2574052540778160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block477 : slots 19 39 [(31,1,false),(37,1,false)] 39584435011508583 74647523803734504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block471 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 66548223 121167864 = true := by
  rw [slots]
  refine next_exp block472 ?_
  refine next_exp block473 ?_
  refine next_exp block474 ?_
  refine next_exp block475 ?_
  refine next_exp block476 ?_
  refine next_exp block477 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block478 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 1530609129 2791909533 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block479 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 35204009967 64218967920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block480 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 809692229241 1477041310821 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block481 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 18622921272543 33971955197544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block482 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 428327189268489 781354974592173 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block483 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 9851525353175247 17971164420668640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block484 : slots 19 39 [(29,1,false),(31,1,false),(37,1,false)] 226585083123030681 413336781680427381 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block470 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2893401 5048661 = true := by
  rw [slots]
  refine next_exp block471 ?_
  refine next_exp block478 ?_
  refine next_exp block479 ?_
  refine next_exp block480 ?_
  refine next_exp block481 ?_
  refine next_exp block482 ?_
  refine next_exp block483 ?_
  refine next_exp block484 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block485 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 20253807 35429200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block486 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 141776649 248092973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block487 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 992436543 1736739384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block488 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 6947055801 12157264261 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block489 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 48629390607 85100938400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block490 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 340405734249 595706657373 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block491 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2382840139743 4169946690184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block492 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 16679880978201 29189626919861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block493 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 116759166847407 204327388527600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block494 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 817314167931849 1430291719781773 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block495 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 5721199175522943 10012042038560984 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block496 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 40048394228660601 70084294270015461 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block497 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 280338759600624207 490590059890196800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block468 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 59049 88573 = true := by
  rw [slots]
  refine next_exp block469 ?_
  refine next_exp block470 ?_
  refine next_exp block485 ?_
  refine next_exp block486 ?_
  refine next_exp block487 ?_
  refine next_exp block488 ?_
  refine next_exp block489 ?_
  refine next_exp block490 ?_
  refine next_exp block491 ?_
  refine next_exp block492 ?_
  refine next_exp block493 ?_
  refine next_exp block494 ?_
  refine next_exp block495 ?_
  refine next_exp block496 ?_
  refine next_exp block497 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block499 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1240029 2125760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block500 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 8680203 15146040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block501 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 60761421 106288000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block502 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 425329947 744281720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block503 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2977309629 5210237760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block504 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 20841167403 36471930040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block505 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 145888171821 255303776000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block506 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1021217202747 1787126697720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block507 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 7148520419229 12509887149760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block508 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 50039642934603 87569210314040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block509 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 350277500542221 612984472464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block510 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2451942503795547 4290891307513720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block511 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 17163597526568829 30036239152861760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block512 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 120145182685981803 210253674070298040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block498 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 177147 265720 = true := by
  rw [slots]
  refine next_exp block499 ?_
  refine next_exp block500 ?_
  refine next_exp block501 ?_
  refine next_exp block502 ?_
  refine next_exp block503 ?_
  refine next_exp block504 ?_
  refine next_exp block505 ?_
  refine next_exp block506 ?_
  refine next_exp block507 ?_
  refine next_exp block508 ?_
  refine next_exp block509 ?_
  refine next_exp block510 ?_
  refine next_exp block511 ?_
  refine next_exp block512 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block514 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 3720087 6377288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block515 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 26040609 45438177 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block516 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 182284263 318864400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block517 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1275989841 2232847961 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block518 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 8931928887 15630732888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block519 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 62523502209 109415927377 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block520 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 437664515463 765912288800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block521 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 3063651608241 5361386818761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block522 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 21445561257687 37529708528488 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block523 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 150118928803809 262707960496577 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block524 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1050832501626663 1838955724273200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block525 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 7355827511386641 12872690070709561 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block526 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 51490792579706487 90108830495764088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block527 : slots 19 39 [(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 360435548057945409 630761813471145777 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block513 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 531441 797161 = true := by
  rw [slots]
  refine next_exp block514 ?_
  refine next_exp block515 ?_
  refine next_exp block516 ?_
  refine next_exp block517 ?_
  refine next_exp block518 ?_
  refine next_exp block519 ?_
  refine next_exp block520 ?_
  refine next_exp block521 ?_
  refine next_exp block522 ?_
  refine next_exp block523 ?_
  refine next_exp block524 ?_
  refine next_exp block525 ?_
  refine next_exp block526 ?_
  refine next_exp block527 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block528 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1594323 2391484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block529 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block530 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block531 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block532 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block533 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block534 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block535 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block536 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block537 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block538 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block539 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block540 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block541 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block542 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block543 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block544 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block545 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block546 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block547 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1853020188851841 2779530283277761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block548 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 5559060566555523 8338590849833284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block549 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 16677181699666569 25015772549499853 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block550 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 50031545098999707 75047317648499560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block551 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 150094635296999121 225141952945498681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block552 : slots 19 39 [(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 450283905890997363 675425858836496044 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all316 : slots 19 39 [(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block61 ?_
  refine next_exp block170 ?_
  refine next_exp block295 ?_
  refine next_exp block347 ?_
  refine next_exp block397 ?_
  refine next_exp block436 ?_
  refine next_exp block468 ?_
  refine next_exp block498 ?_
  refine next_exp block513 ?_
  refine next_exp block528 ?_
  refine next_exp block529 ?_
  refine next_exp block530 ?_
  refine next_exp block531 ?_
  refine next_exp block532 ?_
  refine next_exp block533 ?_
  refine next_exp block534 ?_
  refine next_exp block535 ?_
  refine next_exp block536 ?_
  refine next_exp block537 ?_
  refine next_exp block538 ?_
  refine next_exp block539 ?_
  refine next_exp block540 ?_
  refine next_exp block541 ?_
  refine next_exp block542 ?_
  refine next_exp block543 ?_
  refine next_exp block544 ?_
  refine next_exp block545 ?_
  refine next_exp block546 ?_
  refine next_exp block547 ?_
  refine next_exp block548 ?_
  refine next_exp block549 ?_
  refine next_exp block550 ?_
  refine next_exp block551 ?_
  refine next_exp block552 ?_
  exact max_exp (by decide +kernel)

end FillExcess

open FillExcess

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys hx _ n hn hw hd
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  obtain ⟨⟨p,a⟩,⟨q,b⟩,rfl⟩ := List.length_eq_two.mp hl
  change 39 ≤ p ∧ 2 < p ∧ p.Prime ∧ Odd p ∧ 0 < a ∧
    p+2 ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < b ∧ True at hy
  obtain ⟨kp,_,hp,_,ha,pq,_,hq,_,hb,_⟩ := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^t1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (37:ℕ)^t5
  have eq : n = X * p^a * q^b := by
    change (3:ℕ)^t0 * ((7:ℕ)^t1 * ((23:ℕ)^t2 * ((29:ℕ)^t3 * ((31:ℕ)^t4 * ((37:ℕ)^t5 * (p^a * (q^b * 1))))))) = _
    simp only [X,← Nat.mul_assoc,Nat.mul_one,Nat.one_mul]
  rw [eq] at hn hw hd
  have hp' : 39 ≤ p^a := kp.trans (by simpa using Nat.pow_le_pow_right hp.pos ha)
  have hq' : 39 ≤ q^b := (show 39 ≤ q by omega).trans
    (by simpa using Nat.pow_le_pow_right hq.pos hb)
  have b6 : X*(39*39) < lim := by
    rw [Nat.mul_assoc] at hn
    exact (Nat.mul_le_mul_left X (Nat.mul_le_mul hp' hq')).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all316 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=37) (r:=1) (by decide) tab5 le5 (by simp) b6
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
  have hp5 : Nat.Prime 37 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=37) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 144594261) res3 (by decide : 0 < (144594261:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 7) dm0 res7 po0 (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 37) dm4 res37 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 7 1 t1 le1,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 37 1 t5 le5]
    convert den5 using 1
    ring
  exact solve hp hq (by omega) kp (by omega) ha hb (by decide) (by unfold X; positivity)
    (cop p hp kp) (cop q hq (by omega)) su6 full (pick_two tab6) hn hw hd
