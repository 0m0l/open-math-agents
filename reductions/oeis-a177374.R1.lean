import OMAStatements.S_oeis_a177374
import Mathlib

-- Reduction oeis-a177374.R1
-- Credit: @para1lel
/-!
Discard the six least significant decimal places of F(n). The next k places,
read as a zero-padded word, have an exact distribution. On every interval of
1500000 · 10^k consecutive indices, each word occurs exactly 1500000 times
(`uniform`). Thus only 1500000 · 9^k positions survive this digit test
(`avoid_count`). The proof computes the increment of F(n) under translation
by 15000 · 10^r to first order. Its normalized coefficient modulo 40 has
period twelve. On each class a multiplier 25, 50 or 100 makes the relevant
increment a unit times 10^(6+r), giving a permutation of whole words.

The two remaining hypotheses control two adjacent blocks above the tested
word. H1 bounds the sum of the two marginal means and H2 bounds the mean
of the product after subtracting one from each weight. A single exception
would already exceed the resulting bound for the sum of products.

Independently, `initial` verifies indices 143 through 1500000 inclusive
by fast doubling and recurrence modulo 10^129, testing three digits at once.
-/
namespace OMA.R_oeis_a177374_R1
open Finset

/-- A marginal estimate on the two adjacent blocks. -/
def H1 : Prop :=
  ∀ k q : ℕ, 1 ≤ q → q ≤ 9 →
    let L := 1500000 * 10^k
    let w := 200 + 25*k
    let X := fun j => Nat.fib (q*L+j) / 10^6
    let S := (Finset.range L).filter fun j => 8 ∉ Nat.digits 10 (X j % 10^k)
    let W := fun d j => (4096:ℝ) * 3^k *
      (1/2:ℝ)^((Nat.digits 10 (X j / 10^d % 10^w)).count 8)
    ∑ j ∈ S, (W k j + W (k+w) j) ≤ 2*(S.card:ℝ)

/-- A one-sided bound on the centered product for the same blocks. -/
def H2 : Prop :=
  ∀ k q : ℕ, 1 ≤ q → q ≤ 9 →
    let L := 1500000 * 10^k
    let w := 200 + 25*k
    let X := fun j => Nat.fib (q*L+j) / 10^6
    let S := (Finset.range L).filter fun j => 8 ∉ Nat.digits 10 (X j % 10^k)
    let W := fun d j => (4096:ℝ) * 3^k *
      (1/2:ℝ)^((Nat.digits 10 (X j / 10^d % 10^w)).count 8)
    ∑ j ∈ S, (W k j - 1) * (W (k+w) j - 1) ≤ 4*(S.card:ℝ)

open Nat (fib)

private def fast : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,1)
  | k+1, n =>
    let (a,b) := fast k (n/2)
    let c := a*(2*b-a)
    let d := b^2+a^2
    if n%2 = 0 then (c,d) else (d,c+d)

private lemma fast_eq (k n : ℕ) (h : n < 2^k) : fast k n = (fib n,fib (n+1)) := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at h; simp [show n=0 by omega,fast]
  | succ k ih =>
    rw [pow_succ] at h
    rw [fast,ih _ (show n/2 < 2^k by omega)]
    dsimp only
    rw [←Nat.fib_two_mul,←Nat.fib_two_mul_add_one]
    split
    · rw [show 2*(n/2)=n by omega]
    · rw [←Nat.fib_add_two,show 2*(n/2)+2=n+1 by omega,show 2*(n/2)+1=n by omega]

private def Jump (p e a b : ℕ) := ∀ n : ℕ,
    fib (n+p) = fib n + e*(a*fib n+b*fib (n+1))

private lemma start : ∃ a b, Jump 15000 10000 a b ∧ a ≡ 31 [MOD 40] ∧ b ≡ 18 [MOD 40] := by
  have ha : fib 14999 = 1+10000*((fib 14999-1)/10000) ∧
      (fib 14999-1)/10000 ≡ 31 [MOD 40] := by
    rw [←show (fast 14 14999).1 = fib 14999 by rw [fast_eq _ _ (by decide)]]
    decide +kernel
  have hb : fib 15000 = 10000*(fib 15000/10000) ∧ fib 15000/10000 ≡ 18 [MOD 40] := by
    rw [←show (fast 14 15000).1 = fib 15000 by rw [fast_eq _ _ (by decide)]]
    decide +kernel
  refine ⟨_,_,?_,ha.2,hb.2⟩
  intro n
  rw [show n+15000=n+14999+1 by rfl,Nat.fib_add,ha.1,show 14999+1=15000 by rfl,hb.1]
  ring

private lemma iterate_jump {p e a b : ℕ} (h : Jump p e a b) (j : ℕ) :
    ∃ x y, Jump (p*j) e x y ∧ x ≡ j*a [MOD e] ∧ y ≡ j*b [MOD e] := by
  induction j with
  | zero => exact ⟨0,0,by intro n; simp,by simp [Nat.ModEq],by simp [Nat.ModEq]⟩
  | succ j ih =>
    obtain ⟨x,y,hx,hxa,hyb⟩ := ih
    refine ⟨x+a+e*(a*x+b*y),y+b+e*(a*y+b*(x+y)),?_,?_,?_⟩
    · intro n
      rw [mul_add,mul_one,←add_assoc,h (n+p*j),show n+p*j+1=n+1+p*j by omega,
          hx n,hx (n+1),Nat.fib_add_two]
      ring
    · unfold Nat.ModEq at *
      rw [Nat.add_mul_mod_self_left,add_mul,one_mul]
      exact Nat.ModEq.add_right _ hxa
    · unfold Nat.ModEq at *
      rw [Nat.add_mul_mod_self_left,add_mul,one_mul]
      exact Nat.ModEq.add_right _ hyb

private def P (k : ℕ) := 15000 * 10^k
private def E (k : ℕ) := 10000 * 10^k

private lemma ten_step {x a e : ℕ} (hd : 400 ∣ e) (h : x ≡ 10*a [MOD e]) :
    ∃ y, x = 10*y ∧ y ≡ a [MOD 40] := by
  have hx : x ≡ 10*a [MOD 10*40] := h.of_dvd hd
  have hx' : 10 ∣ x := Nat.modEq_zero_iff_dvd.mp ((hx.of_mul_right 40).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨y,rfl⟩ := hx'
  exact ⟨y,rfl,Nat.ModEq.mul_left_cancel' (by decide) hx⟩

private lemma jump (k : ℕ) : ∃ a b, Jump (P k) (E k) a b ∧ a ≡ 31 [MOD 40] ∧ b ≡ 18 [MOD 40] := by
  induction k with
  | zero => simpa [P,E] using start
  | succ k ih =>
    obtain ⟨a,b,h,ha,hb⟩ := ih
    obtain ⟨x,y,hh,hx,hy⟩ := iterate_jump h 10
    have hd : 400 ∣ E k := dvd_mul_of_dvd_left (by decide) _
    obtain ⟨s,rfl,hs⟩ := ten_step hd hx
    obtain ⟨t,rfl,ht⟩ := ten_step hd hy
    refine ⟨s,t,?_,hs.trans ha,ht.trans hb⟩
    intro n
    rw [show P (k+1) = P k*10 by simp [P,pow_succ,mul_assoc],hh,
      show E (k+1) = E k*10 by simp [E,pow_succ,mul_assoc]]
    ring

private def slope (n : ℕ) := 31*fib n + 18*fib (n+1)

private lemma cycle (n : ℕ) : slope (n+12) ≡ slope n [MOD 40] := by
  have h (i : ℕ) : slope (i+2) = slope i + slope (i+1) := by
    unfold slope
    rw [show i+2+1=i+1+2 by omega,Nat.fib_add_two (n:=i+1),Nat.fib_add_two (n:=i)]
    ring
  induction n using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more n a b =>
    rw [show n+2+12=n+12+2 by omega,h (n+12),h n]
    rw [show n+12+1=n+1+12 by omega]
    exact a.add b

private lemma repeat_cycle (n j : ℕ) : slope (n+12*j) ≡ slope n [MOD 40] := by
  induction j with
  | zero => simpa only [mul_zero,add_zero] using (Nat.ModEq.refl (n:=40) (slope n))
  | succ j h => rw [mul_add,mul_one,← add_assoc]; exact (cycle _).trans h

private def Route (n t u : ℕ) :=
    t ∣ 100 ∧ 1000 ∣ 40*t ∧ Nat.Coprime 10 u ∧ slope n * t ≡ 100*u [MOD 1000]

private lemma keep {n t u : ℕ} (h : Route n t u) {m : ℕ} (hm : slope m ≡ slope n [MOD 40]) :
    Route m t u := ⟨h.1,h.2.1,h.2.2.1,((hm.mul_right' t).of_dvd h.2.1).trans h.2.2.2⟩

private lemma choose_route (n : ℕ) : ∃ t u : ℕ, Route n t u := by
  let t := fun i => if slope i % 2 = 1 then 100 else if slope i % 4 = 2 then 50 else 25
  let u := fun i => (slope i * t i / 100)%10
  have h : ∀ i : Fin 12, Route i.val (t i.val) (u i.val) := by
    unfold Route
    decide +kernel
  have hh := repeat_cycle (n%12) (n/12)
  rw [Nat.mod_add_div] at hh
  exact ⟨_,_,keep (h ⟨n%12,Nat.mod_lt _ (by decide)⟩) hh⟩

private lemma after_shift {n t u : ℕ} (h : Route n t u) (k j : ℕ) : Route (n+P k*j) t u := by
  apply keep h
  rw [show P k*j = 12*(1250*10^k*j) by unfold P; ring]
  exact repeat_cycle _ _

private lemma translated {n t u : ℕ} (h : Route n t u) (k j : ℕ) :
    fib (n+P k*(j*t)) ≡ fib n + 10^(k+6)*(u*j) [MOD 10^(k+6)*10] := by
  obtain ⟨a,b,hj,ha,hb⟩ := jump k
  obtain ⟨x,y,hh,hx,hy⟩ := iterate_jump hj (j*t)
  have hd : 1000 ∣ E k := dvd_mul_of_dvd_left (by decide) _
  have hs : a*fib n+b*fib (n+1) ≡ slope n [MOD 40] := (ha.mul_right _).add (hb.mul_right _)
  have hu := (((hs.mul_right' t).of_dvd h.2.1).trans h.2.2.2).mul_left j
  have hv : x*fib n+y*fib (n+1) ≡ 100*(u*j) [MOD 1000] := by
    refine (((hx.of_dvd hd).mul_right _).add ((hy.of_dvd hd).mul_right _)).trans ?_
    convert hu using 1 <;> ring
  rw [hh,show 10^(k+6) = E k * 100 by unfold E;rw [pow_add];ring,mul_assoc (E k) 100 10,
      mul_assoc (E k) 100 (u*j)]
  exact (hv.mul_left' (E k)).add_left _

private def offset (t j : ℕ) := P 0 * (j*t)
private def word (k x : ℕ) := x / 10^6 % 10^k

private lemma periods {n t u : ℕ} (h : Route n t u) (j k : ℕ)
    (he : fib (n+offset t j) ≡ fib n [MOD 10^(k+6)]) : 10^k ∣ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+6=k+6+1 by omega,pow_succ] at he
    obtain ⟨s,rfl⟩ := ih (he.of_mul_right 10)
    rw [show offset t (10^k*s) = P k * (s*t) by simp [offset,P,mul_assoc]] at he
    have hh := (translated h k s).symm.trans he
    conv_rhs at hh => rw [←add_zero (fib n),←mul_zero (10^(k+6)),←mul_zero u]
    have hu : u*s ≡ u*0 [MOD 10] := Nat.ModEq.mul_left_cancel' (by positivity : 10^(k+6)≠0)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hh)
    have hs : 10 ∣ s := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime h.2.2.1 hu)
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ hs

private lemma word_eq {k x y : ℕ} (hs : x ≡ y [MOD 10^6]) (he : word k x = word k y) :
    x ≡ y [MOD 10^(k+6)] := by
  have hu : x/10^6 ≡ y/10^6 [MOD 10^k] := he
  rw [add_comm k,pow_add]
  have hh := (hu.mul_left' (10^6)).add
    (show x%10^6 ≡ y%10^6 [MOD 10^6 * 10^k] by rw [show x%10^6=y%10^6 from hs])
  rw [Nat.div_add_mod,Nat.div_add_mod] at hh
  exact hh

private lemma unique_word {n t u : ℕ} (h : Route n t u) {k a b : ℕ} (hb : b < 10^k)
    (hab : a ≤ b) (he : word k (fib (n+offset t a)) = word k (fib (n+offset t b))) : a = b := by
  let m := n+offset t a
  have hr : Route m t u := after_shift h 0 (a*t)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [show n+offset t (a+j) = m+offset t j by unfold m offset;ring] at he
  have hl : fib (m+offset t j) ≡ fib m [MOD 10^6] := by
    refine ((translated hr 0 j).of_mul_right 10).trans ?_
    rw [add_comm (fib m)]
    exact Nat.ModEq.modulus_mul_add
  have hj := periods hr j k (word_eq hl he.symm)
  have hj' : j = 0 := by
    by_contra hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hj
    omega
  omega

private lemma row_sum {n t u : ℕ} (h : Route n t u) (k : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (10^k), f (word k (fib (n + offset t j))) = ∑ i ∈ range (10^k), f i := by
  let g := fun j => word k (fib (n + offset t j))
  have hin : Set.InjOn g ↑(range (10^k)) := by
    intro a ha b hb he
    rcases le_total a b with h'|h'
    · exact unique_word h (mem_range.mp hb) h' he
    · exact (unique_word h (mem_range.mp ha) h' he.symm).symm
  have he : (range (10^k)).image g = range (10^k) := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun _ _ => mem_range.mpr (Nat.mod_lt _
      (show 0 < 10^k by positivity)))) ?_
    rw [card_image_of_injOn hin]
  exact (sum_image (f:=f) hin).symm.trans (congrArg (fun S => ∑ i ∈ S, f i) he)

private lemma groups (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [add_mul,one_mul,sum_range_add,ih,sum_range_succ]

private lemma rows (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i+a*j) := by
  rw [mul_comm a b,groups,sum_comm]
  simp only [mul_comm a,add_comm]

private lemma class_sum (n k : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (100 * 10^k), f (word k (fib (n+P 0*j))) = 100 * ∑ i ∈ range (10^k), f i := by
  obtain ⟨t,u,h⟩ := choose_route n
  obtain ⟨q,hq⟩ := h.1
  rw [hq,mul_assoc,rows]
  refine (sum_const_nat (m:=q * ∑ i ∈ range (10^k), f i) ?_).trans (by rw [card_range,mul_assoc])
  intro r _
  rw [groups]
  refine (sum_const_nat (m:=∑ i ∈ range (10^k), f i) ?_).trans (by rw [card_range])
  intro s _
  have hh := row_sum (after_shift h 0 (r+t*(s*10^k))) k f
  refine Eq.trans (sum_congr rfl ?_) hh
  intro i _
  exact congrArg (fun z => f (word k (fib z))) (by unfold offset;ring)

/-- On every interval of 1500000 · 10^k indices the k decimal places immediately
above the six units places are uniform, with zero padding on the left. -/
theorem uniform (x k : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range (1500000 * 10^k), f (fib (x+j) / 10^6 % 10^k) =
      1500000 * ∑ i ∈ range (10^k), f i := by
  change ∑ j ∈ range (1500000 * 10^k), f (word k (fib (x+j))) = _
  rw [show 1500000 * 10^k = 15000 * (100 * 10^k) by ring,rows]
  refine (sum_const_nat (m:=100 * ∑ i ∈ range (10^k), f i) ?_).trans (by rw [card_range,←mul_assoc];rfl)
  intro i _
  simp only [←add_assoc]
  exact class_sum (x+i) k f

private lemma peel (x : ℕ) : 8 ∈ Nat.digits 10 x ↔ x%10 = 8 ∨ 8 ∈ Nat.digits 10 (x/10) := by
  by_cases h : x = 0
  · simp [h]
  rw [Nat.digits_eq_cons_digits_div (by decide) h,List.mem_cons,eq_comm (a:=8)]

private lemma from_high {x k : ℕ} (h : 8 ∈ Nat.digits 10 (x/10^k)) : 8 ∈ Nat.digits 10 x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,←Nat.div_div_eq_div_mul] at h
    exact ih ((peel _).mpr (Or.inr h))

private lemma from_low {x k : ℕ} (h : 8 ∈ Nat.digits 10 (x%10^k)) : 8 ∈ Nat.digits 10 x := by
  induction k generalizing x with
  | zero => simp [Nat.mod_one] at h
  | succ k ih =>
    rw [pow_succ',peel,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self] at h
    exact (peel _).mpr (h.imp_right ih)

private lemma from_word {x k d : ℕ} (h : 8 ∈ Nat.digits 10 (x/10^d%10^k)) : 8 ∈ Nat.digits 10 x :=
  from_high (from_low h)

private def miss (n : ℕ) : ℕ := if 8 ∈ Nat.digits 10 n then 0 else 1

private lemma miss_sum (k : ℕ) : ∑ i ∈ range (10^k), miss i = 9^k := by
  induction k with
  | zero => simp [miss]
  | succ k ih =>
    rw [pow_succ,groups,pow_succ,←ih,sum_mul]
    refine sum_congr rfl ?_
    intro i _
    have h (j : ℕ) (hj : j < 10) : miss (i*10+j) = if j=8 then 0 else miss i := by
      have hx : 8 ∈ Nat.digits 10 (i*10+j) ↔ j=8 ∨ 8 ∈ Nat.digits 10 i := by
        rw [peel,add_comm (i*10),Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (by decide),
          Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,zero_add]
      by_cases e : j = 8
      · unfold miss
        rw [if_pos (hx.mpr (Or.inl e)),if_pos e]
      · simp only [miss,hx,e,false_or,if_false]
    refine (sum_congr rfl (fun j hj => h j (mem_range.mp hj))).trans ?_
    simp only [sum_range_succ,sum_range_zero]
    norm_num
    ring

theorem avoid_count (x k : ℕ) :
    ((range (1500000 * 10^k)).filter fun j => 8 ∉ Nat.digits 10 (fib (x+j)/10^6%10^k)).card =
      1500000 * 9^k := by
  rw [←miss_sum,←uniform x k miss,card_filter]
  apply sum_congr rfl
  intro i _
  simp [miss,ite_not]

private def mask : ℕ :=
  2689227807678172177827161299572599362987096759251741308544966304516733021268836445337790170553473045729319189244990764499205021741631201322299056466487314288286085692894889896546482736218828383286410771193481900041588189843149988249975516618668281888230741375422464339940504442869993858217364347420928

private def found : ℕ → ℕ → Bool
  | 0, _ => false
  | j+1, x => if (mask >>> (x%1000))%2 = 1 then true else found j (x/1000)

set_option maxRecDepth 5000 in
private lemma found_ok {k x : ℕ} (h : found k x) : 8 ∈ Nat.digits 10 x := by
  have bits : ∀ i : Fin 1000, (mask >>> i.val)%2 = 1 →
      i.val%10=8 ∨ i.val/10%10=8 ∨ i.val/100%10=8 := by decide +kernel
  induction k generalizing x with
  | zero => simp [found] at h
  | succ k ih =>
    simp only [found] at h
    split at h
    · rename_i h1
      have ht : x%1000%10=8 ∨ x%1000/10%10=8 ∨ x%1000/100%10=8 :=
        bits ⟨x%1000,Nat.mod_lt _ (by decide)⟩ h1
      rw [peel,peel (x/10),peel (x/10/10),Nat.div_div_eq_div_mul]
      omega
    · exact from_high (k:=3) (ih h)

private def M := 10^129

private def loop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, x, y => found 43 x && loop k y ((x+y)%M)

private def Segment (a b : ℕ) := ∀ i, a ≤ i → i < b → 8 ∈ Nat.digits 10 (fib i)

private lemma loop_ok {n k : ℕ} (h : loop k (fib n%M) (fib (n+1)%M)) : Segment n (n+k) := by
  induction k generalizing n with
  | zero => intro i hl hu;omega
  | succ k ih =>
    rw [loop,Bool.and_eq_true,Nat.mod_add_mod,Nat.add_mod_mod,←Nat.fib_add_two] at h
    intro i hl hu
    rcases eq_or_lt_of_le hl with rfl|hlt
    · exact from_low (k:=129) (found_ok h.1)
    · exact ih (n:=n+1) h.2 i hlt (by omega)

private lemma checked {a b : ℕ} (h : a < 2^21 ∧
    loop (b-a) ((fast 21 a).1%M) ((fast 21 a).2%M)) : Segment a b := by
  rw [fast_eq _ _ h.1] at h
  intro i hl hu
  exact loop_ok (n:=a) h.2 i hl (by omega)

private lemma append_segment {a b c : ℕ} (l : Segment a b) (r : Segment b c) : Segment a c := by
  intro i hl hu
  rcases lt_or_ge i b with h|h
  · exact l i hl h
  · exact r i h hu

private lemma tail (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1500000 ≤ n) :
    8 ∈ Nat.digits 10 (fib n) := by
  let k := Nat.log 10 (n/1500000)
  let L := 1500000 * 10^k
  let q := n/L
  let w := 200 + 25*k
  have hL : 0 < L := by unfold L; positivity
  have hq : 1 ≤ q := by
    unfold q
    rw [Nat.le_div_iff_mul_le hL,one_mul]
    unfold L
    rw [mul_comm,←Nat.le_div_iff_mul_le (by decide)]
    exact Nat.pow_log_le_self _ (by omega)
  have hq' : q ≤ 9 := by
    have h : n/1500000 < 10^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.div_lt_iff_lt_mul (by decide),pow_succ] at h
    have hu : q < 10 := (Nat.div_lt_iff_lt_mul hL).mpr (by unfold L;convert h using 1; ring)
    omega
  let X := fun j => fib (q*L+j)/10^6
  let S := (range L).filter fun j => 8 ∉ Nat.digits 10 (X j % 10^k)
  let W := fun d j => (4096:ℝ)*3^k*(1/2:ℝ)^((Nat.digits 10 (X j / 10^d % 10^w)).count 8)
  have ha : ∑ j ∈ S, (W k j + W (k+w) j) ≤ 2*(S.card:ℝ) := h₁ k q hq hq'
  have hb : ∑ j ∈ S, (W k j - 1) * (W (k+w) j - 1) ≤ 4*(S.card:ℝ) := h₂ k q hq hq'
  have prod : ∑ j ∈ S, W k j * W (k+w) j ≤ 6*(S.card:ℝ) := by
    have he := add_le_add ha hb
    rw [←sum_add_distrib] at he
    refine (sum_le_sum ?_).trans (he.trans (by linarith))
    intro i _
    linarith
  by_contra h
  have he : q*L+n%L=n := by unfold q; rw [mul_comm,Nat.div_add_mod]
  have hs : n%L ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ hL),?_⟩
    unfold X
    rw [he]
    exact fun hh => h (from_word hh)
  have hw (d : ℕ) : W d (n%L) = 4096*3^k := by
    have hz : (Nat.digits 10 (X (n%L)/10^d % 10^w)).count 8 = 0 := by
      rw [List.count_eq_zero]
      unfold X
      rw [he]
      exact fun hh => h (from_high (from_word hh))
    unfold W
    rw [hz,pow_zero,mul_one]
  have hm := (single_le_sum (f:=fun j => W k j * W (k+w) j)
    (fun _ _ => by unfold W;positivity) hs).trans prod
  rw [hw,hw,show S.card = 1500000 * 9^k from avoid_count _ _] at hm
  push_cast at hm
  rw [show (9:ℝ)^k = (3:ℝ)^k * 3^k by rw [←mul_pow];norm_num] at hm
  nlinarith [show 0 < (3:ℝ)^k * 3^k by positivity]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem finite_segment : Segment 143 1500001 := by
  have c0 : Segment 143 3215 := checked (by decide +kernel)
  have c1 : Segment 3215 6287 := checked (by decide +kernel)
  have c2 : Segment 6287 9359 := checked (by decide +kernel)
  have c3 : Segment 9359 12431 := checked (by decide +kernel)
  have c4 : Segment 12431 15503 := checked (by decide +kernel)
  have c5 : Segment 15503 18575 := checked (by decide +kernel)
  have c6 : Segment 18575 21647 := checked (by decide +kernel)
  have c7 : Segment 21647 24719 := checked (by decide +kernel)
  have c8 : Segment 24719 27791 := checked (by decide +kernel)
  have c9 : Segment 27791 30863 := checked (by decide +kernel)
  have c10 : Segment 30863 33935 := checked (by decide +kernel)
  have c11 : Segment 33935 37007 := checked (by decide +kernel)
  have c12 : Segment 37007 40079 := checked (by decide +kernel)
  have c13 : Segment 40079 43151 := checked (by decide +kernel)
  have c14 : Segment 43151 46223 := checked (by decide +kernel)
  have c15 : Segment 46223 49295 := checked (by decide +kernel)
  have c16 : Segment 49295 52367 := checked (by decide +kernel)
  have c17 : Segment 52367 55439 := checked (by decide +kernel)
  have c18 : Segment 55439 58511 := checked (by decide +kernel)
  have c19 : Segment 58511 61583 := checked (by decide +kernel)
  have c20 : Segment 61583 64655 := checked (by decide +kernel)
  have c21 : Segment 64655 67727 := checked (by decide +kernel)
  have c22 : Segment 67727 70799 := checked (by decide +kernel)
  have c23 : Segment 70799 73871 := checked (by decide +kernel)
  have c24 : Segment 73871 76943 := checked (by decide +kernel)
  have c25 : Segment 76943 80015 := checked (by decide +kernel)
  have c26 : Segment 80015 83087 := checked (by decide +kernel)
  have c27 : Segment 83087 86159 := checked (by decide +kernel)
  have c28 : Segment 86159 89231 := checked (by decide +kernel)
  have c29 : Segment 89231 92303 := checked (by decide +kernel)
  have c30 : Segment 92303 95375 := checked (by decide +kernel)
  have c31 : Segment 95375 98447 := checked (by decide +kernel)
  have c32 : Segment 98447 101519 := checked (by decide +kernel)
  have c33 : Segment 101519 104591 := checked (by decide +kernel)
  have c34 : Segment 104591 107663 := checked (by decide +kernel)
  have c35 : Segment 107663 110735 := checked (by decide +kernel)
  have c36 : Segment 110735 113807 := checked (by decide +kernel)
  have c37 : Segment 113807 116879 := checked (by decide +kernel)
  have c38 : Segment 116879 119951 := checked (by decide +kernel)
  have c39 : Segment 119951 123023 := checked (by decide +kernel)
  have c40 : Segment 123023 126095 := checked (by decide +kernel)
  have c41 : Segment 126095 129167 := checked (by decide +kernel)
  have c42 : Segment 129167 132239 := checked (by decide +kernel)
  have c43 : Segment 132239 135311 := checked (by decide +kernel)
  have c44 : Segment 135311 138383 := checked (by decide +kernel)
  have c45 : Segment 138383 141455 := checked (by decide +kernel)
  have c46 : Segment 141455 144527 := checked (by decide +kernel)
  have c47 : Segment 144527 147599 := checked (by decide +kernel)
  have c48 : Segment 147599 150671 := checked (by decide +kernel)
  have c49 : Segment 150671 153743 := checked (by decide +kernel)
  have c50 : Segment 153743 156815 := checked (by decide +kernel)
  have c51 : Segment 156815 159887 := checked (by decide +kernel)
  have c52 : Segment 159887 162959 := checked (by decide +kernel)
  have c53 : Segment 162959 166031 := checked (by decide +kernel)
  have c54 : Segment 166031 169103 := checked (by decide +kernel)
  have c55 : Segment 169103 172175 := checked (by decide +kernel)
  have c56 : Segment 172175 175247 := checked (by decide +kernel)
  have c57 : Segment 175247 178319 := checked (by decide +kernel)
  have c58 : Segment 178319 181391 := checked (by decide +kernel)
  have c59 : Segment 181391 184463 := checked (by decide +kernel)
  have c60 : Segment 184463 187535 := checked (by decide +kernel)
  have c61 : Segment 187535 190607 := checked (by decide +kernel)
  have c62 : Segment 190607 193679 := checked (by decide +kernel)
  have c63 : Segment 193679 196751 := checked (by decide +kernel)
  have c64 : Segment 196751 199823 := checked (by decide +kernel)
  have c65 : Segment 199823 202895 := checked (by decide +kernel)
  have c66 : Segment 202895 205967 := checked (by decide +kernel)
  have c67 : Segment 205967 209039 := checked (by decide +kernel)
  have c68 : Segment 209039 212111 := checked (by decide +kernel)
  have c69 : Segment 212111 215183 := checked (by decide +kernel)
  have c70 : Segment 215183 218255 := checked (by decide +kernel)
  have c71 : Segment 218255 221327 := checked (by decide +kernel)
  have c72 : Segment 221327 224399 := checked (by decide +kernel)
  have c73 : Segment 224399 227471 := checked (by decide +kernel)
  have c74 : Segment 227471 230543 := checked (by decide +kernel)
  have c75 : Segment 230543 233615 := checked (by decide +kernel)
  have c76 : Segment 233615 236687 := checked (by decide +kernel)
  have c77 : Segment 236687 239759 := checked (by decide +kernel)
  have c78 : Segment 239759 242831 := checked (by decide +kernel)
  have c79 : Segment 242831 245903 := checked (by decide +kernel)
  have c80 : Segment 245903 248975 := checked (by decide +kernel)
  have c81 : Segment 248975 252047 := checked (by decide +kernel)
  have c82 : Segment 252047 255119 := checked (by decide +kernel)
  have c83 : Segment 255119 258191 := checked (by decide +kernel)
  have c84 : Segment 258191 261263 := checked (by decide +kernel)
  have c85 : Segment 261263 264335 := checked (by decide +kernel)
  have c86 : Segment 264335 267407 := checked (by decide +kernel)
  have c87 : Segment 267407 270479 := checked (by decide +kernel)
  have c88 : Segment 270479 273551 := checked (by decide +kernel)
  have c89 : Segment 273551 276623 := checked (by decide +kernel)
  have c90 : Segment 276623 279695 := checked (by decide +kernel)
  have c91 : Segment 279695 282767 := checked (by decide +kernel)
  have c92 : Segment 282767 285839 := checked (by decide +kernel)
  have c93 : Segment 285839 288911 := checked (by decide +kernel)
  have c94 : Segment 288911 291983 := checked (by decide +kernel)
  have c95 : Segment 291983 295055 := checked (by decide +kernel)
  have c96 : Segment 295055 298127 := checked (by decide +kernel)
  have c97 : Segment 298127 301199 := checked (by decide +kernel)
  have c98 : Segment 301199 304271 := checked (by decide +kernel)
  have c99 : Segment 304271 307343 := checked (by decide +kernel)
  have c100 : Segment 307343 310415 := checked (by decide +kernel)
  have c101 : Segment 310415 313487 := checked (by decide +kernel)
  have c102 : Segment 313487 316559 := checked (by decide +kernel)
  have c103 : Segment 316559 319631 := checked (by decide +kernel)
  have c104 : Segment 319631 322703 := checked (by decide +kernel)
  have c105 : Segment 322703 325775 := checked (by decide +kernel)
  have c106 : Segment 325775 328847 := checked (by decide +kernel)
  have c107 : Segment 328847 331919 := checked (by decide +kernel)
  have c108 : Segment 331919 334991 := checked (by decide +kernel)
  have c109 : Segment 334991 338063 := checked (by decide +kernel)
  have c110 : Segment 338063 341135 := checked (by decide +kernel)
  have c111 : Segment 341135 344207 := checked (by decide +kernel)
  have c112 : Segment 344207 347279 := checked (by decide +kernel)
  have c113 : Segment 347279 350351 := checked (by decide +kernel)
  have c114 : Segment 350351 353423 := checked (by decide +kernel)
  have c115 : Segment 353423 356495 := checked (by decide +kernel)
  have c116 : Segment 356495 359567 := checked (by decide +kernel)
  have c117 : Segment 359567 362639 := checked (by decide +kernel)
  have c118 : Segment 362639 365711 := checked (by decide +kernel)
  have c119 : Segment 365711 368783 := checked (by decide +kernel)
  have c120 : Segment 368783 371855 := checked (by decide +kernel)
  have c121 : Segment 371855 374927 := checked (by decide +kernel)
  have c122 : Segment 374927 377999 := checked (by decide +kernel)
  have c123 : Segment 377999 381071 := checked (by decide +kernel)
  have c124 : Segment 381071 384143 := checked (by decide +kernel)
  have c125 : Segment 384143 387215 := checked (by decide +kernel)
  have c126 : Segment 387215 390287 := checked (by decide +kernel)
  have c127 : Segment 390287 393359 := checked (by decide +kernel)
  have c128 : Segment 393359 396431 := checked (by decide +kernel)
  have c129 : Segment 396431 399503 := checked (by decide +kernel)
  have c130 : Segment 399503 402575 := checked (by decide +kernel)
  have c131 : Segment 402575 405647 := checked (by decide +kernel)
  have c132 : Segment 405647 408719 := checked (by decide +kernel)
  have c133 : Segment 408719 411791 := checked (by decide +kernel)
  have c134 : Segment 411791 414863 := checked (by decide +kernel)
  have c135 : Segment 414863 417935 := checked (by decide +kernel)
  have c136 : Segment 417935 421007 := checked (by decide +kernel)
  have c137 : Segment 421007 424079 := checked (by decide +kernel)
  have c138 : Segment 424079 427151 := checked (by decide +kernel)
  have c139 : Segment 427151 430223 := checked (by decide +kernel)
  have c140 : Segment 430223 433295 := checked (by decide +kernel)
  have c141 : Segment 433295 436367 := checked (by decide +kernel)
  have c142 : Segment 436367 439439 := checked (by decide +kernel)
  have c143 : Segment 439439 442511 := checked (by decide +kernel)
  have c144 : Segment 442511 445583 := checked (by decide +kernel)
  have c145 : Segment 445583 448655 := checked (by decide +kernel)
  have c146 : Segment 448655 451727 := checked (by decide +kernel)
  have c147 : Segment 451727 454799 := checked (by decide +kernel)
  have c148 : Segment 454799 457871 := checked (by decide +kernel)
  have c149 : Segment 457871 460943 := checked (by decide +kernel)
  have c150 : Segment 460943 464015 := checked (by decide +kernel)
  have c151 : Segment 464015 467087 := checked (by decide +kernel)
  have c152 : Segment 467087 470159 := checked (by decide +kernel)
  have c153 : Segment 470159 473231 := checked (by decide +kernel)
  have c154 : Segment 473231 476303 := checked (by decide +kernel)
  have c155 : Segment 476303 479375 := checked (by decide +kernel)
  have c156 : Segment 479375 482447 := checked (by decide +kernel)
  have c157 : Segment 482447 485519 := checked (by decide +kernel)
  have c158 : Segment 485519 488591 := checked (by decide +kernel)
  have c159 : Segment 488591 491663 := checked (by decide +kernel)
  have c160 : Segment 491663 494735 := checked (by decide +kernel)
  have c161 : Segment 494735 497807 := checked (by decide +kernel)
  have c162 : Segment 497807 500879 := checked (by decide +kernel)
  have c163 : Segment 500879 503951 := checked (by decide +kernel)
  have c164 : Segment 503951 507023 := checked (by decide +kernel)
  have c165 : Segment 507023 510095 := checked (by decide +kernel)
  have c166 : Segment 510095 513167 := checked (by decide +kernel)
  have c167 : Segment 513167 516239 := checked (by decide +kernel)
  have c168 : Segment 516239 519311 := checked (by decide +kernel)
  have c169 : Segment 519311 522383 := checked (by decide +kernel)
  have c170 : Segment 522383 525455 := checked (by decide +kernel)
  have c171 : Segment 525455 528527 := checked (by decide +kernel)
  have c172 : Segment 528527 531599 := checked (by decide +kernel)
  have c173 : Segment 531599 534671 := checked (by decide +kernel)
  have c174 : Segment 534671 537743 := checked (by decide +kernel)
  have c175 : Segment 537743 540815 := checked (by decide +kernel)
  have c176 : Segment 540815 543887 := checked (by decide +kernel)
  have c177 : Segment 543887 546959 := checked (by decide +kernel)
  have c178 : Segment 546959 550031 := checked (by decide +kernel)
  have c179 : Segment 550031 553103 := checked (by decide +kernel)
  have c180 : Segment 553103 556175 := checked (by decide +kernel)
  have c181 : Segment 556175 559247 := checked (by decide +kernel)
  have c182 : Segment 559247 562319 := checked (by decide +kernel)
  have c183 : Segment 562319 565391 := checked (by decide +kernel)
  have c184 : Segment 565391 568463 := checked (by decide +kernel)
  have c185 : Segment 568463 571535 := checked (by decide +kernel)
  have c186 : Segment 571535 574607 := checked (by decide +kernel)
  have c187 : Segment 574607 577679 := checked (by decide +kernel)
  have c188 : Segment 577679 580751 := checked (by decide +kernel)
  have c189 : Segment 580751 583823 := checked (by decide +kernel)
  have c190 : Segment 583823 586895 := checked (by decide +kernel)
  have c191 : Segment 586895 589967 := checked (by decide +kernel)
  have c192 : Segment 589967 593039 := checked (by decide +kernel)
  have c193 : Segment 593039 596111 := checked (by decide +kernel)
  have c194 : Segment 596111 599183 := checked (by decide +kernel)
  have c195 : Segment 599183 602255 := checked (by decide +kernel)
  have c196 : Segment 602255 605327 := checked (by decide +kernel)
  have c197 : Segment 605327 608399 := checked (by decide +kernel)
  have c198 : Segment 608399 611471 := checked (by decide +kernel)
  have c199 : Segment 611471 614543 := checked (by decide +kernel)
  have c200 : Segment 614543 617615 := checked (by decide +kernel)
  have c201 : Segment 617615 620687 := checked (by decide +kernel)
  have c202 : Segment 620687 623759 := checked (by decide +kernel)
  have c203 : Segment 623759 626831 := checked (by decide +kernel)
  have c204 : Segment 626831 629903 := checked (by decide +kernel)
  have c205 : Segment 629903 632975 := checked (by decide +kernel)
  have c206 : Segment 632975 636047 := checked (by decide +kernel)
  have c207 : Segment 636047 639119 := checked (by decide +kernel)
  have c208 : Segment 639119 642191 := checked (by decide +kernel)
  have c209 : Segment 642191 645263 := checked (by decide +kernel)
  have c210 : Segment 645263 648335 := checked (by decide +kernel)
  have c211 : Segment 648335 651407 := checked (by decide +kernel)
  have c212 : Segment 651407 654479 := checked (by decide +kernel)
  have c213 : Segment 654479 657551 := checked (by decide +kernel)
  have c214 : Segment 657551 660623 := checked (by decide +kernel)
  have c215 : Segment 660623 663695 := checked (by decide +kernel)
  have c216 : Segment 663695 666767 := checked (by decide +kernel)
  have c217 : Segment 666767 669839 := checked (by decide +kernel)
  have c218 : Segment 669839 672911 := checked (by decide +kernel)
  have c219 : Segment 672911 675983 := checked (by decide +kernel)
  have c220 : Segment 675983 679055 := checked (by decide +kernel)
  have c221 : Segment 679055 682127 := checked (by decide +kernel)
  have c222 : Segment 682127 685199 := checked (by decide +kernel)
  have c223 : Segment 685199 688271 := checked (by decide +kernel)
  have c224 : Segment 688271 691343 := checked (by decide +kernel)
  have c225 : Segment 691343 694415 := checked (by decide +kernel)
  have c226 : Segment 694415 697487 := checked (by decide +kernel)
  have c227 : Segment 697487 700559 := checked (by decide +kernel)
  have c228 : Segment 700559 703631 := checked (by decide +kernel)
  have c229 : Segment 703631 706703 := checked (by decide +kernel)
  have c230 : Segment 706703 709775 := checked (by decide +kernel)
  have c231 : Segment 709775 712847 := checked (by decide +kernel)
  have c232 : Segment 712847 715919 := checked (by decide +kernel)
  have c233 : Segment 715919 718991 := checked (by decide +kernel)
  have c234 : Segment 718991 722063 := checked (by decide +kernel)
  have c235 : Segment 722063 725135 := checked (by decide +kernel)
  have c236 : Segment 725135 728207 := checked (by decide +kernel)
  have c237 : Segment 728207 731279 := checked (by decide +kernel)
  have c238 : Segment 731279 734351 := checked (by decide +kernel)
  have c239 : Segment 734351 737423 := checked (by decide +kernel)
  have c240 : Segment 737423 740495 := checked (by decide +kernel)
  have c241 : Segment 740495 743567 := checked (by decide +kernel)
  have c242 : Segment 743567 746639 := checked (by decide +kernel)
  have c243 : Segment 746639 749711 := checked (by decide +kernel)
  have c244 : Segment 749711 752783 := checked (by decide +kernel)
  have c245 : Segment 752783 755855 := checked (by decide +kernel)
  have c246 : Segment 755855 758927 := checked (by decide +kernel)
  have c247 : Segment 758927 761999 := checked (by decide +kernel)
  have c248 : Segment 761999 765071 := checked (by decide +kernel)
  have c249 : Segment 765071 768143 := checked (by decide +kernel)
  have c250 : Segment 768143 771215 := checked (by decide +kernel)
  have c251 : Segment 771215 774287 := checked (by decide +kernel)
  have c252 : Segment 774287 777359 := checked (by decide +kernel)
  have c253 : Segment 777359 780431 := checked (by decide +kernel)
  have c254 : Segment 780431 783503 := checked (by decide +kernel)
  have c255 : Segment 783503 786575 := checked (by decide +kernel)
  have c256 : Segment 786575 789647 := checked (by decide +kernel)
  have c257 : Segment 789647 792719 := checked (by decide +kernel)
  have c258 : Segment 792719 795791 := checked (by decide +kernel)
  have c259 : Segment 795791 798863 := checked (by decide +kernel)
  have c260 : Segment 798863 801935 := checked (by decide +kernel)
  have c261 : Segment 801935 805007 := checked (by decide +kernel)
  have c262 : Segment 805007 808079 := checked (by decide +kernel)
  have c263 : Segment 808079 811151 := checked (by decide +kernel)
  have c264 : Segment 811151 814223 := checked (by decide +kernel)
  have c265 : Segment 814223 817295 := checked (by decide +kernel)
  have c266 : Segment 817295 820367 := checked (by decide +kernel)
  have c267 : Segment 820367 823439 := checked (by decide +kernel)
  have c268 : Segment 823439 826511 := checked (by decide +kernel)
  have c269 : Segment 826511 829583 := checked (by decide +kernel)
  have c270 : Segment 829583 832655 := checked (by decide +kernel)
  have c271 : Segment 832655 835727 := checked (by decide +kernel)
  have c272 : Segment 835727 838799 := checked (by decide +kernel)
  have c273 : Segment 838799 841871 := checked (by decide +kernel)
  have c274 : Segment 841871 844943 := checked (by decide +kernel)
  have c275 : Segment 844943 848015 := checked (by decide +kernel)
  have c276 : Segment 848015 851087 := checked (by decide +kernel)
  have c277 : Segment 851087 854159 := checked (by decide +kernel)
  have c278 : Segment 854159 857231 := checked (by decide +kernel)
  have c279 : Segment 857231 860303 := checked (by decide +kernel)
  have c280 : Segment 860303 863375 := checked (by decide +kernel)
  have c281 : Segment 863375 866447 := checked (by decide +kernel)
  have c282 : Segment 866447 869519 := checked (by decide +kernel)
  have c283 : Segment 869519 872591 := checked (by decide +kernel)
  have c284 : Segment 872591 875663 := checked (by decide +kernel)
  have c285 : Segment 875663 878735 := checked (by decide +kernel)
  have c286 : Segment 878735 881807 := checked (by decide +kernel)
  have c287 : Segment 881807 884879 := checked (by decide +kernel)
  have c288 : Segment 884879 887951 := checked (by decide +kernel)
  have c289 : Segment 887951 891023 := checked (by decide +kernel)
  have c290 : Segment 891023 894095 := checked (by decide +kernel)
  have c291 : Segment 894095 897167 := checked (by decide +kernel)
  have c292 : Segment 897167 900239 := checked (by decide +kernel)
  have c293 : Segment 900239 903311 := checked (by decide +kernel)
  have c294 : Segment 903311 906383 := checked (by decide +kernel)
  have c295 : Segment 906383 909455 := checked (by decide +kernel)
  have c296 : Segment 909455 912527 := checked (by decide +kernel)
  have c297 : Segment 912527 915599 := checked (by decide +kernel)
  have c298 : Segment 915599 918671 := checked (by decide +kernel)
  have c299 : Segment 918671 921743 := checked (by decide +kernel)
  have c300 : Segment 921743 924815 := checked (by decide +kernel)
  have c301 : Segment 924815 927887 := checked (by decide +kernel)
  have c302 : Segment 927887 930959 := checked (by decide +kernel)
  have c303 : Segment 930959 934031 := checked (by decide +kernel)
  have c304 : Segment 934031 937103 := checked (by decide +kernel)
  have c305 : Segment 937103 940175 := checked (by decide +kernel)
  have c306 : Segment 940175 943247 := checked (by decide +kernel)
  have c307 : Segment 943247 946319 := checked (by decide +kernel)
  have c308 : Segment 946319 949391 := checked (by decide +kernel)
  have c309 : Segment 949391 952463 := checked (by decide +kernel)
  have c310 : Segment 952463 955535 := checked (by decide +kernel)
  have c311 : Segment 955535 958607 := checked (by decide +kernel)
  have c312 : Segment 958607 961679 := checked (by decide +kernel)
  have c313 : Segment 961679 964751 := checked (by decide +kernel)
  have c314 : Segment 964751 967823 := checked (by decide +kernel)
  have c315 : Segment 967823 970895 := checked (by decide +kernel)
  have c316 : Segment 970895 973967 := checked (by decide +kernel)
  have c317 : Segment 973967 977039 := checked (by decide +kernel)
  have c318 : Segment 977039 980111 := checked (by decide +kernel)
  have c319 : Segment 980111 983183 := checked (by decide +kernel)
  have c320 : Segment 983183 986255 := checked (by decide +kernel)
  have c321 : Segment 986255 989327 := checked (by decide +kernel)
  have c322 : Segment 989327 992399 := checked (by decide +kernel)
  have c323 : Segment 992399 995471 := checked (by decide +kernel)
  have c324 : Segment 995471 998543 := checked (by decide +kernel)
  have c325 : Segment 998543 1001615 := checked (by decide +kernel)
  have c326 : Segment 1001615 1004687 := checked (by decide +kernel)
  have c327 : Segment 1004687 1007759 := checked (by decide +kernel)
  have c328 : Segment 1007759 1010831 := checked (by decide +kernel)
  have c329 : Segment 1010831 1013903 := checked (by decide +kernel)
  have c330 : Segment 1013903 1016975 := checked (by decide +kernel)
  have c331 : Segment 1016975 1020047 := checked (by decide +kernel)
  have c332 : Segment 1020047 1023119 := checked (by decide +kernel)
  have c333 : Segment 1023119 1026191 := checked (by decide +kernel)
  have c334 : Segment 1026191 1029263 := checked (by decide +kernel)
  have c335 : Segment 1029263 1032335 := checked (by decide +kernel)
  have c336 : Segment 1032335 1035407 := checked (by decide +kernel)
  have c337 : Segment 1035407 1038479 := checked (by decide +kernel)
  have c338 : Segment 1038479 1041551 := checked (by decide +kernel)
  have c339 : Segment 1041551 1044623 := checked (by decide +kernel)
  have c340 : Segment 1044623 1047695 := checked (by decide +kernel)
  have c341 : Segment 1047695 1050767 := checked (by decide +kernel)
  have c342 : Segment 1050767 1053839 := checked (by decide +kernel)
  have c343 : Segment 1053839 1056911 := checked (by decide +kernel)
  have c344 : Segment 1056911 1059983 := checked (by decide +kernel)
  have c345 : Segment 1059983 1063055 := checked (by decide +kernel)
  have c346 : Segment 1063055 1066127 := checked (by decide +kernel)
  have c347 : Segment 1066127 1069199 := checked (by decide +kernel)
  have c348 : Segment 1069199 1072271 := checked (by decide +kernel)
  have c349 : Segment 1072271 1075343 := checked (by decide +kernel)
  have c350 : Segment 1075343 1078415 := checked (by decide +kernel)
  have c351 : Segment 1078415 1081487 := checked (by decide +kernel)
  have c352 : Segment 1081487 1084559 := checked (by decide +kernel)
  have c353 : Segment 1084559 1087631 := checked (by decide +kernel)
  have c354 : Segment 1087631 1090703 := checked (by decide +kernel)
  have c355 : Segment 1090703 1093775 := checked (by decide +kernel)
  have c356 : Segment 1093775 1096847 := checked (by decide +kernel)
  have c357 : Segment 1096847 1099919 := checked (by decide +kernel)
  have c358 : Segment 1099919 1102991 := checked (by decide +kernel)
  have c359 : Segment 1102991 1106063 := checked (by decide +kernel)
  have c360 : Segment 1106063 1109135 := checked (by decide +kernel)
  have c361 : Segment 1109135 1112207 := checked (by decide +kernel)
  have c362 : Segment 1112207 1115279 := checked (by decide +kernel)
  have c363 : Segment 1115279 1118351 := checked (by decide +kernel)
  have c364 : Segment 1118351 1121423 := checked (by decide +kernel)
  have c365 : Segment 1121423 1124495 := checked (by decide +kernel)
  have c366 : Segment 1124495 1127567 := checked (by decide +kernel)
  have c367 : Segment 1127567 1130639 := checked (by decide +kernel)
  have c368 : Segment 1130639 1133711 := checked (by decide +kernel)
  have c369 : Segment 1133711 1136783 := checked (by decide +kernel)
  have c370 : Segment 1136783 1139855 := checked (by decide +kernel)
  have c371 : Segment 1139855 1142927 := checked (by decide +kernel)
  have c372 : Segment 1142927 1145999 := checked (by decide +kernel)
  have c373 : Segment 1145999 1149071 := checked (by decide +kernel)
  have c374 : Segment 1149071 1152143 := checked (by decide +kernel)
  have c375 : Segment 1152143 1155215 := checked (by decide +kernel)
  have c376 : Segment 1155215 1158287 := checked (by decide +kernel)
  have c377 : Segment 1158287 1161359 := checked (by decide +kernel)
  have c378 : Segment 1161359 1164431 := checked (by decide +kernel)
  have c379 : Segment 1164431 1167503 := checked (by decide +kernel)
  have c380 : Segment 1167503 1170575 := checked (by decide +kernel)
  have c381 : Segment 1170575 1173647 := checked (by decide +kernel)
  have c382 : Segment 1173647 1176719 := checked (by decide +kernel)
  have c383 : Segment 1176719 1179791 := checked (by decide +kernel)
  have c384 : Segment 1179791 1182863 := checked (by decide +kernel)
  have c385 : Segment 1182863 1185935 := checked (by decide +kernel)
  have c386 : Segment 1185935 1189007 := checked (by decide +kernel)
  have c387 : Segment 1189007 1192079 := checked (by decide +kernel)
  have c388 : Segment 1192079 1195151 := checked (by decide +kernel)
  have c389 : Segment 1195151 1198223 := checked (by decide +kernel)
  have c390 : Segment 1198223 1201295 := checked (by decide +kernel)
  have c391 : Segment 1201295 1204367 := checked (by decide +kernel)
  have c392 : Segment 1204367 1207439 := checked (by decide +kernel)
  have c393 : Segment 1207439 1210511 := checked (by decide +kernel)
  have c394 : Segment 1210511 1213583 := checked (by decide +kernel)
  have c395 : Segment 1213583 1216655 := checked (by decide +kernel)
  have c396 : Segment 1216655 1219727 := checked (by decide +kernel)
  have c397 : Segment 1219727 1222799 := checked (by decide +kernel)
  have c398 : Segment 1222799 1225871 := checked (by decide +kernel)
  have c399 : Segment 1225871 1228943 := checked (by decide +kernel)
  have c400 : Segment 1228943 1232015 := checked (by decide +kernel)
  have c401 : Segment 1232015 1235087 := checked (by decide +kernel)
  have c402 : Segment 1235087 1238159 := checked (by decide +kernel)
  have c403 : Segment 1238159 1241231 := checked (by decide +kernel)
  have c404 : Segment 1241231 1244303 := checked (by decide +kernel)
  have c405 : Segment 1244303 1247375 := checked (by decide +kernel)
  have c406 : Segment 1247375 1250447 := checked (by decide +kernel)
  have c407 : Segment 1250447 1253519 := checked (by decide +kernel)
  have c408 : Segment 1253519 1256591 := checked (by decide +kernel)
  have c409 : Segment 1256591 1259663 := checked (by decide +kernel)
  have c410 : Segment 1259663 1262735 := checked (by decide +kernel)
  have c411 : Segment 1262735 1265807 := checked (by decide +kernel)
  have c412 : Segment 1265807 1268879 := checked (by decide +kernel)
  have c413 : Segment 1268879 1271951 := checked (by decide +kernel)
  have c414 : Segment 1271951 1275023 := checked (by decide +kernel)
  have c415 : Segment 1275023 1278095 := checked (by decide +kernel)
  have c416 : Segment 1278095 1281167 := checked (by decide +kernel)
  have c417 : Segment 1281167 1284239 := checked (by decide +kernel)
  have c418 : Segment 1284239 1287311 := checked (by decide +kernel)
  have c419 : Segment 1287311 1290383 := checked (by decide +kernel)
  have c420 : Segment 1290383 1293455 := checked (by decide +kernel)
  have c421 : Segment 1293455 1296527 := checked (by decide +kernel)
  have c422 : Segment 1296527 1299599 := checked (by decide +kernel)
  have c423 : Segment 1299599 1302671 := checked (by decide +kernel)
  have c424 : Segment 1302671 1305743 := checked (by decide +kernel)
  have c425 : Segment 1305743 1308815 := checked (by decide +kernel)
  have c426 : Segment 1308815 1311887 := checked (by decide +kernel)
  have c427 : Segment 1311887 1314959 := checked (by decide +kernel)
  have c428 : Segment 1314959 1318031 := checked (by decide +kernel)
  have c429 : Segment 1318031 1321103 := checked (by decide +kernel)
  have c430 : Segment 1321103 1324175 := checked (by decide +kernel)
  have c431 : Segment 1324175 1327247 := checked (by decide +kernel)
  have c432 : Segment 1327247 1330319 := checked (by decide +kernel)
  have c433 : Segment 1330319 1333391 := checked (by decide +kernel)
  have c434 : Segment 1333391 1336463 := checked (by decide +kernel)
  have c435 : Segment 1336463 1339535 := checked (by decide +kernel)
  have c436 : Segment 1339535 1342607 := checked (by decide +kernel)
  have c437 : Segment 1342607 1345679 := checked (by decide +kernel)
  have c438 : Segment 1345679 1348751 := checked (by decide +kernel)
  have c439 : Segment 1348751 1351823 := checked (by decide +kernel)
  have c440 : Segment 1351823 1354895 := checked (by decide +kernel)
  have c441 : Segment 1354895 1357967 := checked (by decide +kernel)
  have c442 : Segment 1357967 1361039 := checked (by decide +kernel)
  have c443 : Segment 1361039 1364111 := checked (by decide +kernel)
  have c444 : Segment 1364111 1367183 := checked (by decide +kernel)
  have c445 : Segment 1367183 1370255 := checked (by decide +kernel)
  have c446 : Segment 1370255 1373327 := checked (by decide +kernel)
  have c447 : Segment 1373327 1376399 := checked (by decide +kernel)
  have c448 : Segment 1376399 1379471 := checked (by decide +kernel)
  have c449 : Segment 1379471 1382543 := checked (by decide +kernel)
  have c450 : Segment 1382543 1385615 := checked (by decide +kernel)
  have c451 : Segment 1385615 1388687 := checked (by decide +kernel)
  have c452 : Segment 1388687 1391759 := checked (by decide +kernel)
  have c453 : Segment 1391759 1394831 := checked (by decide +kernel)
  have c454 : Segment 1394831 1397903 := checked (by decide +kernel)
  have c455 : Segment 1397903 1400975 := checked (by decide +kernel)
  have c456 : Segment 1400975 1404047 := checked (by decide +kernel)
  have c457 : Segment 1404047 1407119 := checked (by decide +kernel)
  have c458 : Segment 1407119 1410191 := checked (by decide +kernel)
  have c459 : Segment 1410191 1413263 := checked (by decide +kernel)
  have c460 : Segment 1413263 1416335 := checked (by decide +kernel)
  have c461 : Segment 1416335 1419407 := checked (by decide +kernel)
  have c462 : Segment 1419407 1422479 := checked (by decide +kernel)
  have c463 : Segment 1422479 1425551 := checked (by decide +kernel)
  have c464 : Segment 1425551 1428623 := checked (by decide +kernel)
  have c465 : Segment 1428623 1431695 := checked (by decide +kernel)
  have c466 : Segment 1431695 1434767 := checked (by decide +kernel)
  have c467 : Segment 1434767 1437839 := checked (by decide +kernel)
  have c468 : Segment 1437839 1440911 := checked (by decide +kernel)
  have c469 : Segment 1440911 1443983 := checked (by decide +kernel)
  have c470 : Segment 1443983 1447055 := checked (by decide +kernel)
  have c471 : Segment 1447055 1450127 := checked (by decide +kernel)
  have c472 : Segment 1450127 1453199 := checked (by decide +kernel)
  have c473 : Segment 1453199 1456271 := checked (by decide +kernel)
  have c474 : Segment 1456271 1459343 := checked (by decide +kernel)
  have c475 : Segment 1459343 1462415 := checked (by decide +kernel)
  have c476 : Segment 1462415 1465487 := checked (by decide +kernel)
  have c477 : Segment 1465487 1468559 := checked (by decide +kernel)
  have c478 : Segment 1468559 1471631 := checked (by decide +kernel)
  have c479 : Segment 1471631 1474703 := checked (by decide +kernel)
  have c480 : Segment 1474703 1477775 := checked (by decide +kernel)
  have c481 : Segment 1477775 1480847 := checked (by decide +kernel)
  have c482 : Segment 1480847 1483919 := checked (by decide +kernel)
  have c483 : Segment 1483919 1486991 := checked (by decide +kernel)
  have c484 : Segment 1486991 1490063 := checked (by decide +kernel)
  have c485 : Segment 1490063 1493135 := checked (by decide +kernel)
  have c486 : Segment 1493135 1496207 := checked (by decide +kernel)
  have c487 : Segment 1496207 1499279 := checked (by decide +kernel)
  have c488 : Segment 1499279 1500001 := checked (by decide +kernel)
  exact (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment c0 (append_segment c1 c2)) (append_segment (append_segment c3 c4) (append_segment c5 c6))) (append_segment (append_segment (append_segment c7 c8) (append_segment c9 c10)) (append_segment (append_segment c11 c12) (append_segment c13 c14)))) (append_segment (append_segment (append_segment c15 (append_segment c16 c17)) (append_segment (append_segment c18 c19) (append_segment c20 c21))) (append_segment (append_segment (append_segment c22 c23) (append_segment c24 c25)) (append_segment (append_segment c26 c27) (append_segment c28 c29))))) (append_segment (append_segment (append_segment (append_segment c30 (append_segment c31 c32)) (append_segment (append_segment c33 c34) (append_segment c35 c36))) (append_segment (append_segment (append_segment c37 c38) (append_segment c39 c40)) (append_segment (append_segment c41 c42) (append_segment c43 c44)))) (append_segment (append_segment (append_segment (append_segment c45 c46) (append_segment c47 c48)) (append_segment (append_segment c49 c50) (append_segment c51 c52))) (append_segment (append_segment (append_segment c53 c54) (append_segment c55 c56)) (append_segment (append_segment c57 c58) (append_segment c59 c60)))))) (append_segment (append_segment (append_segment (append_segment (append_segment c61 (append_segment c62 c63)) (append_segment (append_segment c64 c65) (append_segment c66 c67))) (append_segment (append_segment (append_segment c68 c69) (append_segment c70 c71)) (append_segment (append_segment c72 c73) (append_segment c74 c75)))) (append_segment (append_segment (append_segment c76 (append_segment c77 c78)) (append_segment (append_segment c79 c80) (append_segment c81 c82))) (append_segment (append_segment (append_segment c83 c84) (append_segment c85 c86)) (append_segment (append_segment c87 c88) (append_segment c89 c90))))) (append_segment (append_segment (append_segment (append_segment c91 (append_segment c92 c93)) (append_segment (append_segment c94 c95) (append_segment c96 c97))) (append_segment (append_segment (append_segment c98 c99) (append_segment c100 c101)) (append_segment (append_segment c102 c103) (append_segment c104 c105)))) (append_segment (append_segment (append_segment (append_segment c106 c107) (append_segment c108 c109)) (append_segment (append_segment c110 c111) (append_segment c112 c113))) (append_segment (append_segment (append_segment c114 c115) (append_segment c116 c117)) (append_segment (append_segment c118 c119) (append_segment c120 c121))))))) (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment c122 (append_segment c123 c124)) (append_segment (append_segment c125 c126) (append_segment c127 c128))) (append_segment (append_segment (append_segment c129 c130) (append_segment c131 c132)) (append_segment (append_segment c133 c134) (append_segment c135 c136)))) (append_segment (append_segment (append_segment c137 (append_segment c138 c139)) (append_segment (append_segment c140 c141) (append_segment c142 c143))) (append_segment (append_segment (append_segment c144 c145) (append_segment c146 c147)) (append_segment (append_segment c148 c149) (append_segment c150 c151))))) (append_segment (append_segment (append_segment (append_segment c152 (append_segment c153 c154)) (append_segment (append_segment c155 c156) (append_segment c157 c158))) (append_segment (append_segment (append_segment c159 c160) (append_segment c161 c162)) (append_segment (append_segment c163 c164) (append_segment c165 c166)))) (append_segment (append_segment (append_segment (append_segment c167 c168) (append_segment c169 c170)) (append_segment (append_segment c171 c172) (append_segment c173 c174))) (append_segment (append_segment (append_segment c175 c176) (append_segment c177 c178)) (append_segment (append_segment c179 c180) (append_segment c181 c182)))))) (append_segment (append_segment (append_segment (append_segment (append_segment c183 (append_segment c184 c185)) (append_segment (append_segment c186 c187) (append_segment c188 c189))) (append_segment (append_segment (append_segment c190 c191) (append_segment c192 c193)) (append_segment (append_segment c194 c195) (append_segment c196 c197)))) (append_segment (append_segment (append_segment c198 (append_segment c199 c200)) (append_segment (append_segment c201 c202) (append_segment c203 c204))) (append_segment (append_segment (append_segment c205 c206) (append_segment c207 c208)) (append_segment (append_segment c209 c210) (append_segment c211 c212))))) (append_segment (append_segment (append_segment (append_segment c213 (append_segment c214 c215)) (append_segment (append_segment c216 c217) (append_segment c218 c219))) (append_segment (append_segment (append_segment c220 c221) (append_segment c222 c223)) (append_segment (append_segment c224 c225) (append_segment c226 c227)))) (append_segment (append_segment (append_segment (append_segment c228 c229) (append_segment c230 c231)) (append_segment (append_segment c232 c233) (append_segment c234 c235))) (append_segment (append_segment (append_segment c236 c237) (append_segment c238 c239)) (append_segment (append_segment c240 c241) (append_segment c242 c243)))))))) (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment c244 (append_segment c245 c246)) (append_segment (append_segment c247 c248) (append_segment c249 c250))) (append_segment (append_segment (append_segment c251 c252) (append_segment c253 c254)) (append_segment (append_segment c255 c256) (append_segment c257 c258)))) (append_segment (append_segment (append_segment c259 (append_segment c260 c261)) (append_segment (append_segment c262 c263) (append_segment c264 c265))) (append_segment (append_segment (append_segment c266 c267) (append_segment c268 c269)) (append_segment (append_segment c270 c271) (append_segment c272 c273))))) (append_segment (append_segment (append_segment (append_segment c274 (append_segment c275 c276)) (append_segment (append_segment c277 c278) (append_segment c279 c280))) (append_segment (append_segment (append_segment c281 c282) (append_segment c283 c284)) (append_segment (append_segment c285 c286) (append_segment c287 c288)))) (append_segment (append_segment (append_segment (append_segment c289 c290) (append_segment c291 c292)) (append_segment (append_segment c293 c294) (append_segment c295 c296))) (append_segment (append_segment (append_segment c297 c298) (append_segment c299 c300)) (append_segment (append_segment c301 c302) (append_segment c303 c304)))))) (append_segment (append_segment (append_segment (append_segment (append_segment c305 (append_segment c306 c307)) (append_segment (append_segment c308 c309) (append_segment c310 c311))) (append_segment (append_segment (append_segment c312 c313) (append_segment c314 c315)) (append_segment (append_segment c316 c317) (append_segment c318 c319)))) (append_segment (append_segment (append_segment c320 (append_segment c321 c322)) (append_segment (append_segment c323 c324) (append_segment c325 c326))) (append_segment (append_segment (append_segment c327 c328) (append_segment c329 c330)) (append_segment (append_segment c331 c332) (append_segment c333 c334))))) (append_segment (append_segment (append_segment (append_segment c335 (append_segment c336 c337)) (append_segment (append_segment c338 c339) (append_segment c340 c341))) (append_segment (append_segment (append_segment c342 c343) (append_segment c344 c345)) (append_segment (append_segment c346 c347) (append_segment c348 c349)))) (append_segment (append_segment (append_segment (append_segment c350 c351) (append_segment c352 c353)) (append_segment (append_segment c354 c355) (append_segment c356 c357))) (append_segment (append_segment (append_segment c358 c359) (append_segment c360 c361)) (append_segment (append_segment c362 c363) (append_segment c364 c365))))))) (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment c366 (append_segment c367 c368)) (append_segment (append_segment c369 c370) (append_segment c371 c372))) (append_segment (append_segment (append_segment c373 c374) (append_segment c375 c376)) (append_segment (append_segment c377 c378) (append_segment c379 c380)))) (append_segment (append_segment (append_segment c381 (append_segment c382 c383)) (append_segment (append_segment c384 c385) (append_segment c386 c387))) (append_segment (append_segment (append_segment c388 c389) (append_segment c390 c391)) (append_segment (append_segment c392 c393) (append_segment c394 c395))))) (append_segment (append_segment (append_segment (append_segment c396 (append_segment c397 c398)) (append_segment (append_segment c399 c400) (append_segment c401 c402))) (append_segment (append_segment (append_segment c403 c404) (append_segment c405 c406)) (append_segment (append_segment c407 c408) (append_segment c409 c410)))) (append_segment (append_segment (append_segment (append_segment c411 c412) (append_segment c413 c414)) (append_segment (append_segment c415 c416) (append_segment c417 c418))) (append_segment (append_segment (append_segment c419 c420) (append_segment c421 c422)) (append_segment (append_segment c423 c424) (append_segment c425 c426)))))) (append_segment (append_segment (append_segment (append_segment (append_segment c427 (append_segment c428 c429)) (append_segment (append_segment c430 c431) (append_segment c432 c433))) (append_segment (append_segment (append_segment c434 c435) (append_segment c436 c437)) (append_segment (append_segment c438 c439) (append_segment c440 c441)))) (append_segment (append_segment (append_segment (append_segment c442 c443) (append_segment c444 c445)) (append_segment (append_segment c446 c447) (append_segment c448 c449))) (append_segment (append_segment (append_segment c450 c451) (append_segment c452 c453)) (append_segment (append_segment c454 c455) (append_segment c456 c457))))) (append_segment (append_segment (append_segment (append_segment c458 (append_segment c459 c460)) (append_segment (append_segment c461 c462) (append_segment c463 c464))) (append_segment (append_segment (append_segment c465 c466) (append_segment c467 c468)) (append_segment (append_segment c469 c470) (append_segment c471 c472)))) (append_segment (append_segment (append_segment (append_segment c473 c474) (append_segment c475 c476)) (append_segment (append_segment c477 c478) (append_segment c479 c480))) (append_segment (append_segment (append_segment c481 c482) (append_segment c483 c484)) (append_segment (append_segment c485 c486) (append_segment c487 c488)))))))))

theorem initial (n : ℕ) (hl : 143 ≤ n) (hu : n ≤ 1500000) : 8 ∈ Nat.digits 10 (fib n) :=
  finite_segment n hl (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177374.main := by
  intro h₁ h₂ n h
  rcases le_or_gt n 142 with hs|hs
  · exact Nat.fib_mono hs
  rcases le_or_gt n 1500000 with he|he
  · exact (h (initial n hs he)).elim
  · exact (h (tail h₁ h₂ n he.le)).elim

end OMA.R_oeis_a177374_R1
