import OMAStatements.S_oeis_a373116
import Mathlib

-- Reduction oeis-a373116.R1
-- Credit: @para1lel
/-!
A bound for zero-free Fibonacci numbers in arbitrary intervals.

Altassan and Luca, On a Curious Property of F₁₈₄, Fibonacci Quarterly 57
(2019), 363–365, obtain the exponent log₁₀ 9 by counting terminal words.
Here `zeroless` gives a uniform bound with exponent log₁₀(54000)/5 < 0.947.
For M = 10^(3k+6) use two successive words of 3k+6 digits. On each
progression with period 3M/2 the low word is constant and the second moves
along an affine line. A triangular weight and additive orthogonality bound
the number of hits on many lines. Cassini's identity and a count of square
collisions control the number of times a slope can recur.

Independently, `through_1500000` excludes every index from 86 to 1500000.
Four exceptional zero-free terms are excluded by coprime valuations of
their digit products. The remaining large-index argument needs two estimates
on successive blocks beyond the two words. Together they bound a sum of
products by six times the number of surviving indices. One zero-free value
alone would contribute more by the preceding sieve bound.
-/
namespace OMA.R_oeis_a373116_R1
open Finset OMA.S_oeis_a373116

open scoped Classical

/-- Marginal mean bound for two further decimal blocks, conditional on a
zero-free suffix. A block loses a factor of two for each zero. -/
def H1 : Prop :=
  ∀ k q : ℕ, 1 ≤ q → q < 100000 →
    let L := 1500000 * 100000^k
    let d := 2*(3*k+6)
    let w := 1000 + 150*k
    let X := fun j => Nat.fib (q*L+j)
    let S := (range L).filter fun j => ∀ i ∈ range d, X j/10^i%10 ≠ 0
    let W := fun a j => (10:ℝ)^14 * 233^k *
      (1/2:ℝ)^((range w).filter fun i => X j/10^(a+i)%10 = 0).card
    ∑ j ∈ S, (W d j + W (d+w) j) ≤ 2*(S.card:ℝ)

/-- One-sided bound for the product of the same weights centered at one. -/
def H2 : Prop :=
  ∀ k q : ℕ, 1 ≤ q → q < 100000 →
    let L := 1500000 * 100000^k
    let d := 2*(3*k+6)
    let w := 1000 + 150*k
    let X := fun j => Nat.fib (q*L+j)
    let S := (range L).filter fun j => ∀ i ∈ range d, X j/10^i%10 ≠ 0
    let W := fun a j => (10:ℝ)^14 * 233^k *
      (1/2:ℝ)^((range w).filter fun i => X j/10^(a+i)%10 = 0).card
    ∑ j ∈ S, (W d j - 1) * (W (d+w) j - 1) ≤ 4*(S.card:ℝ)

/-- The proposed final index really gives a positive square. -/
theorem at_85 : 0 < (Nat.digits 10 (Nat.fib 85)).prod ∧
    (Nat.digits 10 (Nat.fib 85)).prod = 194400^2 := by decide +kernel

-- Adapted from my decimal lifting argument in https://github.com/lefttosolve2/open-math-agents/pull/292906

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

noncomputable section
variable {M : ℕ} [NeZero M]

private abbrev ch (z : ZMod M) : ℂ := ZMod.stdAddChar z

private lemma orth (x y : ZMod M) :
    ∑ t : ZMod M, ch (t*(x-y)) = if x = y then (M:ℂ) else 0 := by
  by_cases h : x = y
  · simp [h,ch,AddChar.map_zero_eq_one,ZMod.card]
  rw [if_neg h]
  simp_rw [mul_comm _ (x-y)]
  exact AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar M) (sub_ne_zero.mpr h))

private def waves {α : Type} (s : Finset α) (f : α → ZMod M) (t : ZMod M) :=
  ∑ x ∈ s, ch (t*f x)

private lemma energy {α : Type} [DecidableEq α] (s : Finset α) (f : α → ZMod M)
    (hi : Set.InjOn f (s : Set α)) :
    ∑ t : ZMod M, ‖waves s f t‖^2 = (s.card : ℝ)*M := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have h (t : ZMod M) : ((‖waves s f t‖^2 : ℝ) : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, ch (t * (f x - f y)) := by
    rw [Complex.sq_norm,←Complex.mul_conj,waves,map_sum,sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_sub,sub_eq_add_neg, ch,ch,ch,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  simp_rw [h]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl (g:=fun _ => (M : ℂ)) ?_) (by simp)
  intro x hx
  rw [sum_comm]
  simp_rw [orth]
  rw [sum_eq_single_of_mem x hx]
  · simp
  · intro y hy hne
    exact if_neg (fun he => hne (hi hy hx he.symm))

private lemma mass_bound (s : Finset (ZMod M)) (D : ℕ) (h : s.card ≤ D^2) :
    ∑ t : ZMod M, ‖waves s id t‖ ≤ (M:ℝ)*D := by
  have hb := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod M)) (fun _ => (1:ℝ))
    (fun t => ‖waves s id t‖)
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    energy s id (Set.injOn_id _)] at hb
  have ha : (s.card : ℝ) ≤ (D:ℝ)^2 := by exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  exact hb.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha
    (Nat.cast_nonneg M)) (Nat.cast_nonneg M)).trans (by ring_nf; exact le_rfl))

private def line (J : ℕ) (d s : ZMod M) := waves (range J) (fun j => j • d) s

private lemma cancel_cycles (J : ℕ) (d s : ZMod M) (h : d*s ≠ 0) :
    line J d s = line (J % addOrderOf d) d s := by
  have hn : ch (d*s) ≠ 1 := by
    intro he
    apply (ZMod.isPrimitive_stdAddChar M) h
    ext t
    rw [AddChar.mulShift_apply,← ZMod.natCast_zmod_val t,← nsmul_eq_mul',
      AddChar.map_nsmul_eq_pow,show ZMod.stdAddChar (d*s) = 1 from he,one_pow]
    rfl
  have he (k : ℕ) : line k d s = (ch (d*s)^k-1)/(ch (d*s)-1) := by
    rw [← geom_sum_eq hn,line,waves]
    refine sum_congr rfl fun j _ => ?_
    rw [show s*(j • d) = j • (d*s) by simp only [nsmul_eq_mul];ring]
    exact AddChar.map_nsmul_eq_pow _ _ _
  rw [he,he,ch,←AddChar.map_nsmul_eq_pow,←AddChar.map_nsmul_eq_pow,
    ← smul_mul_assoc,← smul_mul_assoc,
    show (J % addOrderOf d) • d = J • d from nsmul_eq_nsmul_iff_modEq.mpr (Nat.mod_modEq _ _)]

private def errorMass (Y : Finset (ZMod M)) (J : ℕ) (s : ZMod M) : ℝ :=
  ∑ d : ZMod M, ‖waves Y id d‖ * ‖line (2*J % addOrderOf d) d s‖^2

private lemma err_nonneg (Y : Finset (ZMod M)) (J : ℕ) (s : ZMod M) :
    0 ≤ errorMass Y J s := sum_nonneg (fun _ _ => by positivity)

private lemma sum_errors (Y : Finset (ZMod M)) (D J : ℕ) (h : Y.card ≤ D^2) :
    ∑ s : ZMod M, errorMass Y J s ≤ (M:ℝ)*D*(2*J*M) := by
  unfold errorMass
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mass_bound Y D h)
    (by positivity : (0 : ℝ) ≤ 2*J*M))
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi : Set.InjOn (fun j : ℕ => j • d) ↑(range (2*J % addOrderOf d)) :=
    nsmul_injOn_Iio_addOrderOf.mono (fun _ h => lt_trans (mem_range.mp h)
      (Nat.mod_lt _ (addOrderOf_pos _)))
  unfold line
  rw [energy _ _ hi,card_range]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mod_le (2*J) (addOrderOf d)

private def hits (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :=
  (range J).filter fun j => x + j • s ∈ Y

private def grid (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :=
  (range (2*J) ×ˢ range (2*J)).filter fun p => x + p.1 • s - p.2 • s ∈ Y

omit [NeZero M] in
private lemma repeat_hits (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :
    J * (hits Y J x s).card ≤ (grid Y J x s).card := by
  rw [show J * (hits Y J x s).card = ((range J) ×ˢ hits Y J x s).card by
    rw [card_product,card_range]]
  refine card_le_card_of_injOn (fun p => (p.1+p.2,p.1)) ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hj,hy⟩ := mem_filter.mp hj
    simp only [mem_range] at hi hj
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩,?_⟩
    dsimp only
    rwa [add_smul,add_comm (i • s),← add_assoc,add_sub_cancel_right]
  · rintro ⟨a,b⟩ _ ⟨c,e⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega

private lemma grid_spectrum (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :
    (grid Y J x s).card * (M:ℂ) = ∑ d : ZMod M,
      (waves Y id d * (starRingEnd ℂ) (ch (d*x))) *
      ((starRingEnd ℂ) (line (2*J) d s) * line (2*J) d s) := by
  unfold grid
  rw [card_filter,Nat.cast_sum,sum_mul,sum_product]
  have eq (i j : ℕ) : ((↑(if x + i • s - j • s ∈ Y then 1 else 0 : ℕ)) : ℂ)*M =
      ∑ d : ZMod M, ∑ y ∈ Y, ch (d * (y - (x + i • s - j • s))) := by
    rw [sum_comm]
    simp_rw [orth]
    simp [apply_ite (Nat.cast : ℕ → ℂ),ite_mul]
  simp_rw [eq]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  unfold line waves
  rw [map_sum,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  change ch _ = ch (d*y) * (starRingEnd ℂ) (ch (d*x)) *
    ((starRingEnd ℂ) (ch (s*(i • d))) * ch (s*(j • d)))
  rw [show d*(y-(x+i • s-j • s)) = d*y + -(d*x) + (-(s*(i • d)) + s*(j • d)) by
    simp only [nsmul_eq_mul]; ring]
  simp only [ch,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

private lemma small_kernel (c : ℕ) :
    #{x : ZMod M | x * (c : ZMod M) = 0} ≤ M.gcd c := by
  let q := M / M.gcd c
  have hm : 0 < M := NeZero.pos _
  have he : q * M.gcd c = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hp : 0 < q := Nat.pos_of_ne_zero (fun hh => by rw [hh,zero_mul] at he; omega)
  have step (x : ZMod M) (hx : x * (c : ZMod M) = 0) : q * (x.val / q) = x.val := by
    have h : c*x.val ≡ c*0 [MOD M] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val,mul_comm,hx,mul_zero]
    exact Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_div_gcd hm h))
  rw [←card_range (M.gcd c)]
  refine card_le_card_of_injOn (fun x => x.val / q) ?_ ?_
  · intro x hx
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [mul_comm,he]
    exact x.val_lt
  · intro x hx y hy h
    apply ZMod.val_injective
    exact (step x (mem_filter.mp hx).2).symm.trans
      ((congrArg (q * ·) h).trans (step y (mem_filter.mp hy).2))

private lemma small_fiber (c : ℕ) (z : ZMod M) :
    #{x : ZMod M | x * (c : ZMod M) = z} ≤ M.gcd c := by
  by_cases hn : ∃ x : ZMod M, x * (c : ZMod M) = z
  · obtain ⟨x,rfl⟩ := hn
    refine le_trans (card_le_card_of_injOn (fun y => y-x) ?_ ?_) (small_kernel c)
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,by rw [sub_mul,(mem_filter.mp hy).2,sub_self]⟩
    · exact fun _ _ _ _ h => sub_left_inj.mp h
  · push Not at hn
    simp [hn]

private lemma waves_le {α : Type} (s : Finset α) (f : α → ZMod M) (t : ZMod M) :
    ‖waves s f t‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [ch,AddChar.norm_apply]

private lemma one_row (Y : Finset (ZMod M)) (J : ℕ) (x : ZMod M) (s : ℕ)
    (hs : M.gcd s ≤ 4) :
    (J:ℝ) * (hits Y J x s).card * M ≤ 16*Y.card*J^2 + errorMass Y J s := by
  have h0 := congrArg norm (grid_spectrum Y J x (s:ZMod M))
  rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast] at h0
  have h1 : (J:ℝ) * (hits Y J x s).card ≤ (grid Y J x s).card := by
    exact_mod_cast repeat_hits Y J x s
  refine (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg M)).trans ?_
  rw [h0]
  refine (norm_sum_le _ _).trans ?_
  have hb : (∑ d : ZMod M, if d*(s:ZMod M) = 0 then (Y.card:ℝ) * (2*J)^2 else 0) ≤
      16*(Y.card:ℝ)*J^2 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have hc : (↑(#{d : ZMod M | d*(s:ZMod M)=0}) : ℝ) ≤ 4 := by
      exact_mod_cast (small_kernel (M:=M) s).trans hs
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (Y.card:ℝ)*(2*J)^2)).trans
      (le_of_eq (by ring))
  refine le_trans ?_ (add_le_add_left hb (errorMass Y J s))
  unfold errorMass
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  simp only [norm_mul,Complex.norm_conj,ch,AddChar.norm_apply,mul_one,←sq]
  by_cases he : d*(s:ZMod M) = 0
  · rw [if_pos he]
    have hv : ‖line (2*J) d s‖ ≤ (2:ℝ)*J := by
      simpa [line] using waves_le (range (2*J)) (fun j => j • d) (s:ZMod M)
    exact le_add_of_le_of_nonneg (mul_le_mul (waves_le _ _ _) (pow_le_pow_left₀
      (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity)) (by positivity)
  · rw [if_neg he,zero_add,cancel_cycles _ _ _ he]

private def duplicates {α β : Type} [DecidableEq β] (A : Finset α) (f : α → β) :=
  (A ×ˢ A).filter fun p => f p.1 = f p.2

private lemma pair_sum {α β : Type} [DecidableEq β] [Fintype β] (A : Finset α) (f : α → β) :
    (duplicates A f).card = ∑ s, (A.filter fun a => f a = s).card ^ 2 := by
  have hs := sum_card_fiberwise_eq_card_filter (duplicates A f) univ (fun p => f p.1)
  simp only [mem_univ,filter_true] at hs
  rw [←hs]
  unfold duplicates
  refine sum_congr rfl fun s _ => ?_
  rw [sq,←card_product]
  congr 1
  ext p
  simp only [mem_product,mem_filter]
  grind

private lemma weighted_rows (Y : Finset (ZMod M)) (J D B : ℕ) (hJ : 0 < J) (hd : Y.card ≤ D^2)
    (A : Finset ℕ) (x : ℕ → ZMod M) (s : ℕ → ℕ) (hs : ∀ i ∈ A, M.gcd (s i) ≤ 4) :
    B * M * (∑ i ∈ A, (hits Y J (x i) (s i)).card) ≤
      16 * B * Y.card * J * A.card + 2 * B^2 * M^2 * D +
      J * M * (duplicates A (fun i => (s i : ZMod M))).card := by
  let f := fun i => (s i : ZMod M)
  let z := fun i => (hits Y J (x i) (f i)).card
  let U := fun d => A.filter fun i => f i = d
  have point (d : ZMod M) :
      (J:ℝ) * (B*M*∑ i ∈ U d, (z i:ℝ)) ≤
      16*B*Y.card*J^2*(U d).card + B^2*errorMass Y J d + J^2*M*(U d).card^2 := by
    have hn := err_nonneg Y J d
    rcases le_total (U d).card B with h|h
    · have hr (i : ℕ) (hi : i ∈ U d) := one_row Y J (x i) (s i) (hs i (mem_filter.mp hi).1)
      have hu : ∑ i ∈ U d, (J:ℝ) * z i * M ≤
          (U d).card * (16*(Y.card:ℝ)*J^2+errorMass Y J d) := by
        rw [← nsmul_eq_mul,← sum_const]
        refine sum_le_sum fun i hi => ?_
        conv_rhs => rw [← (mem_filter.mp hi).2]
        exact hr i hi
      rw [← sum_mul,← mul_sum] at hu
      have hp : ((U d).card:ℝ) ≤ B := by exact_mod_cast h
      have ht := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (B:ℝ)*errorMass Y J d)
      linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) B), ht,
        show 0 ≤ (J:ℝ)^2*M*(U d).card^2 by positivity]
    · have hz : ∑ i ∈ U d, (z i:ℝ) ≤ (U d).card * (J:ℝ) := by
        rw [← nsmul_eq_mul,← sum_const]
        refine sum_le_sum fun i _ => Nat.cast_le.mpr ?_
        exact (card_filter_le _ _).trans (card_range _).le
      have hh : (B:ℝ) ≤ (U d).card := by exact_mod_cast h
      apply le_add_of_nonneg_of_le (by positivity)
      calc
        _ ≤ (J:ℝ)*((U d).card*M*((U d).card*J : ℝ)) := by gcongr
        _ = _ := by ring
  have hu := sum_le_sum (s:=univ) (fun d _ => point d)
  have hcount : ∑ d, ((U d).card:ℝ) = (A.card:ℝ) := by
    norm_cast
    simpa [U] using sum_card_fiberwise_eq_card_filter A univ f
  have hpair : ∑ d, ((U d).card:ℝ)^2 = ((duplicates A f).card:ℝ) := by
    rw [pair_sum]; push_cast; rfl
  have hzsum : ∑ d, ∑ i ∈ U d, (z i:ℝ) = ∑ i ∈ A, (z i:ℝ) := sum_fiberwise A f _
  simp only [sum_add_distrib,←mul_sum,hcount,hpair,hzsum] at hu
  have he := mul_le_mul_of_nonneg_left (sum_errors Y D J hd) (sq_nonneg (B:ℝ))
  suffices (B:ℝ)*M*(∑ i ∈ A, (z i:ℝ)) ≤
      16*B*Y.card*J*A.card+2*B^2*M^2*D+J*M*(duplicates A f).card by
    exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < J by exact_mod_cast hJ)
  linarith only [hu,he]

private lemma gcd_total (M : ℕ) [NeZero M] :
    ∑ t : ZMod M, M.gcd t.val ≤ M.divisors.card * M := by
  have hm : M ≠ 0 := NeZero.ne _
  have hf : ∀ t ∈ (univ : Finset (ZMod M)), M.gcd t.val ∈ M.divisors :=
    fun t _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hm⟩
  rw [←sum_fiberwise_of_maps_to (g:=fun t => M.gcd t.val) hf,
    ← Nat.nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun d hd => ?_
  have h := (Nat.mem_divisors.mp hd).1
  have hp := Nat.pos_of_dvd_of_pos h (NeZero.pos M)
  have hcard : #{t : ZMod M | M.gcd t.val = d} ≤ M / d := by
    rw [←card_range (M / d)]
    refine card_le_card_of_injOn (fun t => t.val / d) ?_ ?_
    · intro t _
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [Nat.div_mul_cancel h]
      exact t.val_lt
    · have step (x : ZMod M) (hx : M.gcd x.val = d) : d * (x.val / d) = x.val :=
        Nat.mul_div_cancel' (hx ▸ Nat.gcd_dvd_right M x.val)
      intro a ha b hb he
      apply ZMod.val_injective
      exact (step a (mem_filter.mp ha).2).symm.trans
        ((congrArg (d * ·) he).trans (step b (mem_filter.mp hb).2))
  rw [sum_const_nat (m:=d) (fun t ht => (mem_filter.mp ht).2)]
  exact (Nat.mul_le_mul_right _ hcard).trans (Nat.div_mul_cancel h).le

private def level (c : ℕ) (z : ZMod M) :=
  (univ : Finset (ZMod M × ZMod M)).filter fun p => (p.1^2-p.2^2)*c = z

private lemma level_bound (c : ℕ) (z : ZMod M) :
    (level c z).card ≤ M.gcd (2*c) * (M.divisors.card * M) := by
  let g : ZMod M × ZMod M → ZMod M := fun p => p.1-p.2
  have e := sum_card_fiberwise_eq_card_filter (level c z) univ g
  simp only [mem_univ,filter_true] at e
  rw [←e]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (gcd_total M))
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hh : M.gcd (2*c*t.val) ≤ M.gcd (2*c) * M.gcd t.val :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (NeZero.pos M))
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos M))) (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_)
    ((small_fiber (2*c*t.val) (z+t^2*(c : ZMod M))).trans hh)
  · rintro ⟨x,y⟩ hp
    obtain ⟨ha,hg⟩ := mem_filter.mp hp
    have hz : (x^2-y^2)*(c:ZMod M)=z := (mem_filter.mp ha).2
    change x-y=t at hg
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val,←hz,←hg]
    ring
  · rintro ⟨x,y⟩ ha ⟨u,v⟩ hb he
    have ha' : x-y=t := (mem_filter.mp ha).2
    have hb' : u-v=t := (mem_filter.mp hb).2
    change x=u at he
    subst u
    exact Prod.ext rfl (sub_right_inj.mp (ha'.trans hb'.symm))

private lemma divisor_bound (k : ℕ) : (10^k : ℕ).divisors.card ≤ (k+1)^2 := by
  rw [show (10:ℕ)=2*5 by decide,mul_pow,Nat.divisors_mul]
  refine card_mul_le.trans ?_
  rw [Nat.divisors_prime_pow (by decide : Nat.Prime 2),Nat.divisors_prime_pow (by decide : Nat.Prime 5),
      card_map,card_map,card_range,sq]

open Nat (fib)

private lemma cassini (n : ℕ) (R : Type) [CommRing R] :
    (fib (n+1) : R)^2 - (fib n : R)*fib (n+1) - (fib n : R)^2 = (-1:R)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two,Nat.cast_add,pow_succ (-1:R) n,←ih]
    ring

private lemma trace_zero {k a b : ℕ} (h : Jump (P k) (E k) a b) : E k ∣ 2*a+b := by
  have he : Even (P k) := (show Even 15000 by decide).mul_right _
  have h0 : fib (P k) = E k * b := by simpa using h 0
  have h1 : fib (P k+1) = 1 + E k * (a+b) := by simpa [add_comm (P k)] using h 1
  have hc := cassini (P k) ℤ
  rw [he.neg_one_pow,h1,h0] at hc
  push_cast at hc
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(b:ℤ)^2-a^2-a*b,?_⟩
  apply mul_left_cancel₀ (show (E k : ℤ) ≠ 0 by unfold E; positivity)
  push_cast
  linear_combination hc

private def shiftCoeff (a b n : ℕ) := a*fib n+b*fib (n+1)

omit [NeZero M] in
private lemma sq_slope (a b n : ℕ) (h : M ∣ 2*a+b) :
    (2*(shiftCoeff a b n : ZMod M))^2 = (fib n : ZMod M)^2 * ((5*b^2 : ℕ) : ZMod M) +
      4*(b:ZMod M)^2*(-1)^n := by
  have ht := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at ht
  unfold shiftCoeff
  push_cast
  rw [show (2:ZMod M)*(a*fib n+b*fib (n+1)) =
    b*(2*(fib (n+1):ZMod M)-fib n) by linear_combination (fib n : ZMod M) * ht]
  linear_combination 4*(b : ZMod M)^2 * cassini n (ZMod M)

private lemma gcd_small {s : ℕ} (hs : s.gcd 40 ∣ 4) (k : ℕ) : (10^k).gcd s ∣ 4 := by
  have hd : s.gcd 40 ∣ s := Nat.gcd_dvd_left _ _
  have hp := Nat.gcd_pos_of_pos_right s (by decide : 0 < 40)
  have h10 : 10 ∣ 40 / s.gcd 40 := by
    rw [Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_right _ _)]
    exact Nat.mul_dvd_mul hs (dvd_refl 10)
  have hu := (Nat.coprime_div_gcd_div_gcd hp).of_dvd_right h10
  have hh : (10^k).gcd s ∣ s.gcd 40 := by
    apply (hu.pow_right k).symm.of_dvd_left (Nat.gcd_dvd_left _ _) |>.dvd_of_dvd_mul_left
    rw [Nat.div_mul_cancel hd]
    exact Nat.gcd_dvd_right _ _
  exact hh.trans hs

private lemma admissible {a b : ℕ} (ha : a ≡ 31 [MOD 40]) (hb : b ≡ 18 [MOD 40])
    (k n : ℕ) : (10^k).gcd (shiftCoeff a b n) ≤ 4 := by
  apply Nat.le_of_dvd (by decide : 0 < 4)
  apply gcd_small
  have hh := repeat_cycle (n%12) (n/12)
  rw [Nat.mod_add_div] at hh
  have hs : shiftCoeff a b n ≡ slope (n%12) [MOD 40] :=
    ((ha.mul_right (fib n)).add (hb.mul_right (fib (n+1)))).trans hh
  rw [hs.gcd_eq]
  exact (show ∀ i : Fin 12, (slope i.val).gcd 40 ∣ 4 by unfold slope; decide +kernel)
    ⟨n%12,Nat.mod_lt _ (by decide)⟩

private lemma level_cost {b : ℕ} (hb : b ≡ 18 [MOD 40]) (k : ℕ) :
    (10^k).gcd (2*(5*b^2)) ≤ 160 := by
  have hu : (10^k).gcd b ∣ 4 := gcd_small (by rw [hb.gcd_eq];decide) k
  apply Nat.le_of_dvd (by decide : 0 < 160)
  rw [←mul_assoc,sq]
  exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _)
    ((Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul hu hu)))

omit [NeZero M] in
private lemma fibers (A : Finset ℕ) (F : ℕ → ZMod M) (C : ℕ)
    (hf : ∀ z : ZMod M, (A.filter fun i => F i = z).card ≤ C) (s : ℕ → ZMod M)
    (T : Finset (ZMod M × ZMod M)) (ht : ∀ i j, s i = s j → (F i,F j) ∈ T) :
    (duplicates A s).card ≤ C^2 * T.card := by
  refine card_le_mul_card_image_of_maps_to (t:=T) (f:=fun p : ℕ × ℕ => (F p.1,F p.2))
    (fun p hp => ht _ _ (mem_filter.mp hp).2) _ ?_
  intro z _
  rw [sq]
  refine le_trans (card_le_card ?_) ((card_product _ _).le.trans
    (Nat.mul_le_mul (hf z.1) (hf z.2)))
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h1,congrArg Prod.fst h⟩,
    mem_filter.mpr ⟨h2,congrArg Prod.snd h⟩⟩

private lemma collision_count (a b u : ℕ) (ht : M ∣ 2*a+b) (hc : M.gcd (2*(5*b^2)) ≤ 160)
    (A : Finset ℕ) (hf : ∀ z : ZMod M, (A.filter fun i => (fib (u+i):ZMod M) = z).card ≤ 1500000) :
    (duplicates A (fun i => (shiftCoeff a b (u+i) : ZMod M))).card ≤
      1500000^2 * (4 * (160 * (M.divisors.card * M))) := by
  let W : Finset (ZMod M) := {1,-1}
  let T (p : ZMod M × ZMod M) := level (5*b^2) (4*(b:ZMod M)^2*(p.2-p.1))
  have hw : W.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hT : ((W ×ˢ W).biUnion T).card ≤ 4 * (160 * (M.divisors.card * M)) := by
    refine card_biUnion_le.trans ?_
    have h4 : (W ×ˢ W).card ≤ 4 := by rw [card_product]; exact Nat.mul_le_mul hw hw
    refine le_trans ?_ (Nat.mul_le_mul_right _ h4)
    rw [← Nat.nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun p _ => (level_bound _ _).trans (Nat.mul_le_mul_right _ hc))
  refine le_trans (fibers A _ _ hf _ _ ?_) (Nat.mul_le_mul_left _ hT)
  intro i j he
  have hsign (n : ℕ) : (-1:ZMod M)^n ∈ W := by
    simpa [W] using neg_one_pow_eq_or (ZMod M) n
  refine mem_biUnion.mpr ⟨(((-1:ZMod M)^(u+i)),(-1:ZMod M)^(u+j)),
    mem_product.mpr ⟨hsign _,hsign _⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have hu := sq_slope a b (u+i) ht
  rw [he,sq_slope a b (u+j) ht] at hu
  dsimp only
  linear_combination -hu

private lemma residue_cap (x k : ℕ) (z : ZMod (10^(k+6))) :
    ((range (1500000*10^k)).filter fun i => (fib (x+i) : ZMod (10^(k+6))) = z).card ≤ 1500000 := by
  let j := z.val / 10^6
  have hj : j < 10^k := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10^6),←pow_add]
    exact z.val_lt
  have hp (i : ℕ) (h : (fib (x+i) : ZMod (10^(k+6))) = z) : fib (x+i) / 10^6 % 10^k = j := by
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast] at he
    unfold j
    rw [←he,pow_add,Nat.mod_mul_left_div_self]
  have hu := uniform x k (fun y => if y=j then 1 else 0)
  rw [sum_ite_eq',if_pos (mem_range.mpr hj),mul_one] at hu
  rw [card_filter]
  conv_rhs => rw [←hu]
  refine sum_le_sum fun i _ => ?_
  split_ifs with he h' <;> first | omega | exact (h' (hp i he)).elim

private def clean : ℕ → ℕ → ℕ
  | 0,_ => 1
  | d+1,x => if x%10=0 then 0 else clean d (x/10)

private lemma clean_sum (k : ℕ) : ∑ i ∈ range (10^k), clean k i = 9^k := by
  induction k with
  | zero => simp [clean]
  | succ k ih =>
    rw [pow_succ,groups,pow_succ,←ih,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have h (j : ℕ) (hj : j < 10) : clean (k+1) (i*10+j) = if j=0 then 0 else clean k i := by
      rw [clean,add_comm (i*10),Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (by decide),
        Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,zero_add]
    refine (sum_congr rfl (fun j hj => h j (mem_range.mp hj))).trans ?_
    simp only [sum_range_succ,sum_range_zero]
    norm_num
    ring

private def palette (k : ℕ) := (range (10^k)).filter (fun i => clean k i = 1)

private def colors (k : ℕ) : Finset (ZMod (10^k)) := (palette k).image Nat.cast

private lemma color_card (k : ℕ) : (colors k).card ≤ 9^k := by
  refine card_image_le.trans ?_
  unfold palette
  rw [card_filter,←clean_sum]
  exact sum_le_sum (fun i _ => by split <;> omega)

private lemma digit_nonzero {n i : ℕ} (h : 0 ∉ Nat.digits 10 n) (hl : 10^i ≤ n) :
    n / 10^i % 10 ≠ 0 := by
  have ha : i < (Nat.digits 10 n).length := by
    by_contra! hn
    exact (Nat.lt_base_pow_length_digits (m:=n) (by decide : 1<10)).not_ge
      ((Nat.pow_le_pow_right (by decide) hn).trans hl)
  rw [←Nat.getD_digits _ _ (by decide : 2 ≤ 10),List.getD_eq_getElem _ _ ha]
  exact fun he => h (he ▸ List.getElem_mem ha)

private lemma in_color {n : ℕ} (d k : ℕ) (h0 : ∀ i < d+k, n / 10^i % 10 ≠ 0) :
    ((n / 10^d : ℕ) : ZMod (10^k)) ∈ colors k := by
  have claim (r j : ℕ) (hr : j+r ≤ d+k) : clean r (n/10^j%10^r) = 1 := by
    induction r generalizing j with
    | zero => rfl
    | succ r ih =>
      rw [clean,pow_succ',Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),if_neg (h0 j (by omega)),
        Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,←pow_succ]
      exact ih _ (by omega)
  exact mem_image.mpr ⟨n/10^d%10^k,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    claim k d le_rfl⟩,(ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _)⟩

private lemma affine {k a b : ℕ} (h : Jump (P (k+2)) (E (k+2)) a b) (n j : ℕ) :
    let m := 10^(k+6)
    let x := fib n / m
    ((fib (n+P (k+2)*j) / m : ℕ) : ZMod (10^(k+6))) = (x : ZMod (10^(k+6))) +
      j • (shiftCoeff a b n : ZMod (10^(k+6))) := by
  dsimp only
  have he : E (k+2) = 10^(k+6) := by unfold E; rw [pow_add,pow_add]; ring
  obtain ⟨u,v,hu,ha,hb⟩ := iterate_jump h j
  rw [hu,he,Nat.add_mul_div_left _ _ (by positivity),nsmul_eq_mul,←Nat.cast_mul,←Nat.cast_add]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  rw [←he,shiftCoeff,mul_add j,mul_assoc j a (fib n) |>.symm,mul_assoc j b (fib (n+1)) |>.symm]
  exact ((ha.mul_right _).add (hb.mul_right _)).add_left _

private lemma absorb (k : ℕ) : (3*k+7)^2*50000^k ≤ 10000*54000^k := by
  suffices (3*k+100)^2*50000^k ≤ 10000*54000^k by
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)).trans this
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 50000,pow_succ 54000,←mul_assoc 10000]
    refine le_trans ?_ (Nat.mul_le_mul_right 54000 ih)
    have h : (3*(k+1)+100)^2*50000 ≤ (3*k+100)^2*54000 := by
      linarith only [Nat.zero_le k,Nat.zero_le (k^2)]
    calc
      _ = (3*(k+1)+100)^2*50000 * 50000^k := by ring
      _ ≤ (3*k+100)^2*54000 * 50000^k := Nat.mul_le_mul_right _ h
      _ = _ := by ring

private lemma balance (k Z : ℕ)
    (h : 2^k * 10^(3*k+6) * Z ≤
      16 * 2^k * 9^(3*k+6) * 100^k * (1500000 * 9^(3*k+6)) +
      2 * (2^k)^2 * (10^(3*k+6))^2 * 3^(3*k+6) +
      100^k * 10^(3*k+6) * (1500000^2 * (4 * (160 * ((3*k+7)^2 * 10^(3*k+6)))))) :
    Z ≤ 10^26*54000^k := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k * 10^(3*k+6) by positivity)
  refine h.trans ?_
  have ha : (2*9^3*100*9^3)^k ≤ (2*10^3*54000)^k := Nat.pow_le_pow_left (by decide) _
  have hb := Nat.mul_le_mul_left ((2*10^3)^k) (absorb k)
  have he : (2*2*10^3*10^3*3^3)^k = (2*10^3*54000)^k := by rfl
  have hf : (2*10^3*50000)^k = (100*10^3*10^3)^k := by rfl
  have hh : (3*k+7)^2 * (100*10^3*10^3)^k ≤ 10000*(2*10^3*54000)^k := by
    rw [←hf,mul_pow (2*10^3) 50000,mul_pow (2*10^3) 54000]
    convert hb using 1 <;> ring
  have hp := Nat.zero_le ((2*10^3*54000)^k)
  simp only [pow_add,pow_mul,mul_pow] at ha he hh hp ⊢
  linarith only [ha,he,hh,hp]

open scoped Classical
private def screened (u k : ℕ) :=
  (range (1500000*100000^k)).filter fun j =>
    ∀ i ∈ range (2*(3*k+6)), fib (u+j)/10^i%10 ≠ 0

private lemma sieve_bound (u k : ℕ) : (screened u k).card ≤ 10^26*54000^k := by
  let d := 3*k+6
  let m := 10^d
  let N := 1500000*10^(3*k)
  let Y := colors d
  let A := (range N).filter fun i => (fib (u+i) : ZMod m) ∈ Y
  have hA (z : ZMod m) : (A.filter fun i => (fib (u+i) : ZMod m) = z).card ≤ 1500000 := by
    refine le_trans (card_le_card ?_) (residue_cap u (3*k) z)
    exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have hY : Y.card ≤ 9^d := color_card d
  have ha : A.card ≤ 1500000*9^d := by
    refine le_trans (card_le_mul_card_image_of_maps_to (t:=Y)
      (f:=fun i => (fib (u+i):ZMod m)) (fun i hi => (mem_filter.mp hi).2)
      _ (fun z _ => hA z)) (Nat.mul_le_mul_left _ hY)
  obtain ⟨a,b,hj,ha',hb'⟩ := jump (3*k+2)
  let s := fun i => shiftCoeff a b (u+i)
  let x := fun i => ((fib (u+i)/m : ℕ) : ZMod m)
  have he : E (3*k+2) = m := by unfold E m d;rw [pow_add,pow_add];ring
  have hp : P (3*k+2) = N := by unfold P N;rw [pow_add];ring
  have ht : m ∣ 2*a+b := he ▸ trace_zero hj
  have hc : (duplicates A (fun i => (s i : ZMod m))).card ≤
      1500000^2 * (4 * (160 * ((3*k+7)^2 * m))) := by
    refine (collision_count _ _ u ht (level_cost hb' d) A hA).trans ?_
    have hd : m.divisors.card ≤ (3*k+7)^2 := divisor_bound d
    gcongr
  have hrows := weighted_rows Y (100^k) (3^d) (2^k) (by positivity)
    (hY.trans (by rw [←pow_mul,mul_comm d, pow_mul]; exact le_rfl)) A x s
    (fun i _ => admissible ha' hb' d (u+i))
  have hsize : (∑ i ∈ A, (hits Y (100^k) (x i) (s i)).card) ≤ 10^26*54000^k := by
    apply balance
    refine hrows.trans ?_
    change 16 * 2^k * Y.card * 100^k * A.card + 2 * (2^k)^2 * m^2 * 3^d +
      100^k*m*(duplicates A (fun i => (s i : ZMod m))).card ≤
      16 * 2^k * 9^d * 100^k * (1500000*9^d) + 2 * (2^k)^2 * m^2 * 3^d +
      100^k*m*(1500000^2*(4*(160*((3*k+7)^2*m))))
    gcongr
  refine le_trans ?_ hsize
  have hN : 1500000*100000^k = N * 100^k := by
    unfold N
    rw [show (100000:ℕ) = 10^3*100 by decide,mul_pow,←pow_mul,mul_assoc]
  change ((range (1500000*100000^k)).filter fun t => ∀ r ∈ range (2*d),
    fib (u+t)/10^r%10 ≠ 0).card ≤ _
  rw [card_filter,hN,rows]
  conv_rhs => unfold A;rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  rw [show (if (fib (u+i):ZMod m) ∈ Y then (hits Y (100^k) (x i) (s i)).card else 0) =
    ∑ j ∈ range (100^k), if (fib (u+i):ZMod m) ∈ Y ∧ x i + j • (s i:ZMod m) ∈ Y then 1 else 0 by
      by_cases h : (fib (u+i):ZMod m) ∈ Y
      · simp only [h,if_true,true_and,hits,card_filter]
      · simp [h]]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h h' <;> try omega
  apply (h' ?_).elim
  rw [←add_assoc,←hp] at h
  have hl := in_color (n:=fib (u+i+P (3*k+2)*j)) 0 d
    (fun r hr => h r (mem_range.mpr (by omega)))
  have hu := in_color (n:=fib (u+i+P (3*k+2)*j)) d d
    (fun r hr => h r (mem_range.mpr (by omega)))
  obtain ⟨p,q,hs,_,_⟩ := iterate_jump hj j
  rw [pow_zero,Nat.div_one,hs,he,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] at hl
  rw [affine hj] at hu
  exact ⟨hl,hu⟩

private lemma fib_size {n i : ℕ} (h : 10*i+1 ≤ n) : 10^i ≤ fib n := by
  refine le_trans ?_ (Nat.fib_mono h)
  clear h
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 10*(i+1)+1 = 10*i+9+1+1 by omega,show 10*i+9+1 = 10*i+10 by omega,
      Nat.fib_add, pow_succ]
    exact le_add_of_nonneg_of_le (Nat.zero_le _) (Nat.mul_le_mul ih (by decide))

/-- A uniform interval bound for indices of Fibonacci numbers with no zero digit.
The exponent log(54000)/log(100000) is less than 0.947. -/
theorem zeroless (u k : ℕ) :
    ((range (1500000*100000^k)).filter fun j => 0 ∉ Nat.digits 10 (fib (u+j))).card ≤
      10^26*54000^k + (60*k+121) := by
  refine le_trans (card_le_card ?_) ((card_union_le (screened u k) (range (60*k+121))).trans
    (Nat.add_le_add (sieve_bound u k) (card_range _).le))
  intro j hj
  obtain ⟨hj,hz⟩ := mem_filter.mp hj
  rw [mem_union,mem_range]
  by_cases ht : j < 60*k+121
  · exact Or.inr ht
  left
  have insertFiltered (p : ℕ → Prop) (dec : DecidablePred p) (s : Finset ℕ) :
      j ∈ s → p j → j ∈ @Finset.filter ℕ p dec s := fun x y => mem_filter.mpr ⟨x,y⟩
  unfold screened
  refine insertFiltered _ _ _ hj ?_
  intro i hi
  have := mem_range.mp hi
  exact digit_nonzero hz (fib_size (by omega))

end

private lemma enough_digits (k : ℕ) : 10*(2*(3*k+6)+2*(1000+150*k))+1 ≤
    1500000 * 100000^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,←mul_assoc]; omega

private lemma tail (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 1500000 ≤ n) :
    0 ∈ Nat.digits 10 (fib n) := by
  let k := Nat.log 100000 (n/1500000)
  let L := 1500000 * 100000^k
  let q := n/L
  let d := 2*(3*k+6)
  let w := 1000 + 150*k
  have hL : 0 < L := by unfold L; positivity
  have hmin : L ≤ n := by
    unfold L
    rw [mul_comm,←Nat.le_div_iff_mul_le (by decide)]
    exact Nat.pow_log_le_self _ (by omega)
  have hq : 1 ≤ q := Nat.div_pos hmin hL
  have hq' : q < 100000 := by
    have h : n/1500000 < 100000^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.div_lt_iff_lt_mul (by decide),pow_succ] at h
    exact (Nat.div_lt_iff_lt_mul hL).mpr (by unfold L;convert h using 1; ring)
  let X := fun j => fib (q*L+j)
  let S := (range L).filter fun j => ∀ i ∈ range d, X j/10^i%10 ≠ 0
  let W := fun a j => (10:ℝ)^14 * 233^k *
    (1/2:ℝ)^((range w).filter fun i => X j/10^(a+i)%10 = 0).card
  have ha : ∑ j ∈ S, (W d j + W (d+w) j) ≤ 2*(S.card:ℝ) := h₁ k q hq hq'
  have hb : ∑ j ∈ S, (W d j - 1) * (W (d+w) j - 1) ≤ 4*(S.card:ℝ) := h₂ k q hq hq'
  have prod : ∑ j ∈ S, W d j * W (d+w) j ≤ 6*(S.card:ℝ) := by
    have he := add_le_add ha hb
    rw [←sum_add_distrib] at he
    refine (sum_le_sum ?_).trans (he.trans (by linarith))
    intro i _
    linarith
  by_contra h
  have he : q*L+n%L=n := by unfold q; rw [mul_comm,Nat.div_add_mod]
  have hz (i : ℕ) (hi : i < d + 2*w) : X (n%L)/10^i%10 ≠ 0 := by
    unfold X
    rw [he]
    have hm : 10*(d+2*w)+1 ≤ n := (enough_digits k).trans hmin
    exact digit_nonzero h (fib_size (by omega))
  have hs : n%L ∈ S := by
    unfold S
    rw [mem_filter]
    exact ⟨mem_range.mpr (Nat.mod_lt _ hL),fun i hi => hz i (by have := mem_range.mp hi;omega)⟩
  have hw (a : ℕ) (ha : a ≤ d+w) : W a (n%L) = 10^14 * 233^k := by
    have empty : ((range w).filter fun i => X (n%L)/10^(a+i)%10 = 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨h₀,h₁⟩ := mem_filter.mp hi
      exact hz _ (by have := mem_range.mp h₀;omega) h₁
    unfold W
    rw [empty,card_empty,pow_zero,mul_one]
  have hcard : S.card ≤ 10^26*54000^k := by
    have eq_filter (p : ℕ → Prop) (a b : DecidablePred p) (r : Finset ℕ) :
        @Finset.filter ℕ p a r = @Finset.filter ℕ p b r := by rw [Subsingleton.elim a b]
    have hu : S = screened (q*L) k := eq_filter _ _ _ _
    rw [hu]
    exact sieve_bound _ _
  have hm := (single_le_sum (f:=fun j => W d j * W (d+w) j)
    (fun _ _ => by unfold W;positivity) hs).trans prod
  rw [hw d (by omega),hw (d+w) le_rfl,←sq,mul_pow] at hm
  have hcard' : (S.card:ℝ) ≤ 10^26*54000^k := by exact_mod_cast hcard
  have hpow : (54000:ℝ)^k ≤ ((233:ℝ)^k)^2 := by
    rw [←pow_mul,mul_comm k,pow_mul]
    gcongr <;> norm_num
  linarith only [hm,hcard',hpow,show 0 < (54000:ℝ)^k by positivity]

private lemma no_power {x p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : x ≠ 0) (hi : p^i ∣ x ∧ ¬p^(i+1) ∣ x) (hj : q^j ∣ x ∧ ¬q^(j+1) ∣ x)
    (hc : i.gcd j = 1) : ¬ IsPerfectPower x := by
  rintro ⟨a,b,hb,he⟩
  have mult (r t : ℕ) (hr : r.Prime) (ht : r^t ∣ x ∧ ¬r^(t+1) ∣ x) : b ∣ t := by
    simp only [hr.pow_dvd_iff_le_factorization hx] at ht
    have hh : t = x.factorization r := by omega
    rw [hh,he,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  have h := Nat.dvd_gcd (mult p i hp hi) (mult q j hq hj)
  rw [hc,Nat.dvd_one] at h
  omega

set_option maxRecDepth 5000 in
private theorem small_cases {n : ℕ} (hl : 86 ≤ n) (hu : n < 1441)
    (h : 0 < (Nat.digits 10 (fib n)).prod) : ¬ IsPerfectPower (Nat.digits 10 (fib n)).prod := by
  have ht : ∀ j : Fin 1355, let r := 86+j.val
      (Nat.digits 10 (fast 11 r).1).prod = 0 ∨ r = 87 ∨ r = 97 ∨ r = 125 ∨ r = 184 := by
    decide +kernel
  have hs := ht ⟨n-86,by omega⟩
  dsimp only at hs
  rw [Nat.add_sub_of_le hl,fast_eq _ _ (by omega)] at hs
  rcases hs with hz | rfl | rfl | rfl | rfl
  · exact (h.ne' hz).elim
  · apply no_power (p:=5) (q:=7) (i:=1) (j:=2) <;> decide +kernel
  · apply no_power (p:=3) (q:=7) (i:=7) (j:=2) <;> decide +kernel
  · apply no_power (p:=2) (q:=3) (i:=15) (j:=4) <;> decide +kernel
  · apply no_power (p:=5) (q:=7) (i:=1) (j:=7) <;> decide +kernel

-- As in my A177374 verification (PR #292906), scan triples of digits.
-- Here the width check is essential so that a leading zero cannot count.
private def mask : ℕ :=
  10474179933394597467726548707684898551330706708352964598485564440733015356271535262852715026913072505511357750976223600622410941766536748593662606318201510288790698349523531789395293954573025091523002968516900815330780323851510014232388042492176305487479510897439294047888846654676470875882021453823

private def found : ℕ → ℕ → Bool
  | 0, _ => false
  | j+1, x => if (mask >>> (x%1000))%2 = 1 then true else found j (x/1000)

set_option maxRecDepth 5000 in
private lemma found_ok {k x : ℕ} (h : found k x) : ∃ i < 3*k, x/10^i%10=0 := by
  have bits : ∀ i : Fin 1000, (mask >>> i.val)%2 = 1 →
      i.val%10=0 ∨ i.val/10%10=0 ∨ i.val/100%10=0 := by decide +kernel
  induction k generalizing x with
  | zero => simp [found] at h
  | succ k ih =>
    rw [found] at h
    split at h
    · rename_i h1
      have ht : x%1000%10=0 ∨ x%1000/10%10=0 ∨ x%1000/100%10=0 :=
        bits ⟨x%1000,Nat.mod_lt _ (by decide)⟩ h1
      rcases ht with h|h|h
      · exact ⟨0,by omega,by simp only [pow_zero,Nat.div_one];omega⟩
      · exact ⟨1,by omega,by rw [pow_one];omega⟩
      · exact ⟨2,by omega,by change x/100%10=0;omega⟩
    · obtain ⟨i,hi,hz⟩ := ih h
      refine ⟨3+i,by omega,?_⟩
      rw [pow_add,←Nat.div_div_eq_div_mul]
      exact hz

private def widthMod := 10^144

private def loop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, x, y => found 48 x && loop k y ((x+y)%widthMod)

private def Segment (a b : ℕ) := ∀ i, a ≤ i → i < b → 0 ∈ Nat.digits 10 (fib i)

private lemma loop_ok {n k : ℕ} (hn : 1441 ≤ n)
    (h : loop k (fib n%widthMod) (fib (n+1)%widthMod)) : Segment n (n+k) := by
  induction k generalizing n with
  | zero => intro i hl hu;omega
  | succ k ih =>
    rw [loop,Bool.and_eq_true,Nat.mod_add_mod,Nat.add_mod_mod,←Nat.fib_add_two] at h
    intro i hl hu
    rcases eq_or_lt_of_le hl with rfl|hlt
    · obtain ⟨r,hr,hz⟩ := found_ok h.1
      by_contra he
      apply digit_nonzero he (fib_size (i:=r) (by omega))
      have hd : 10^(r+1) ∣ widthMod := pow_dvd_pow _ (by omega : r+1 ≤ 144)
      rw [pow_succ'] at hd
      have ht := congrArg (fun v => v / 10^r) (Nat.mod_mod_of_dvd (fib n) hd)
      simp only [Nat.mod_mul_left_div_self] at ht
      exact ht.symm.trans hz
    · exact ih (n:=n+1) (by omega) h.2 i hlt (by omega)

private lemma checked {a b : ℕ} (h : 1441 ≤ a ∧ a < 2^21 ∧
    loop (b-a) ((fast 21 a).1%widthMod) ((fast 21 a).2%widthMod)) : Segment a b := by
  rw [fast_eq _ _ h.2.1] at h
  intro i hl hu
  exact loop_ok (n:=a) h.1 h.2.2 i hl (by omega)

private lemma append_segment {a b c : ℕ} (l : Segment a b) (r : Segment b c) : Segment a c := by
  intro i hl hu
  rcases lt_or_ge i b with h|h
  · exact l i hl h
  · exact r i h hu
set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem finite_segment : Segment 1441 1500001 := by
  have c0 : Segment 1441 4513 := checked (by decide +kernel)
  have c1 : Segment 4513 7585 := checked (by decide +kernel)
  have c2 : Segment 7585 10657 := checked (by decide +kernel)
  have c3 : Segment 10657 13729 := checked (by decide +kernel)
  have c4 : Segment 13729 16801 := checked (by decide +kernel)
  have c5 : Segment 16801 19873 := checked (by decide +kernel)
  have c6 : Segment 19873 22945 := checked (by decide +kernel)
  have c7 : Segment 22945 26017 := checked (by decide +kernel)
  have c8 : Segment 26017 29089 := checked (by decide +kernel)
  have c9 : Segment 29089 32161 := checked (by decide +kernel)
  have c10 : Segment 32161 35233 := checked (by decide +kernel)
  have c11 : Segment 35233 38305 := checked (by decide +kernel)
  have c12 : Segment 38305 41377 := checked (by decide +kernel)
  have c13 : Segment 41377 44449 := checked (by decide +kernel)
  have c14 : Segment 44449 47521 := checked (by decide +kernel)
  have c15 : Segment 47521 50593 := checked (by decide +kernel)
  have c16 : Segment 50593 53665 := checked (by decide +kernel)
  have c17 : Segment 53665 56737 := checked (by decide +kernel)
  have c18 : Segment 56737 59809 := checked (by decide +kernel)
  have c19 : Segment 59809 62881 := checked (by decide +kernel)
  have c20 : Segment 62881 65953 := checked (by decide +kernel)
  have c21 : Segment 65953 69025 := checked (by decide +kernel)
  have c22 : Segment 69025 72097 := checked (by decide +kernel)
  have c23 : Segment 72097 75169 := checked (by decide +kernel)
  have c24 : Segment 75169 78241 := checked (by decide +kernel)
  have c25 : Segment 78241 81313 := checked (by decide +kernel)
  have c26 : Segment 81313 84385 := checked (by decide +kernel)
  have c27 : Segment 84385 87457 := checked (by decide +kernel)
  have c28 : Segment 87457 90529 := checked (by decide +kernel)
  have c29 : Segment 90529 93601 := checked (by decide +kernel)
  have c30 : Segment 93601 96673 := checked (by decide +kernel)
  have c31 : Segment 96673 99745 := checked (by decide +kernel)
  have c32 : Segment 99745 102817 := checked (by decide +kernel)
  have c33 : Segment 102817 105889 := checked (by decide +kernel)
  have c34 : Segment 105889 108961 := checked (by decide +kernel)
  have c35 : Segment 108961 112033 := checked (by decide +kernel)
  have c36 : Segment 112033 115105 := checked (by decide +kernel)
  have c37 : Segment 115105 118177 := checked (by decide +kernel)
  have c38 : Segment 118177 121249 := checked (by decide +kernel)
  have c39 : Segment 121249 124321 := checked (by decide +kernel)
  have c40 : Segment 124321 127393 := checked (by decide +kernel)
  have c41 : Segment 127393 130465 := checked (by decide +kernel)
  have c42 : Segment 130465 133537 := checked (by decide +kernel)
  have c43 : Segment 133537 136609 := checked (by decide +kernel)
  have c44 : Segment 136609 139681 := checked (by decide +kernel)
  have c45 : Segment 139681 142753 := checked (by decide +kernel)
  have c46 : Segment 142753 145825 := checked (by decide +kernel)
  have c47 : Segment 145825 148897 := checked (by decide +kernel)
  have c48 : Segment 148897 151969 := checked (by decide +kernel)
  have c49 : Segment 151969 155041 := checked (by decide +kernel)
  have c50 : Segment 155041 158113 := checked (by decide +kernel)
  have c51 : Segment 158113 161185 := checked (by decide +kernel)
  have c52 : Segment 161185 164257 := checked (by decide +kernel)
  have c53 : Segment 164257 167329 := checked (by decide +kernel)
  have c54 : Segment 167329 170401 := checked (by decide +kernel)
  have c55 : Segment 170401 173473 := checked (by decide +kernel)
  have c56 : Segment 173473 176545 := checked (by decide +kernel)
  have c57 : Segment 176545 179617 := checked (by decide +kernel)
  have c58 : Segment 179617 182689 := checked (by decide +kernel)
  have c59 : Segment 182689 185761 := checked (by decide +kernel)
  have c60 : Segment 185761 188833 := checked (by decide +kernel)
  have c61 : Segment 188833 191905 := checked (by decide +kernel)
  have c62 : Segment 191905 194977 := checked (by decide +kernel)
  have c63 : Segment 194977 198049 := checked (by decide +kernel)
  have c64 : Segment 198049 201121 := checked (by decide +kernel)
  have c65 : Segment 201121 204193 := checked (by decide +kernel)
  have c66 : Segment 204193 207265 := checked (by decide +kernel)
  have c67 : Segment 207265 210337 := checked (by decide +kernel)
  have c68 : Segment 210337 213409 := checked (by decide +kernel)
  have c69 : Segment 213409 216481 := checked (by decide +kernel)
  have c70 : Segment 216481 219553 := checked (by decide +kernel)
  have c71 : Segment 219553 222625 := checked (by decide +kernel)
  have c72 : Segment 222625 225697 := checked (by decide +kernel)
  have c73 : Segment 225697 228769 := checked (by decide +kernel)
  have c74 : Segment 228769 231841 := checked (by decide +kernel)
  have c75 : Segment 231841 234913 := checked (by decide +kernel)
  have c76 : Segment 234913 237985 := checked (by decide +kernel)
  have c77 : Segment 237985 241057 := checked (by decide +kernel)
  have c78 : Segment 241057 244129 := checked (by decide +kernel)
  have c79 : Segment 244129 247201 := checked (by decide +kernel)
  have c80 : Segment 247201 250273 := checked (by decide +kernel)
  have c81 : Segment 250273 253345 := checked (by decide +kernel)
  have c82 : Segment 253345 256417 := checked (by decide +kernel)
  have c83 : Segment 256417 259489 := checked (by decide +kernel)
  have c84 : Segment 259489 262561 := checked (by decide +kernel)
  have c85 : Segment 262561 265633 := checked (by decide +kernel)
  have c86 : Segment 265633 268705 := checked (by decide +kernel)
  have c87 : Segment 268705 271777 := checked (by decide +kernel)
  have c88 : Segment 271777 274849 := checked (by decide +kernel)
  have c89 : Segment 274849 277921 := checked (by decide +kernel)
  have c90 : Segment 277921 280993 := checked (by decide +kernel)
  have c91 : Segment 280993 284065 := checked (by decide +kernel)
  have c92 : Segment 284065 287137 := checked (by decide +kernel)
  have c93 : Segment 287137 290209 := checked (by decide +kernel)
  have c94 : Segment 290209 293281 := checked (by decide +kernel)
  have c95 : Segment 293281 296353 := checked (by decide +kernel)
  have c96 : Segment 296353 299425 := checked (by decide +kernel)
  have c97 : Segment 299425 302497 := checked (by decide +kernel)
  have c98 : Segment 302497 305569 := checked (by decide +kernel)
  have c99 : Segment 305569 308641 := checked (by decide +kernel)
  have c100 : Segment 308641 311713 := checked (by decide +kernel)
  have c101 : Segment 311713 314785 := checked (by decide +kernel)
  have c102 : Segment 314785 317857 := checked (by decide +kernel)
  have c103 : Segment 317857 320929 := checked (by decide +kernel)
  have c104 : Segment 320929 324001 := checked (by decide +kernel)
  have c105 : Segment 324001 327073 := checked (by decide +kernel)
  have c106 : Segment 327073 330145 := checked (by decide +kernel)
  have c107 : Segment 330145 333217 := checked (by decide +kernel)
  have c108 : Segment 333217 336289 := checked (by decide +kernel)
  have c109 : Segment 336289 339361 := checked (by decide +kernel)
  have c110 : Segment 339361 342433 := checked (by decide +kernel)
  have c111 : Segment 342433 345505 := checked (by decide +kernel)
  have c112 : Segment 345505 348577 := checked (by decide +kernel)
  have c113 : Segment 348577 351649 := checked (by decide +kernel)
  have c114 : Segment 351649 354721 := checked (by decide +kernel)
  have c115 : Segment 354721 357793 := checked (by decide +kernel)
  have c116 : Segment 357793 360865 := checked (by decide +kernel)
  have c117 : Segment 360865 363937 := checked (by decide +kernel)
  have c118 : Segment 363937 367009 := checked (by decide +kernel)
  have c119 : Segment 367009 370081 := checked (by decide +kernel)
  have c120 : Segment 370081 373153 := checked (by decide +kernel)
  have c121 : Segment 373153 376225 := checked (by decide +kernel)
  have c122 : Segment 376225 379297 := checked (by decide +kernel)
  have c123 : Segment 379297 382369 := checked (by decide +kernel)
  have c124 : Segment 382369 385441 := checked (by decide +kernel)
  have c125 : Segment 385441 388513 := checked (by decide +kernel)
  have c126 : Segment 388513 391585 := checked (by decide +kernel)
  have c127 : Segment 391585 394657 := checked (by decide +kernel)
  have c128 : Segment 394657 397729 := checked (by decide +kernel)
  have c129 : Segment 397729 400801 := checked (by decide +kernel)
  have c130 : Segment 400801 403873 := checked (by decide +kernel)
  have c131 : Segment 403873 406945 := checked (by decide +kernel)
  have c132 : Segment 406945 410017 := checked (by decide +kernel)
  have c133 : Segment 410017 413089 := checked (by decide +kernel)
  have c134 : Segment 413089 416161 := checked (by decide +kernel)
  have c135 : Segment 416161 419233 := checked (by decide +kernel)
  have c136 : Segment 419233 422305 := checked (by decide +kernel)
  have c137 : Segment 422305 425377 := checked (by decide +kernel)
  have c138 : Segment 425377 428449 := checked (by decide +kernel)
  have c139 : Segment 428449 431521 := checked (by decide +kernel)
  have c140 : Segment 431521 434593 := checked (by decide +kernel)
  have c141 : Segment 434593 437665 := checked (by decide +kernel)
  have c142 : Segment 437665 440737 := checked (by decide +kernel)
  have c143 : Segment 440737 443809 := checked (by decide +kernel)
  have c144 : Segment 443809 446881 := checked (by decide +kernel)
  have c145 : Segment 446881 449953 := checked (by decide +kernel)
  have c146 : Segment 449953 453025 := checked (by decide +kernel)
  have c147 : Segment 453025 456097 := checked (by decide +kernel)
  have c148 : Segment 456097 459169 := checked (by decide +kernel)
  have c149 : Segment 459169 462241 := checked (by decide +kernel)
  have c150 : Segment 462241 465313 := checked (by decide +kernel)
  have c151 : Segment 465313 468385 := checked (by decide +kernel)
  have c152 : Segment 468385 471457 := checked (by decide +kernel)
  have c153 : Segment 471457 474529 := checked (by decide +kernel)
  have c154 : Segment 474529 477601 := checked (by decide +kernel)
  have c155 : Segment 477601 480673 := checked (by decide +kernel)
  have c156 : Segment 480673 483745 := checked (by decide +kernel)
  have c157 : Segment 483745 486817 := checked (by decide +kernel)
  have c158 : Segment 486817 489889 := checked (by decide +kernel)
  have c159 : Segment 489889 492961 := checked (by decide +kernel)
  have c160 : Segment 492961 496033 := checked (by decide +kernel)
  have c161 : Segment 496033 499105 := checked (by decide +kernel)
  have c162 : Segment 499105 502177 := checked (by decide +kernel)
  have c163 : Segment 502177 505249 := checked (by decide +kernel)
  have c164 : Segment 505249 508321 := checked (by decide +kernel)
  have c165 : Segment 508321 511393 := checked (by decide +kernel)
  have c166 : Segment 511393 514465 := checked (by decide +kernel)
  have c167 : Segment 514465 517537 := checked (by decide +kernel)
  have c168 : Segment 517537 520609 := checked (by decide +kernel)
  have c169 : Segment 520609 523681 := checked (by decide +kernel)
  have c170 : Segment 523681 526753 := checked (by decide +kernel)
  have c171 : Segment 526753 529825 := checked (by decide +kernel)
  have c172 : Segment 529825 532897 := checked (by decide +kernel)
  have c173 : Segment 532897 535969 := checked (by decide +kernel)
  have c174 : Segment 535969 539041 := checked (by decide +kernel)
  have c175 : Segment 539041 542113 := checked (by decide +kernel)
  have c176 : Segment 542113 545185 := checked (by decide +kernel)
  have c177 : Segment 545185 548257 := checked (by decide +kernel)
  have c178 : Segment 548257 551329 := checked (by decide +kernel)
  have c179 : Segment 551329 554401 := checked (by decide +kernel)
  have c180 : Segment 554401 557473 := checked (by decide +kernel)
  have c181 : Segment 557473 560545 := checked (by decide +kernel)
  have c182 : Segment 560545 563617 := checked (by decide +kernel)
  have c183 : Segment 563617 566689 := checked (by decide +kernel)
  have c184 : Segment 566689 569761 := checked (by decide +kernel)
  have c185 : Segment 569761 572833 := checked (by decide +kernel)
  have c186 : Segment 572833 575905 := checked (by decide +kernel)
  have c187 : Segment 575905 578977 := checked (by decide +kernel)
  have c188 : Segment 578977 582049 := checked (by decide +kernel)
  have c189 : Segment 582049 585121 := checked (by decide +kernel)
  have c190 : Segment 585121 588193 := checked (by decide +kernel)
  have c191 : Segment 588193 591265 := checked (by decide +kernel)
  have c192 : Segment 591265 594337 := checked (by decide +kernel)
  have c193 : Segment 594337 597409 := checked (by decide +kernel)
  have c194 : Segment 597409 600481 := checked (by decide +kernel)
  have c195 : Segment 600481 603553 := checked (by decide +kernel)
  have c196 : Segment 603553 606625 := checked (by decide +kernel)
  have c197 : Segment 606625 609697 := checked (by decide +kernel)
  have c198 : Segment 609697 612769 := checked (by decide +kernel)
  have c199 : Segment 612769 615841 := checked (by decide +kernel)
  have c200 : Segment 615841 618913 := checked (by decide +kernel)
  have c201 : Segment 618913 621985 := checked (by decide +kernel)
  have c202 : Segment 621985 625057 := checked (by decide +kernel)
  have c203 : Segment 625057 628129 := checked (by decide +kernel)
  have c204 : Segment 628129 631201 := checked (by decide +kernel)
  have c205 : Segment 631201 634273 := checked (by decide +kernel)
  have c206 : Segment 634273 637345 := checked (by decide +kernel)
  have c207 : Segment 637345 640417 := checked (by decide +kernel)
  have c208 : Segment 640417 643489 := checked (by decide +kernel)
  have c209 : Segment 643489 646561 := checked (by decide +kernel)
  have c210 : Segment 646561 649633 := checked (by decide +kernel)
  have c211 : Segment 649633 652705 := checked (by decide +kernel)
  have c212 : Segment 652705 655777 := checked (by decide +kernel)
  have c213 : Segment 655777 658849 := checked (by decide +kernel)
  have c214 : Segment 658849 661921 := checked (by decide +kernel)
  have c215 : Segment 661921 664993 := checked (by decide +kernel)
  have c216 : Segment 664993 668065 := checked (by decide +kernel)
  have c217 : Segment 668065 671137 := checked (by decide +kernel)
  have c218 : Segment 671137 674209 := checked (by decide +kernel)
  have c219 : Segment 674209 677281 := checked (by decide +kernel)
  have c220 : Segment 677281 680353 := checked (by decide +kernel)
  have c221 : Segment 680353 683425 := checked (by decide +kernel)
  have c222 : Segment 683425 686497 := checked (by decide +kernel)
  have c223 : Segment 686497 689569 := checked (by decide +kernel)
  have c224 : Segment 689569 692641 := checked (by decide +kernel)
  have c225 : Segment 692641 695713 := checked (by decide +kernel)
  have c226 : Segment 695713 698785 := checked (by decide +kernel)
  have c227 : Segment 698785 701857 := checked (by decide +kernel)
  have c228 : Segment 701857 704929 := checked (by decide +kernel)
  have c229 : Segment 704929 708001 := checked (by decide +kernel)
  have c230 : Segment 708001 711073 := checked (by decide +kernel)
  have c231 : Segment 711073 714145 := checked (by decide +kernel)
  have c232 : Segment 714145 717217 := checked (by decide +kernel)
  have c233 : Segment 717217 720289 := checked (by decide +kernel)
  have c234 : Segment 720289 723361 := checked (by decide +kernel)
  have c235 : Segment 723361 726433 := checked (by decide +kernel)
  have c236 : Segment 726433 729505 := checked (by decide +kernel)
  have c237 : Segment 729505 732577 := checked (by decide +kernel)
  have c238 : Segment 732577 735649 := checked (by decide +kernel)
  have c239 : Segment 735649 738721 := checked (by decide +kernel)
  have c240 : Segment 738721 741793 := checked (by decide +kernel)
  have c241 : Segment 741793 744865 := checked (by decide +kernel)
  have c242 : Segment 744865 747937 := checked (by decide +kernel)
  have c243 : Segment 747937 751009 := checked (by decide +kernel)
  have c244 : Segment 751009 754081 := checked (by decide +kernel)
  have c245 : Segment 754081 757153 := checked (by decide +kernel)
  have c246 : Segment 757153 760225 := checked (by decide +kernel)
  have c247 : Segment 760225 763297 := checked (by decide +kernel)
  have c248 : Segment 763297 766369 := checked (by decide +kernel)
  have c249 : Segment 766369 769441 := checked (by decide +kernel)
  have c250 : Segment 769441 772513 := checked (by decide +kernel)
  have c251 : Segment 772513 775585 := checked (by decide +kernel)
  have c252 : Segment 775585 778657 := checked (by decide +kernel)
  have c253 : Segment 778657 781729 := checked (by decide +kernel)
  have c254 : Segment 781729 784801 := checked (by decide +kernel)
  have c255 : Segment 784801 787873 := checked (by decide +kernel)
  have c256 : Segment 787873 790945 := checked (by decide +kernel)
  have c257 : Segment 790945 794017 := checked (by decide +kernel)
  have c258 : Segment 794017 797089 := checked (by decide +kernel)
  have c259 : Segment 797089 800161 := checked (by decide +kernel)
  have c260 : Segment 800161 803233 := checked (by decide +kernel)
  have c261 : Segment 803233 806305 := checked (by decide +kernel)
  have c262 : Segment 806305 809377 := checked (by decide +kernel)
  have c263 : Segment 809377 812449 := checked (by decide +kernel)
  have c264 : Segment 812449 815521 := checked (by decide +kernel)
  have c265 : Segment 815521 818593 := checked (by decide +kernel)
  have c266 : Segment 818593 821665 := checked (by decide +kernel)
  have c267 : Segment 821665 824737 := checked (by decide +kernel)
  have c268 : Segment 824737 827809 := checked (by decide +kernel)
  have c269 : Segment 827809 830881 := checked (by decide +kernel)
  have c270 : Segment 830881 833953 := checked (by decide +kernel)
  have c271 : Segment 833953 837025 := checked (by decide +kernel)
  have c272 : Segment 837025 840097 := checked (by decide +kernel)
  have c273 : Segment 840097 843169 := checked (by decide +kernel)
  have c274 : Segment 843169 846241 := checked (by decide +kernel)
  have c275 : Segment 846241 849313 := checked (by decide +kernel)
  have c276 : Segment 849313 852385 := checked (by decide +kernel)
  have c277 : Segment 852385 855457 := checked (by decide +kernel)
  have c278 : Segment 855457 858529 := checked (by decide +kernel)
  have c279 : Segment 858529 861601 := checked (by decide +kernel)
  have c280 : Segment 861601 864673 := checked (by decide +kernel)
  have c281 : Segment 864673 867745 := checked (by decide +kernel)
  have c282 : Segment 867745 870817 := checked (by decide +kernel)
  have c283 : Segment 870817 873889 := checked (by decide +kernel)
  have c284 : Segment 873889 876961 := checked (by decide +kernel)
  have c285 : Segment 876961 880033 := checked (by decide +kernel)
  have c286 : Segment 880033 883105 := checked (by decide +kernel)
  have c287 : Segment 883105 886177 := checked (by decide +kernel)
  have c288 : Segment 886177 889249 := checked (by decide +kernel)
  have c289 : Segment 889249 892321 := checked (by decide +kernel)
  have c290 : Segment 892321 895393 := checked (by decide +kernel)
  have c291 : Segment 895393 898465 := checked (by decide +kernel)
  have c292 : Segment 898465 901537 := checked (by decide +kernel)
  have c293 : Segment 901537 904609 := checked (by decide +kernel)
  have c294 : Segment 904609 907681 := checked (by decide +kernel)
  have c295 : Segment 907681 910753 := checked (by decide +kernel)
  have c296 : Segment 910753 913825 := checked (by decide +kernel)
  have c297 : Segment 913825 916897 := checked (by decide +kernel)
  have c298 : Segment 916897 919969 := checked (by decide +kernel)
  have c299 : Segment 919969 923041 := checked (by decide +kernel)
  have c300 : Segment 923041 926113 := checked (by decide +kernel)
  have c301 : Segment 926113 929185 := checked (by decide +kernel)
  have c302 : Segment 929185 932257 := checked (by decide +kernel)
  have c303 : Segment 932257 935329 := checked (by decide +kernel)
  have c304 : Segment 935329 938401 := checked (by decide +kernel)
  have c305 : Segment 938401 941473 := checked (by decide +kernel)
  have c306 : Segment 941473 944545 := checked (by decide +kernel)
  have c307 : Segment 944545 947617 := checked (by decide +kernel)
  have c308 : Segment 947617 950689 := checked (by decide +kernel)
  have c309 : Segment 950689 953761 := checked (by decide +kernel)
  have c310 : Segment 953761 956833 := checked (by decide +kernel)
  have c311 : Segment 956833 959905 := checked (by decide +kernel)
  have c312 : Segment 959905 962977 := checked (by decide +kernel)
  have c313 : Segment 962977 966049 := checked (by decide +kernel)
  have c314 : Segment 966049 969121 := checked (by decide +kernel)
  have c315 : Segment 969121 972193 := checked (by decide +kernel)
  have c316 : Segment 972193 975265 := checked (by decide +kernel)
  have c317 : Segment 975265 978337 := checked (by decide +kernel)
  have c318 : Segment 978337 981409 := checked (by decide +kernel)
  have c319 : Segment 981409 984481 := checked (by decide +kernel)
  have c320 : Segment 984481 987553 := checked (by decide +kernel)
  have c321 : Segment 987553 990625 := checked (by decide +kernel)
  have c322 : Segment 990625 993697 := checked (by decide +kernel)
  have c323 : Segment 993697 996769 := checked (by decide +kernel)
  have c324 : Segment 996769 999841 := checked (by decide +kernel)
  have c325 : Segment 999841 1002913 := checked (by decide +kernel)
  have c326 : Segment 1002913 1005985 := checked (by decide +kernel)
  have c327 : Segment 1005985 1009057 := checked (by decide +kernel)
  have c328 : Segment 1009057 1012129 := checked (by decide +kernel)
  have c329 : Segment 1012129 1015201 := checked (by decide +kernel)
  have c330 : Segment 1015201 1018273 := checked (by decide +kernel)
  have c331 : Segment 1018273 1021345 := checked (by decide +kernel)
  have c332 : Segment 1021345 1024417 := checked (by decide +kernel)
  have c333 : Segment 1024417 1027489 := checked (by decide +kernel)
  have c334 : Segment 1027489 1030561 := checked (by decide +kernel)
  have c335 : Segment 1030561 1033633 := checked (by decide +kernel)
  have c336 : Segment 1033633 1036705 := checked (by decide +kernel)
  have c337 : Segment 1036705 1039777 := checked (by decide +kernel)
  have c338 : Segment 1039777 1042849 := checked (by decide +kernel)
  have c339 : Segment 1042849 1045921 := checked (by decide +kernel)
  have c340 : Segment 1045921 1048993 := checked (by decide +kernel)
  have c341 : Segment 1048993 1052065 := checked (by decide +kernel)
  have c342 : Segment 1052065 1055137 := checked (by decide +kernel)
  have c343 : Segment 1055137 1058209 := checked (by decide +kernel)
  have c344 : Segment 1058209 1061281 := checked (by decide +kernel)
  have c345 : Segment 1061281 1064353 := checked (by decide +kernel)
  have c346 : Segment 1064353 1067425 := checked (by decide +kernel)
  have c347 : Segment 1067425 1070497 := checked (by decide +kernel)
  have c348 : Segment 1070497 1073569 := checked (by decide +kernel)
  have c349 : Segment 1073569 1076641 := checked (by decide +kernel)
  have c350 : Segment 1076641 1079713 := checked (by decide +kernel)
  have c351 : Segment 1079713 1082785 := checked (by decide +kernel)
  have c352 : Segment 1082785 1085857 := checked (by decide +kernel)
  have c353 : Segment 1085857 1088929 := checked (by decide +kernel)
  have c354 : Segment 1088929 1092001 := checked (by decide +kernel)
  have c355 : Segment 1092001 1095073 := checked (by decide +kernel)
  have c356 : Segment 1095073 1098145 := checked (by decide +kernel)
  have c357 : Segment 1098145 1101217 := checked (by decide +kernel)
  have c358 : Segment 1101217 1104289 := checked (by decide +kernel)
  have c359 : Segment 1104289 1107361 := checked (by decide +kernel)
  have c360 : Segment 1107361 1110433 := checked (by decide +kernel)
  have c361 : Segment 1110433 1113505 := checked (by decide +kernel)
  have c362 : Segment 1113505 1116577 := checked (by decide +kernel)
  have c363 : Segment 1116577 1119649 := checked (by decide +kernel)
  have c364 : Segment 1119649 1122721 := checked (by decide +kernel)
  have c365 : Segment 1122721 1125793 := checked (by decide +kernel)
  have c366 : Segment 1125793 1128865 := checked (by decide +kernel)
  have c367 : Segment 1128865 1131937 := checked (by decide +kernel)
  have c368 : Segment 1131937 1135009 := checked (by decide +kernel)
  have c369 : Segment 1135009 1138081 := checked (by decide +kernel)
  have c370 : Segment 1138081 1141153 := checked (by decide +kernel)
  have c371 : Segment 1141153 1144225 := checked (by decide +kernel)
  have c372 : Segment 1144225 1147297 := checked (by decide +kernel)
  have c373 : Segment 1147297 1150369 := checked (by decide +kernel)
  have c374 : Segment 1150369 1153441 := checked (by decide +kernel)
  have c375 : Segment 1153441 1156513 := checked (by decide +kernel)
  have c376 : Segment 1156513 1159585 := checked (by decide +kernel)
  have c377 : Segment 1159585 1162657 := checked (by decide +kernel)
  have c378 : Segment 1162657 1165729 := checked (by decide +kernel)
  have c379 : Segment 1165729 1168801 := checked (by decide +kernel)
  have c380 : Segment 1168801 1171873 := checked (by decide +kernel)
  have c381 : Segment 1171873 1174945 := checked (by decide +kernel)
  have c382 : Segment 1174945 1178017 := checked (by decide +kernel)
  have c383 : Segment 1178017 1181089 := checked (by decide +kernel)
  have c384 : Segment 1181089 1184161 := checked (by decide +kernel)
  have c385 : Segment 1184161 1187233 := checked (by decide +kernel)
  have c386 : Segment 1187233 1190305 := checked (by decide +kernel)
  have c387 : Segment 1190305 1193377 := checked (by decide +kernel)
  have c388 : Segment 1193377 1196449 := checked (by decide +kernel)
  have c389 : Segment 1196449 1199521 := checked (by decide +kernel)
  have c390 : Segment 1199521 1202593 := checked (by decide +kernel)
  have c391 : Segment 1202593 1205665 := checked (by decide +kernel)
  have c392 : Segment 1205665 1208737 := checked (by decide +kernel)
  have c393 : Segment 1208737 1211809 := checked (by decide +kernel)
  have c394 : Segment 1211809 1214881 := checked (by decide +kernel)
  have c395 : Segment 1214881 1217953 := checked (by decide +kernel)
  have c396 : Segment 1217953 1221025 := checked (by decide +kernel)
  have c397 : Segment 1221025 1224097 := checked (by decide +kernel)
  have c398 : Segment 1224097 1227169 := checked (by decide +kernel)
  have c399 : Segment 1227169 1230241 := checked (by decide +kernel)
  have c400 : Segment 1230241 1233313 := checked (by decide +kernel)
  have c401 : Segment 1233313 1236385 := checked (by decide +kernel)
  have c402 : Segment 1236385 1239457 := checked (by decide +kernel)
  have c403 : Segment 1239457 1242529 := checked (by decide +kernel)
  have c404 : Segment 1242529 1245601 := checked (by decide +kernel)
  have c405 : Segment 1245601 1248673 := checked (by decide +kernel)
  have c406 : Segment 1248673 1251745 := checked (by decide +kernel)
  have c407 : Segment 1251745 1254817 := checked (by decide +kernel)
  have c408 : Segment 1254817 1257889 := checked (by decide +kernel)
  have c409 : Segment 1257889 1260961 := checked (by decide +kernel)
  have c410 : Segment 1260961 1264033 := checked (by decide +kernel)
  have c411 : Segment 1264033 1267105 := checked (by decide +kernel)
  have c412 : Segment 1267105 1270177 := checked (by decide +kernel)
  have c413 : Segment 1270177 1273249 := checked (by decide +kernel)
  have c414 : Segment 1273249 1276321 := checked (by decide +kernel)
  have c415 : Segment 1276321 1279393 := checked (by decide +kernel)
  have c416 : Segment 1279393 1282465 := checked (by decide +kernel)
  have c417 : Segment 1282465 1285537 := checked (by decide +kernel)
  have c418 : Segment 1285537 1288609 := checked (by decide +kernel)
  have c419 : Segment 1288609 1291681 := checked (by decide +kernel)
  have c420 : Segment 1291681 1294753 := checked (by decide +kernel)
  have c421 : Segment 1294753 1297825 := checked (by decide +kernel)
  have c422 : Segment 1297825 1300897 := checked (by decide +kernel)
  have c423 : Segment 1300897 1303969 := checked (by decide +kernel)
  have c424 : Segment 1303969 1307041 := checked (by decide +kernel)
  have c425 : Segment 1307041 1310113 := checked (by decide +kernel)
  have c426 : Segment 1310113 1313185 := checked (by decide +kernel)
  have c427 : Segment 1313185 1316257 := checked (by decide +kernel)
  have c428 : Segment 1316257 1319329 := checked (by decide +kernel)
  have c429 : Segment 1319329 1322401 := checked (by decide +kernel)
  have c430 : Segment 1322401 1325473 := checked (by decide +kernel)
  have c431 : Segment 1325473 1328545 := checked (by decide +kernel)
  have c432 : Segment 1328545 1331617 := checked (by decide +kernel)
  have c433 : Segment 1331617 1334689 := checked (by decide +kernel)
  have c434 : Segment 1334689 1337761 := checked (by decide +kernel)
  have c435 : Segment 1337761 1340833 := checked (by decide +kernel)
  have c436 : Segment 1340833 1343905 := checked (by decide +kernel)
  have c437 : Segment 1343905 1346977 := checked (by decide +kernel)
  have c438 : Segment 1346977 1350049 := checked (by decide +kernel)
  have c439 : Segment 1350049 1353121 := checked (by decide +kernel)
  have c440 : Segment 1353121 1356193 := checked (by decide +kernel)
  have c441 : Segment 1356193 1359265 := checked (by decide +kernel)
  have c442 : Segment 1359265 1362337 := checked (by decide +kernel)
  have c443 : Segment 1362337 1365409 := checked (by decide +kernel)
  have c444 : Segment 1365409 1368481 := checked (by decide +kernel)
  have c445 : Segment 1368481 1371553 := checked (by decide +kernel)
  have c446 : Segment 1371553 1374625 := checked (by decide +kernel)
  have c447 : Segment 1374625 1377697 := checked (by decide +kernel)
  have c448 : Segment 1377697 1380769 := checked (by decide +kernel)
  have c449 : Segment 1380769 1383841 := checked (by decide +kernel)
  have c450 : Segment 1383841 1386913 := checked (by decide +kernel)
  have c451 : Segment 1386913 1389985 := checked (by decide +kernel)
  have c452 : Segment 1389985 1393057 := checked (by decide +kernel)
  have c453 : Segment 1393057 1396129 := checked (by decide +kernel)
  have c454 : Segment 1396129 1399201 := checked (by decide +kernel)
  have c455 : Segment 1399201 1402273 := checked (by decide +kernel)
  have c456 : Segment 1402273 1405345 := checked (by decide +kernel)
  have c457 : Segment 1405345 1408417 := checked (by decide +kernel)
  have c458 : Segment 1408417 1411489 := checked (by decide +kernel)
  have c459 : Segment 1411489 1414561 := checked (by decide +kernel)
  have c460 : Segment 1414561 1417633 := checked (by decide +kernel)
  have c461 : Segment 1417633 1420705 := checked (by decide +kernel)
  have c462 : Segment 1420705 1423777 := checked (by decide +kernel)
  have c463 : Segment 1423777 1426849 := checked (by decide +kernel)
  have c464 : Segment 1426849 1429921 := checked (by decide +kernel)
  have c465 : Segment 1429921 1432993 := checked (by decide +kernel)
  have c466 : Segment 1432993 1436065 := checked (by decide +kernel)
  have c467 : Segment 1436065 1439137 := checked (by decide +kernel)
  have c468 : Segment 1439137 1442209 := checked (by decide +kernel)
  have c469 : Segment 1442209 1445281 := checked (by decide +kernel)
  have c470 : Segment 1445281 1448353 := checked (by decide +kernel)
  have c471 : Segment 1448353 1451425 := checked (by decide +kernel)
  have c472 : Segment 1451425 1454497 := checked (by decide +kernel)
  have c473 : Segment 1454497 1457569 := checked (by decide +kernel)
  have c474 : Segment 1457569 1460641 := checked (by decide +kernel)
  have c475 : Segment 1460641 1463713 := checked (by decide +kernel)
  have c476 : Segment 1463713 1466785 := checked (by decide +kernel)
  have c477 : Segment 1466785 1469857 := checked (by decide +kernel)
  have c478 : Segment 1469857 1472929 := checked (by decide +kernel)
  have c479 : Segment 1472929 1476001 := checked (by decide +kernel)
  have c480 : Segment 1476001 1479073 := checked (by decide +kernel)
  have c481 : Segment 1479073 1482145 := checked (by decide +kernel)
  have c482 : Segment 1482145 1485217 := checked (by decide +kernel)
  have c483 : Segment 1485217 1488289 := checked (by decide +kernel)
  have c484 : Segment 1488289 1491361 := checked (by decide +kernel)
  have c485 : Segment 1491361 1494433 := checked (by decide +kernel)
  have c486 : Segment 1494433 1497505 := checked (by decide +kernel)
  have c487 : Segment 1497505 1500001 := checked (by decide +kernel)
  exact (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment c0 (append_segment c1 c2)) (append_segment (append_segment c3 c4) (append_segment c5 c6))) (append_segment (append_segment (append_segment c7 c8) (append_segment c9 c10)) (append_segment (append_segment c11 c12) (append_segment c13 c14)))) (append_segment (append_segment (append_segment c15 (append_segment c16 c17)) (append_segment (append_segment c18 c19) (append_segment c20 c21))) (append_segment (append_segment (append_segment c22 c23) (append_segment c24 c25)) (append_segment (append_segment c26 c27) (append_segment c28 c29))))) (append_segment (append_segment (append_segment (append_segment c30 (append_segment c31 c32)) (append_segment (append_segment c33 c34) (append_segment c35 c36))) (append_segment (append_segment (append_segment c37 c38) (append_segment c39 c40)) (append_segment (append_segment c41 c42) (append_segment c43 c44)))) (append_segment (append_segment (append_segment (append_segment c45 c46) (append_segment c47 c48)) (append_segment (append_segment c49 c50) (append_segment c51 c52))) (append_segment (append_segment (append_segment c53 c54) (append_segment c55 c56)) (append_segment (append_segment c57 c58) (append_segment c59 c60)))))) (append_segment (append_segment (append_segment (append_segment (append_segment c61 (append_segment c62 c63)) (append_segment (append_segment c64 c65) (append_segment c66 c67))) (append_segment (append_segment (append_segment c68 c69) (append_segment c70 c71)) (append_segment (append_segment c72 c73) (append_segment c74 c75)))) (append_segment (append_segment (append_segment c76 (append_segment c77 c78)) (append_segment (append_segment c79 c80) (append_segment c81 c82))) (append_segment (append_segment (append_segment c83 c84) (append_segment c85 c86)) (append_segment (append_segment c87 c88) (append_segment c89 c90))))) (append_segment (append_segment (append_segment (append_segment c91 (append_segment c92 c93)) (append_segment (append_segment c94 c95) (append_segment c96 c97))) (append_segment (append_segment (append_segment c98 c99) (append_segment c100 c101)) (append_segment (append_segment c102 c103) (append_segment c104 c105)))) (append_segment (append_segment (append_segment (append_segment c106 c107) (append_segment c108 c109)) (append_segment (append_segment c110 c111) (append_segment c112 c113))) (append_segment (append_segment (append_segment c114 c115) (append_segment c116 c117)) (append_segment (append_segment c118 c119) (append_segment c120 c121))))))) (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment c122 (append_segment c123 c124)) (append_segment (append_segment c125 c126) (append_segment c127 c128))) (append_segment (append_segment (append_segment c129 c130) (append_segment c131 c132)) (append_segment (append_segment c133 c134) (append_segment c135 c136)))) (append_segment (append_segment (append_segment c137 (append_segment c138 c139)) (append_segment (append_segment c140 c141) (append_segment c142 c143))) (append_segment (append_segment (append_segment c144 c145) (append_segment c146 c147)) (append_segment (append_segment c148 c149) (append_segment c150 c151))))) (append_segment (append_segment (append_segment (append_segment c152 (append_segment c153 c154)) (append_segment (append_segment c155 c156) (append_segment c157 c158))) (append_segment (append_segment (append_segment c159 c160) (append_segment c161 c162)) (append_segment (append_segment c163 c164) (append_segment c165 c166)))) (append_segment (append_segment (append_segment (append_segment c167 c168) (append_segment c169 c170)) (append_segment (append_segment c171 c172) (append_segment c173 c174))) (append_segment (append_segment (append_segment c175 c176) (append_segment c177 c178)) (append_segment (append_segment c179 c180) (append_segment c181 c182)))))) (append_segment (append_segment (append_segment (append_segment (append_segment c183 (append_segment c184 c185)) (append_segment (append_segment c186 c187) (append_segment c188 c189))) (append_segment (append_segment (append_segment c190 c191) (append_segment c192 c193)) (append_segment (append_segment c194 c195) (append_segment c196 c197)))) (append_segment (append_segment (append_segment c198 (append_segment c199 c200)) (append_segment (append_segment c201 c202) (append_segment c203 c204))) (append_segment (append_segment (append_segment c205 c206) (append_segment c207 c208)) (append_segment (append_segment c209 c210) (append_segment c211 c212))))) (append_segment (append_segment (append_segment (append_segment c213 (append_segment c214 c215)) (append_segment (append_segment c216 c217) (append_segment c218 c219))) (append_segment (append_segment (append_segment c220 c221) (append_segment c222 c223)) (append_segment (append_segment c224 c225) (append_segment c226 c227)))) (append_segment (append_segment (append_segment (append_segment c228 c229) (append_segment c230 c231)) (append_segment (append_segment c232 c233) (append_segment c234 c235))) (append_segment (append_segment (append_segment c236 c237) (append_segment c238 c239)) (append_segment (append_segment c240 c241) (append_segment c242 c243)))))))) (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment c244 (append_segment c245 c246)) (append_segment (append_segment c247 c248) (append_segment c249 c250))) (append_segment (append_segment (append_segment c251 c252) (append_segment c253 c254)) (append_segment (append_segment c255 c256) (append_segment c257 c258)))) (append_segment (append_segment (append_segment c259 (append_segment c260 c261)) (append_segment (append_segment c262 c263) (append_segment c264 c265))) (append_segment (append_segment (append_segment c266 c267) (append_segment c268 c269)) (append_segment (append_segment c270 c271) (append_segment c272 c273))))) (append_segment (append_segment (append_segment (append_segment c274 (append_segment c275 c276)) (append_segment (append_segment c277 c278) (append_segment c279 c280))) (append_segment (append_segment (append_segment c281 c282) (append_segment c283 c284)) (append_segment (append_segment c285 c286) (append_segment c287 c288)))) (append_segment (append_segment (append_segment (append_segment c289 c290) (append_segment c291 c292)) (append_segment (append_segment c293 c294) (append_segment c295 c296))) (append_segment (append_segment (append_segment c297 c298) (append_segment c299 c300)) (append_segment (append_segment c301 c302) (append_segment c303 c304)))))) (append_segment (append_segment (append_segment (append_segment (append_segment c305 (append_segment c306 c307)) (append_segment (append_segment c308 c309) (append_segment c310 c311))) (append_segment (append_segment (append_segment c312 c313) (append_segment c314 c315)) (append_segment (append_segment c316 c317) (append_segment c318 c319)))) (append_segment (append_segment (append_segment c320 (append_segment c321 c322)) (append_segment (append_segment c323 c324) (append_segment c325 c326))) (append_segment (append_segment (append_segment c327 c328) (append_segment c329 c330)) (append_segment (append_segment c331 c332) (append_segment c333 c334))))) (append_segment (append_segment (append_segment (append_segment c335 (append_segment c336 c337)) (append_segment (append_segment c338 c339) (append_segment c340 c341))) (append_segment (append_segment (append_segment c342 c343) (append_segment c344 c345)) (append_segment (append_segment c346 c347) (append_segment c348 c349)))) (append_segment (append_segment (append_segment (append_segment c350 c351) (append_segment c352 c353)) (append_segment (append_segment c354 c355) (append_segment c356 c357))) (append_segment (append_segment (append_segment c358 c359) (append_segment c360 c361)) (append_segment (append_segment c362 c363) (append_segment c364 c365))))))) (append_segment (append_segment (append_segment (append_segment (append_segment (append_segment c366 (append_segment c367 c368)) (append_segment (append_segment c369 c370) (append_segment c371 c372))) (append_segment (append_segment (append_segment c373 c374) (append_segment c375 c376)) (append_segment (append_segment c377 c378) (append_segment c379 c380)))) (append_segment (append_segment (append_segment c381 (append_segment c382 c383)) (append_segment (append_segment c384 c385) (append_segment c386 c387))) (append_segment (append_segment (append_segment c388 c389) (append_segment c390 c391)) (append_segment (append_segment c392 c393) (append_segment c394 c395))))) (append_segment (append_segment (append_segment (append_segment c396 (append_segment c397 c398)) (append_segment (append_segment c399 c400) (append_segment c401 c402))) (append_segment (append_segment (append_segment c403 c404) (append_segment c405 c406)) (append_segment (append_segment c407 c408) (append_segment c409 c410)))) (append_segment (append_segment (append_segment (append_segment c411 c412) (append_segment c413 c414)) (append_segment (append_segment c415 c416) (append_segment c417 c418))) (append_segment (append_segment (append_segment c419 c420) (append_segment c421 c422)) (append_segment (append_segment c423 c424) (append_segment c425 c426)))))) (append_segment (append_segment (append_segment (append_segment (append_segment c427 (append_segment c428 c429)) (append_segment (append_segment c430 c431) (append_segment c432 c433))) (append_segment (append_segment (append_segment c434 c435) (append_segment c436 c437)) (append_segment (append_segment c438 c439) (append_segment c440 c441)))) (append_segment (append_segment (append_segment c442 (append_segment c443 c444)) (append_segment (append_segment c445 c446) (append_segment c447 c448))) (append_segment (append_segment (append_segment c449 c450) (append_segment c451 c452)) (append_segment (append_segment c453 c454) (append_segment c455 c456))))) (append_segment (append_segment (append_segment (append_segment c457 (append_segment c458 c459)) (append_segment (append_segment c460 c461) (append_segment c462 c463))) (append_segment (append_segment (append_segment c464 c465) (append_segment c466 c467)) (append_segment (append_segment c468 c469) (append_segment c470 c471)))) (append_segment (append_segment (append_segment (append_segment c472 c473) (append_segment c474 c475)) (append_segment (append_segment c476 c477) (append_segment c478 c479))) (append_segment (append_segment (append_segment c480 c481) (append_segment c482 c483)) (append_segment (append_segment c484 c485) (append_segment c486 c487)))))))))

/-- The finite verification does not require either moment estimate. -/
theorem through_1500000 (n : ℕ) (hl : 86 ≤ n) (hu : n ≤ 1500000)
    (h : 0 < (Nat.digits 10 (fib n)).prod) : ¬ IsPerfectPower (Nat.digits 10 (fib n)).prod := by
  rcases lt_or_ge n 1441 with hs|hs
  · exact small_cases hl hs h
  exact (h.ne' (List.prod_eq_zero (finite_segment n hs (by omega)))).elim

/-- With both estimates every qualifying Fibonacci number has index at most 85. -/
theorem cutoff (h₁ : H1) (h₂ : H2) (n : ℕ) (hp : 0 < (Nat.digits 10 (fib n)).prod)
    (h : IsPerfectPower (Nat.digits 10 (fib n)).prod) : n ≤ 85 := by
  by_contra! hn
  rcases le_or_gt n 1500000 with he|he
  · exact through_1500000 n hn he hp h
  exact hp.ne' (List.prod_eq_zero (tail h₁ h₂ he.le))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373116.main := by
  intro h₁ h₂
  apply ((Set.finite_Iic 85).image fib).subset
  rintro _ ⟨k,rfl,hp,h⟩
  exact ⟨k,cutoff h₁ h₂ k hp h,rfl⟩

end OMA.R_oeis_a373116_R1
