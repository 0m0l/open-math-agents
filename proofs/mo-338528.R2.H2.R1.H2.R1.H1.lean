import OMAReductions.R_mo_338528_R2_H2_R1_H2_R1

-- Step mo-338528.R2.H2.R1.H2.R1.H1
-- Credit: @a458312

/-!
For a primitive direction (p,q), write an incidence with column n
and endpoint i as n=i+qm, f(i)=V+pm. The column index i is injective.
Both m and i-2m have multiplicity at most two, by the horizontal and
oblique line bounds of HarmonicCert.line_fibers.

First use rank inequalities on i and m to bound the triangular moment.
Sum in the cutoff L to pass to the quadratic moment W. This alone
costs 1/(q+2) of the available mass. To handle equality, save a positive
cubic term on one chosen direction. Write Q=q+2, L=4QH. With
A=(8H-i)₊, B=(4H-m)₊ we have
  QA²+2qQB²=2(A+qB)²+q(A-2B)².
Subtract qH² from the allowance for every i<7H, even unused columns.
The last square pays for it except near i=2m, where the oblique
projection bounds the number of exceptions by 4H+2.

The last step reduces an infinite family to a finite one by retaining
one witness for every blocked column, together with the chosen slope.
-/

namespace SecantBudget

open Finset
variable {f : ℕ → ℤ} {V : ℤ} {e d₀ : ℕ × ℕ} {D : Finset (ℕ × ℕ)}
  {P : Set (ℕ × ℕ)} {L H N M n q : ℕ}

def NoThree (f : ℕ → ℤ) : Prop :=
  ∀ i j n : ℕ, i < j → j < n →
    (f j - f i) * ((n : ℤ) - j) ≠ (f n - f j) * ((j : ℤ) - i)

/-- A pair consists of the target column n and an earlier column i.
The slope of the descending ray, in absolute value, is e.1 / e.2. -/
def rays (f : ℕ → ℤ) (V : ℤ) (e : ℕ × ℕ) (L : ℕ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter fun z =>
    0 < e.1 ∧ 0 < e.2 ∧ z.2 < z.1 ∧
    (e.2:ℤ)*(f z.2 - V) = (e.1:ℤ)*((z.1:ℤ)-z.2)

def lag (z : ℕ × ℕ) : ℕ := z.1-z.2

lemma ray_mem {z : ℕ × ℕ} (h : z ∈ rays f V e L) :
    z.1 < L ∧ 0 < e.1 ∧ 0 < e.2 ∧ z.2 < z.1 ∧
    (e.2:ℤ)*(f z.2 - V) = (e.1:ℤ)*lag z := by
  obtain ⟨hl,ha,hb,hs,eq⟩ := mem_filter.mp h
  refine ⟨mem_range.mp (mem_product.mp hl).1,ha,hb,hs,?_⟩
  rwa [lag,Nat.cast_sub hs.le]

theorem ray_once (f : ℕ → ℤ) (V : ℤ) (e : ℕ × ℕ) (L : ℕ) :
    Set.InjOn Prod.snd (rays f V e L : Set (ℕ × ℕ)) := by
  intro x hx y hy same
  obtain ⟨_,pos,_,lx,ex⟩ := ray_mem (show x ∈ rays f V e L from hx)
  obtain ⟨_,_,_,ly,ey⟩ := ray_mem (show y ∈ rays f V e L from hy)
  rw [same] at ex
  have eq := mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt pos) : (e.1:ℤ) ≠ 0)
    (ex.symm.trans ey)
  unfold lag at eq
  exact Prod.ext (by omega) same

theorem fiber_line (hf : NoThree f) (S : Finset (ℕ × ℕ)) (sub : S ⊆ rays f V e L)
    (a b c : ℤ) (ha : a ≠ 0)
    (line : ∀ z ∈ S, a*f z.2 - b*z.2 = c) : S.card ≤ 2 := by
  have inj := (ray_once f V e L).mono (show (↑S : Set (ℕ × ℕ)) ⊆ ↑(rays f V e L) from sub)
  rw [← card_image_of_injOn inj]
  obtain ⟨fin,cap⟩ := HarmonicCert.line_fibers (f:=f) hf a b c ha
  have incl : ↑(S.image Prod.snd) ⊆ {n : ℕ | a*f n - b*n = c} := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact line z hz
  simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard incl fin).trans cap

noncomputable def close (H : ℕ) := Icc (-(H:ℤ)) (H:ℤ)
noncomputable def fee (H : ℕ) (r : ℤ) := if r ∈ close H then H^2 else 0

lemma sum_sq_down (n : ℕ) : 6 * (∑ i ∈ range n, (n-i)^2) = 2*n^3+3*n^2+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [Nat.mul_add,ih]
    ring

lemma sum_sq_less (n : ℕ) : 6 * (∑ i ∈ range n, (n-(i+1))^2) + 3*n^2 = 2*n^3+n := by
  have h := sum_sq_down n
  have eq := sum_range_succ' (fun i => (n-i)^2) n
  rw [sum_range_succ,Nat.sub_zero,Nat.sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at eq
  omega

lemma by_value {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (g : α → β) (w : β → ℕ) (d : ℕ)
    (freq : ∀ b ∈ T, (S.filter fun a => g a=b).card ≤ d)
    (support : ∀ a ∈ S, g a ∉ T → w (g a)=0) :
    (∑ a ∈ S, w (g a)) ≤ d * ∑ b ∈ T, w b := by
  let R := S.filter fun a => g a ∈ T
  have eq : ∑ a ∈ R, w (g a) = ∑ a ∈ S, w (g a) := by
    apply sum_subset (filter_subset _ _)
    intro a ha no
    exact support a ha (fun h => no (mem_filter.mpr ⟨ha,h⟩))
  rw [← eq,← sum_fiberwise_of_maps_to (g:=g) (t:=T)
    (fun a (ha : a ∈ R) => (mem_filter.mp ha).2),mul_sum]
  apply sum_le_sum
  intro b hb
  rw [sum_const_nat (m:=w b) (fun a ha => congrArg w (mem_filter.mp ha).2)]
  apply Nat.mul_le_mul_right
  refine le_trans (card_le_card ?_) (freq b hb)
  intro a ha
  obtain ⟨u,v⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨(mem_filter.mp u).1,v⟩

def amount (f : ℕ → ℤ) (V : ℤ) (e : ℕ × ℕ) (n : ℕ) : ℕ :=
  ((range n).filter fun i => 0 < e.1 ∧ 0 < e.2 ∧
    (e.2:ℤ)*(f i - V) = (e.1:ℤ)*((n:ℤ)-i)).card

lemma scatter (f : ℕ → ℤ) (V : ℤ) (e : ℕ × ℕ) (L : ℕ) (w : ℕ → ℕ) :
    (∑ z ∈ rays f V e L, w z.1) = ∑ n ∈ range L, amount f V e n * w n := by
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=range L)
    (fun z hz => mem_range.mpr (ray_mem hz).1)]
  apply sum_congr rfl
  intro n hn
  rw [sum_const_nat (m:=w n) (fun z hz => congrArg w (mem_filter.mp hz).2)]
  congr 1
  unfold amount
  apply card_bij (fun z _ => z.2)
  · intro z hz
    obtain ⟨h,rfl⟩ := mem_filter.mp hz
    obtain ⟨_,a,b,c,d⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr c,a,b,d⟩
  · intro x hx y hy eq
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
  intro i hi
  obtain ⟨lt,a,b,d⟩ := mem_filter.mp hi
  have le : i < n := mem_range.mp lt
  have u := mem_range.mpr (le.trans (mem_range.mp hn))
  exact ⟨(n,i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hn,u⟩,a,b,le,d⟩,rfl⟩,rfl⟩

/-- The first L columns where none of the directions in D is a
descending secant through (n,V) with both endpoints to its left. -/
def clear (f : ℕ → ℤ) (V : ℤ) (D : Finset (ℕ × ℕ)) (L : ℕ) :=
  (range L).filter (fun n => ∀ e ∈ D, amount f V e n < 2)

/-- The selected rational direction is represented in lowest terms. -/
def Proper (e : ℕ × ℕ) := 0 < e.1 ∧ 0 < e.2 ∧ Nat.Coprime e.1 e.2

def stride (e : ℕ × ℕ) (z : ℕ × ℕ) := lag z / e.2
def bias (e : ℕ × ℕ) (z : ℕ × ℕ) : ℤ := z.2 - 2*(stride e z:ℤ)

lemma lattice (he : Proper e) {z : ℕ × ℕ} (h : z ∈ rays f V e L) :
    0 < stride e z ∧ z.1 = z.2+e.2*stride e z ∧
    f z.2 = V+(e.1:ℤ)*stride e z := by
  obtain ⟨_,_,pos,lt,eq⟩ := ray_mem h
  have div : e.2 ∣ e.1 * lag z := by
    have d : (e.2:ℤ) ∣ (e.1:ℤ)*(lag z:ℤ) := ⟨_,eq.symm⟩
    exact_mod_cast d
  have mult : e.2 * stride e z = lag z :=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (he.2.2.symm.dvd_of_dvd_mul_left div))
  have fz : f z.2-V=(e.1:ℤ)*stride e z := by
    apply mul_left_cancel₀ (by omega : (e.2:ℤ) ≠ 0)
    rw [eq,← mult,Nat.cast_mul]
    ring
  have split : z.1 = z.2+e.2*stride e z := by rw [mult,lag,Nat.add_sub_of_le lt.le]
  refine ⟨?_,split,by omega⟩
  by_contra! h
  rw [show stride e z=0 by omega,mul_zero] at split
  omega

lemma stride_fiber (hf : NoThree f) (he : Proper e) (V : ℤ) (L t : ℕ) :
    ((rays f V e L).filter fun z => stride e z=t).card ≤ 2 := by
  apply fiber_line hf _ (filter_subset _ (rays f V e L)) 1 0 (V+e.1*t) one_ne_zero
  intro z hz
  obtain ⟨h,eq⟩ := mem_filter.mp hz
  rw [(lattice he h).2.2,eq,one_mul,zero_mul,sub_zero]

lemma bias_fiber (hf : NoThree f) (he : Proper e) (V : ℤ) (L : ℕ) (r : ℤ) :
    ((rays f V e L).filter fun z => bias e z=r).card ≤ 2 := by
  apply fiber_line hf _ (filter_subset _ (rays f V e L)) 2 e.1 (2*V-e.1*r) (by decide)
  intro z hz
  obtain ⟨h,eq⟩ := mem_filter.mp hz
  rw [(lattice he h).2.2,← eq,bias]
  ring

lemma spend_col (f : ℕ → ℤ) (V : ℤ) (e : ℕ × ℕ) (L M : ℕ) (w : ℕ → ℕ)
    (support : ∀ i ≥ M, w i=0) :
    (∑ z ∈ rays f V e L, w z.2) ≤ ∑ i ∈ range M, w i := by
  have h := by_value (rays f V e L) (range M) Prod.snd w 1
  rw [one_mul] at h
  apply h
  · intro i _
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    exact ray_once f V e L a c (b.trans d.symm)
  exact fun z _ h => support _ (le_of_not_gt (fun t => h (mem_range.mpr t)))

lemma spend_stride (hf : NoThree f) (he : Proper e) (V : ℤ) (L M : ℕ) (w : ℕ → ℕ)
    (support : ∀ i > M, w i=0) :
    (∑ z ∈ rays f V e L, w (stride e z)) ≤ 2 * ∑ i ∈ range M, w (i+1) := by
  have pos (z : ℕ × ℕ) (hz : z ∈ rays f V e L) := (lattice he hz).1
  refine le_trans (le_of_eq ?_) (by_value (rays f V e L) (range M)
    (fun z => stride e z-1) (fun i => w (i+1)) 2 ?_ ?_)
  · apply sum_congr rfl
    intro z hz
    rw [Nat.sub_add_cancel (pos _ hz)]
  · intro i _
    refine le_trans (card_le_card ?_) (stride_fiber hf he V L (i+1))
    intro z hz
    obtain ⟨m,eq⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,by have := pos z m;omega⟩
  intro z _ h
  rw [mem_range] at h
  exact support _ (by omega)

lemma spend_bias (hf : NoThree f) (he : Proper e) (V : ℤ) (L H : ℕ) :
    (∑ z ∈ rays f V e L, fee H (bias e z)) ≤ (4*H+2)*H^2 := by
  refine le_trans (by_value (rays f V e L) (close H) (bias e) (fee H) 2
    (fun c _ => bias_fiber hf he V L c) (fun z _ h => if_neg h)) ?_
  have size : (close H).card = 2*H+1 := by rw [close,Int.card_Icc];omega
  rw [sum_const_nat (f:=fee H) (s:=close H) (m:=H^2) (fun c hc => if_pos hc),size]
  exact le_of_eq (by ring)

/-- In a multiset of nonnegative integers of multiplicity at most k,
the sum controls the square of the number of entries. Count weak and
strict comparisons in opposite orders, so that ties are counted once. -/
theorem rank_bound {α : Type} (S : Finset α) (g : α → ℕ) (k : ℕ)
    (fibers : ∀ t, (S.filter fun z => g z=t).card ≤ k) :
    S.card^2 ≤ 2*k*(∑ z ∈ S, g z) + k*S.card := by
  have rank (t : ℕ) : (∑ z ∈ S, if g z < t then 1 else 0) ≤ k*t := by
    rw [← sum_filter]
    have eq : S.filter (fun z => g z < t) = S.filter (fun z => g z ∈ range t) := by
      ext z
      simp
    rw [sum_const_nat (m:=1) (fun _ _ => rfl),mul_one,eq,
      ← sum_card_fiberwise_eq_card_filter S (range t) g]
    have h := Finset.sum_le_card_nsmul (range t)
      (fun j => (S.filter fun z => g z=j).card) k (fun j _ => fibers j)
    simpa [Nat.mul_comm] using h
  have bound (z : α) : (∑ x ∈ S, if g x < g z then 1 else 0) +
      (∑ x ∈ S, if g x < g z + 1 then 1 else 0) ≤ 2*k*g z+k := by
    refine le_trans (Nat.add_le_add (rank (g z)) (rank (g z+1))) ?_
    exact le_of_eq (by ring)
  have both := sum_le_sum (s:=S) (fun z _ => bound z)
  rw [sum_add_distrib,sum_comm,← sum_add_distrib] at both
  have each (z : α) : (∑ x ∈ S, if g z < g x then 1 else 0) +
      (∑ x ∈ S, if g x < g z + 1 then 1 else 0) = S.card := by
    rw [← sum_add_distrib,sum_const_nat (m:=1) (fun x _ => by split_ifs <;> omega),mul_one]
  simp_rw [each] at both
  rw [sum_const_nat (m:=S.card) (fun _ _ => rfl),sum_add_distrib,← mul_sum,
    sum_const_nat (m:=k) (fun _ _ => rfl),Nat.mul_comm S.card k,← sq] at both
  exact both

lemma col_rank (f : ℕ → ℤ) (V : ℤ) (e : ℕ × ℕ) (L : ℕ) :
    (rays f V e L).card^2 ≤ 2*(∑ z ∈ rays f V e L, z.2) + (rays f V e L).card := by
  simpa using rank_bound (rays f V e L) Prod.snd 1 (by
    intro i
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨c,d⟩ := mem_filter.mp hy
    exact ray_once f V e L a c (b.trans d.symm))

lemma stride_rank (hf : NoThree f) (he : Proper e) (V : ℤ) (L : ℕ) :
    (rays f V e L).card^2 + 2*(rays f V e L).card ≤
    4*(∑ z ∈ rays f V e L, stride e z) := by
  let S := rays f V e L
  have pos (z : ℕ × ℕ) (hz : z ∈ S) := (lattice he hz).1
  have bound := rank_bound S (fun z => stride e z - 1) 2 (by
    intro i
    refine le_trans (card_le_card ?_) (stride_fiber hf he V L (i+1))
    intro z hz
    obtain ⟨m,eq⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,by have := pos z m;omega⟩)
  have eq : (∑ z ∈ S, (stride e z - 1)) + S.card = ∑ z ∈ S, stride e z := by
    have ones : S.card = ∑ _z ∈ S, 1 := by simp
    rw [ones,← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    exact Nat.sub_add_cancel (pos _ hz)
  change S.card^2 + 2*S.card ≤ 4*(∑ z ∈ S, stride e z)
  omega

def sweep (f : ℕ → ℤ) (V : ℤ) (e : ℕ × ℕ) (L : ℕ) :=
  ∑ n ∈ range L, amount f V e n * (L-n)

def moment (f : ℕ → ℤ) (V : ℤ) (e : ℕ × ℕ) (L : ℕ) :=
  ∑ n ∈ range L, amount f V e n * (L-n)^2

lemma budget (c q W L : ℕ) (h : 4*W+(q+2)*c^2 ≤ 4*L*c) :
    (q+2)*W ≤ L^2 := by
  have b := Nat.mul_le_mul_left (q+2) h
  zify at b ⊢
  nlinarith only [b,sq_nonneg (((q:ℤ)+2)*c-2*L)]

/-- A sharp triangular-weight inequality valid at every width, with
no rounding loss and no common multiple of the denominators. -/
theorem sweep_bound (hf : NoThree f) (V : ℤ) (he : Proper e) (L : ℕ) :
    (e.2+2) * sweep f V e L ≤ L^2 := by
  let S := rays f V e L
  have hi : S.card^2 ≤ 2*(∑ z ∈ S, z.2)+S.card := col_rank f V e L
  have ht := Nat.mul_le_mul_left e.2 (stride_rank hf he V L)
  have ht' : e.2*(S.card^2+2*S.card) ≤ e.2*(4*(∑ z ∈ S, stride e z)) := ht
  have cost : sweep f V e L + (∑ z ∈ S, z.2) + e.2*(∑ z ∈ S, stride e z) = S.card*L := by
    unfold sweep
    rw [← scatter f V e L (fun n => L-n)]
    change (∑ z ∈ S, (L-z.1)) + (∑ z ∈ S, z.2) + e.2*(∑ z ∈ S, stride e z) = _
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_const_nat
    intro z hz
    have := (ray_mem hz).1
    have := (lattice he hz).2.1
    omega
  apply budget S.card
  have qpos := Nat.mul_le_mul_right S.card he.2.1
  nlinarith only [hi,ht',cost,qpos]

lemma moment_succ (f : ℕ → ℤ) (V : ℤ) (e : ℕ × ℕ) (L : ℕ) :
    moment f V e (L+1) = moment f V e L + sweep f V e L + sweep f V e (L+1) := by
  unfold moment sweep
  rw [sum_range_succ,sum_range_succ (f:=fun i => amount f V e i * (L+1-i))]
  simp only [Nat.add_sub_cancel_left,one_pow,mul_one]
  rw [← add_assoc,← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show L+1-i=L-i+1 by have := mem_range.mp hi;omega]
  ring

theorem moment_bound (hf : NoThree f) (V : ℤ) (he : Proper e) (L : ℕ) :
    3*(e.2+2)*moment f V e L ≤ 2*L^3+L := by
  induction L with
  | zero => simp [moment]
  | succ L ih =>
    rw [moment_succ]
    nlinarith only [ih,sweep_bound hf V he L,sweep_bound hf V he (L+1)]

/-- Reserve q*H^2 from every early column, even if it is unused. -/
def debit (q H i : ℕ) := if i < 7*H then q*H^2 else 0
def net (q H i : ℕ) := (q+2)*(8*H-i)^2 - debit q H i

lemma net_eq (q H i : ℕ) : net q H i + debit q H i = (q+2)*(8*H-i)^2 := by
  apply Nat.sub_add_cancel
  unfold debit
  split
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  omega

lemma sum_net (q H : ℕ) :
    (∑ i ∈ range (8*H), net q H i) + 7*H*(q*H^2) =
      (q+2)* ∑ i ∈ range (8*H), (8*H-i)^2 := by
  have cut : ∑ i ∈ range (8*H), debit q H i = 7*H*(q*H^2) := by
    unfold debit
    rw [← sum_filter]
    have eq : ((range (8*H)).filter (· < 7*H)) = range (7*H) := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [eq,sum_const_nat (m:=q*H^2) (fun _ _ => rfl),card_range]
  rw [← cut,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun i _ => net_eq _ _ _

lemma weighted_square (q a b : ℕ) :
    2*(a+q*b)^2 + q*((a:ℤ)-2*b).natAbs^2 =
      (q+2)*a^2 + 2*q*(q+2)*b^2 := by
  zify
  rw [sq_abs]
  ring

lemma slack (q H i m : ℕ) :
    debit q H i ≤ q*((((8*H-i:ℕ):ℤ)-2*((4*H-m:ℕ):ℤ)).natAbs)^2 +
      q*fee H ((i:ℤ)-2*m) := by
  unfold debit
  split
  next early =>
    by_cases small : (i:ℤ)-2*m ∈ close H
    · rw [fee,if_pos small]
      exact Nat.le_add_left _ _
    have le : H ≤ ((((8*H-i:ℕ):ℤ)-2*((4*H-m:ℕ):ℤ)).natAbs) := by
      unfold close at small
      rw [mem_Icc] at small
      omega
    exact (Nat.mul_le_mul_left q (Nat.pow_le_pow_left le 2)).trans (Nat.le_add_right _ _)
  exact Nat.zero_le _

lemma net_charge (q H i m : ℕ) :
    2*((q+2)*(4*H)-(i+q*m))^2 ≤
      net q H i + 2*q*(q+2)*(4*H-m)^2 + q*fee H ((i:ℤ)-2*m) := by
  have le : (q+2)*(4*H)-(i+q*m) ≤ (8*H-i)+q*(4*H-m) := by
    rw [Nat.mul_sub,Nat.add_mul]
    omega
  have cost := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left le 2)
  have sq := weighted_square q (8*H-i) (4*H-m)
  have taking := slack q H i m
  have := net_eq q H i
  omega

theorem credit (hf : NoThree f) (V : ℤ) (he : Proper e) (H : ℕ) :
    2*moment f V e ((e.2+2)*(4*H)) + 7*H*(e.2*H^2) ≤
      (e.2+2)*(∑ i ∈ range (8*H), (8*H-i)^2) +
      2*e.2*(e.2+2)*(2*∑ i ∈ range (4*H), (4*H-(i+1))^2) +
      e.2*((4*H+2)*H^2) := by
  let L := (e.2+2)*(4*H)
  let S := rays f V e L
  have idx := spend_col f V e L (8*H) (net e.2 H) (by
    intro i hi
    simp [net,Nat.sub_eq_zero_of_le hi])
  have hor := spend_stride hf he V L (4*H) (fun i => (4*H-i)^2) (by
    intro i hi
    simp [Nat.sub_eq_zero_of_le hi.le])
  have extra := spend_bias hf he V L H
  have local_bound : 2*moment f V e L ≤ ∑ z ∈ S,
      (net e.2 H z.2 + 2*e.2*(e.2+2)*(4*H-stride e z)^2 + e.2*fee H (bias e z)) := by
    unfold moment
    rw [← scatter f V e L (fun n => (L-n)^2),mul_sum]
    apply sum_le_sum
    intro z hz
    have le := net_charge e.2 H z.2 (stride e z)
    rw [← (lattice he hz).2.1] at le
    exact le
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at local_bound
  have upper := Nat.add_le_add (Nat.add_le_add idx
    (Nat.mul_le_mul_left (2*e.2*(e.2+2)) hor)) (Nat.mul_le_mul_left e.2 extra)
  have join := local_bound.trans upper
  have all := Nat.add_le_add_right join (7*H*(e.2*H^2))
  rw [← sum_net]
  unfold L at all
  omega

lemma sums_bound (hq : 0 < q) (hN : 0 < N) :
    3*((q+2)*(∑ i ∈ range (2*N), (2*N-i)^2) +
      2*q*(q+2)*(2*∑ i ∈ range N, (N-(i+1))^2)) ≤
      4*(q+2)^2*N^3+3*(q+2)*N := by
  have first := congrArg (fun x : ℕ => (q+2)*x) (sum_sq_down (2*N))
  have second := congrArg (fun x : ℕ => q*(q+2)*x) (sum_sq_less N)
  zify at hq hN first second ⊢
  have h : 0 ≤ ((q:ℤ)+2)*(q-1)*N*(3*N-1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
  nlinarith only [first,second,h]

/-- At these widths the rank estimate for a single direction
admits a strict cubic saving. -/
theorem saving (hf : NoThree f) (V : ℤ) (he : Proper e) (hH : 4 ≤ H) :
    6*moment f V e ((e.2+2)*(4*H)) + 4*e.2*H^3 ≤
      4*(e.2+2)^2*(4*H)^3 := by
  have hq := he.2.1
  have upper := sums_bound hq (by omega : 0 < 4*H)
  rw [show 2*(4*H)=8*H by ring] at upper
  have h₁ := Nat.mul_le_mul_left (e.2*H^2) (show 7*H+6 ≤ 9*H by omega)
  have h₂ := Nat.mul_le_mul_left (e.2*H) (show 36≤3*H^2 by nlinarith)
  have h₃ := Nat.mul_le_mul_right (12*H) (show e.2+2≤3*e.2 by omega)
  nlinarith only [h₁,h₂,h₃,credit hf V he H,upper]

def cost (e : ℕ × ℕ) : ℚ := 1 / (e.2 + 2 : ℚ)

lemma charge {W : ℕ} (h : W * (e.2+2) ≤ 4*L^3+2*L) :
    (W:ℚ) ≤ ((4*L^3+2*L:ℕ):ℚ)*cost e := by
  rw [cost,← mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity : 0 < (e.2:ℚ)+2)).mpr
  exact_mod_cast h

lemma account (hf : NoThree f) (V : ℤ) (he : Proper e)
    (hH : 4 ≤ H) (hL : L = (d₀.2+2)*(4*H)) :
    ((6*moment f V e L + (if e=d₀ then 4*d₀.2*H^3 else 0) : ℕ):ℚ) ≤
      ((4*L^3+2*L:ℕ):ℚ)*cost e := by
  apply charge
  split
  next eq =>
    subst e
    subst L
    have le := Nat.mul_le_mul_right (d₀.2+2) (saving hf V he hH)
    exact le.trans (by rw [show 4*(d₀.2+2)^2*(4*H)^3*(d₀.2+2)=
      4*((d₀.2+2)*(4*H))^3 by ring];exact Nat.le_add_right _ _)
  nlinarith only [moment_bound hf V he L]

theorem total_account (hf : NoThree f) (V : ℤ)
    (proper : ∀ e ∈ D, Proper e) (incl : d₀ ∈ D) (small : ∑ e ∈ D, cost e ≤ 1)
    (hH : 4 ≤ H) (hL : L = (d₀.2+2)*(4*H)) :
    6*(∑ e ∈ D, moment f V e L) + 4*d₀.2*H^3 ≤ 4*L^3+2*L := by
  let w := fun e => 6*moment f V e L + (if e=d₀ then 4*d₀.2*H^3 else 0)
  have pay : (∑ e ∈ D, (w e:ℚ)) ≤ ∑ e ∈ D, ((4*L^3+2*L:ℕ):ℚ)*cost e :=
    sum_le_sum fun e he => account hf V (proper e he) hH hL
  rw [← mul_sum] at pay
  have res := pay.trans (mul_le_of_le_one_right (by positivity) small)
  have nat : ∑ e ∈ D, w e ≤ 4*L^3+2*L := by exact_mod_cast res
  simpa only [w,sum_add_distrib,← mul_sum,sum_ite_eq',if_pos incl] using nat

theorem moment_lower (f : ℕ → ℤ) (V : ℤ) (D : Finset (ℕ × ℕ)) (L : ℕ) :
    2 * (∑ n ∈ range L, (L-n)^2) ≤
      (∑ e ∈ D, moment f V e L) + (clear f V D L).card*(2*L^2) := by
  let C := 2*L^2
  have miss : (clear f V D L).card*C =
      ∑ n ∈ range L, if ∀ e ∈ D, amount f V e n < 2 then C else 0 := by
    rw [← sum_filter,sum_const_nat (m:=C) (fun _ _ => rfl)]
    rfl
  change _ ≤ _ + (clear f V D L).card*C
  unfold moment
  rw [miss,Finset.sum_comm (s:=D),← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro n _
  split
  · have a := Nat.pow_le_pow_left (Nat.sub_le L n) 2
    exact (Nat.mul_le_mul_left 2 a).trans (Nat.le_add_left _ _)
  next h =>
    push Not at h
    obtain ⟨e,he,large⟩ := h
    rw [Nat.add_zero]
    exact (Nat.mul_le_mul_right _ large).trans
      (single_le_sum (f:=fun d => amount f V d n * (L-n)^2) (fun _ _ => Nat.zero_le _) he)

/-- A positive fraction of columns is simultaneously free even on
the critical boundary where the sum of the costs equals one. -/
theorem avoid (hf : NoThree f) (V : ℤ)
    (proper : ∀ e ∈ D, Proper e) (incl : d₀ ∈ D) (small : ∑ e ∈ D, cost e ≤ 1)
    (hH : 4 ≤ H) (hL : L = (d₀.2+2)*(4*H)) :
    d₀.2*H ≤ 48*(d₀.2+2)^2*(clear f V D L).card := by
  have upper := total_account hf V proper incl small hH hL
  have lower := moment_lower f V D L
  have le : 4*d₀.2*H^3 ≤ 12*(clear f V D L).card*L^2 := by
    nlinarith only [upper,lower,sum_sq_down L,Nat.zero_le (L^2)]
  have pos : 0 < H^2 := Nat.pow_pos (by omega)
  apply (Nat.mul_le_mul_right_iff pos).mp
  subst L
  nlinarith only [le]

/-- There is no restriction on the cardinality of P. -/
def affordable (P : Set (ℕ × ℕ)) : Prop :=
  ∀ D : Finset (ℕ × ℕ), (∀ e ∈ D, e ∈ P) → ∑ e ∈ D, cost e ≤ 1

noncomputable def escaped (f : ℕ → ℤ) (V : ℤ) (P : Set (ℕ × ℕ)) (L : ℕ) :
    Finset ℕ := by
  classical
  exact (range L).filter (fun n => ∀ e ∈ P, amount f V e n < 2)

lemma escaped_mem : n ∈ escaped f V P L ↔ n < L ∧ ∀ e ∈ P, amount f V e n < 2 := by
  classical
  simp only [escaped,mem_filter,mem_range]

lemma capture (f : ℕ → ℤ) (V : ℤ) (L : ℕ) (incl : d₀ ∈ P) :
    ∃ D : Finset (ℕ × ℕ), d₀ ∈ D ∧ (∀ e ∈ D, e ∈ P) ∧ clear f V D L ⊆ escaped f V P L := by
  classical
  have pick : ∀ n : ℕ, ∃ d ∈ P, amount f V d n < 2 → ∀ e ∈ P, amount f V e n < 2 := by
    intro n
    by_cases h : ∀ e ∈ P, amount f V e n < 2
    · exact ⟨d₀,incl,fun _ => h⟩
    push Not at h
    obtain ⟨e,he,bad⟩ := h
    exact ⟨e,he,fun good => absurd good (not_lt.mpr bad)⟩
  choose d member cover using pick
  refine ⟨insert d₀ ((range L).image d),mem_insert_self _ _,?_,?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · exact incl
    obtain ⟨n,_,rfl⟩ := mem_image.mp he
    exact member n
  intro n hn
  obtain ⟨lt,good⟩ := mem_filter.mp hn
  exact escaped_mem.mpr ⟨mem_range.mp lt,cover n (good (d n)
    (mem_insert_of_mem (mem_image_of_mem d lt)))⟩

theorem many_escapes (hf : NoThree f) (V : ℤ)
    (proper : ∀ e ∈ P, Proper e) (incl : d₀ ∈ P) (small : affordable P)
    (hH : 4 ≤ H) (hL : L = (d₀.2+2)*(4*H)) :
    d₀.2*H ≤ 48*(d₀.2+2)^2*(escaped f V P L).card := by
  obtain ⟨D,hd,sub,cmp⟩ := capture f V L incl
  exact (avoid hf V (fun e he => proper e (sub e he)) hd (small D sub) hH hL).trans
    (Nat.mul_le_mul_left _ (card_le_card cmp))

theorem positive_density (hf : NoThree f) (V : ℤ)
    (proper : ∀ e ∈ P, Proper e) (incl : d₀ ∈ P) (small : affordable P)
    (big : 16*(d₀.2+2) ≤ L) :
    d₀.2*L ≤ 240*(d₀.2+2)^3*(escaped f V P L).card := by
  let Q := d₀.2+2
  let H := L / (4*Q)
  have pos : 0 < 4*Q := by unfold Q;omega
  have hH : 4 ≤ H := (Nat.le_div_iff_mul_le pos).mpr (by unfold Q;omega)
  have lo : Q*(4*H) ≤ L := by
    rw [show Q*(4*H)=4*Q*H by ring]
    exact Nat.mul_div_le _ _
  have top : L < (H+1)*(4*Q) := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self H)
  have up : L ≤ 5*Q*H := by nlinarith only [top,Nat.mul_le_mul_left Q hH]
  have sub : escaped f V P (Q*(4*H)) ⊆ escaped f V P L := by
    intro n hn
    obtain ⟨lt,h⟩ := escaped_mem.mp hn
    exact escaped_mem.mpr ⟨lt.trans_le lo,h⟩
  have le : d₀.2*H ≤ 48*Q^2*(escaped f V P L).card :=
    (many_escapes hf V proper incl small hH rfl).trans (Nat.mul_le_mul_left _ (card_le_card sub))
  change d₀.2*L ≤ 240*Q^3*_
  nlinarith only [Nat.mul_le_mul_left d₀.2 up,Nat.mul_le_mul_left (5*Q) le]

end SecantBudget

theorem OMA.solution : OMA.R_mo_338528_R2_H2_R1_H2_R1.H1 := by
  intro f hf V P d good incl small L big
  exact SecantBudget.positive_density (f:=f) (P:=P) (d₀:=d) hf V good incl small big
