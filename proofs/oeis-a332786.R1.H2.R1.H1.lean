import OMAReductions.R_oeis_a332786_R1_H2_R1

/-!
## A332786. A supercongruence for the mixed case

Work with rationals integral at p. The design of the reduction is due to
@parton69 (R1) and @Deldor14 (R1.H2.R1).

Write twice the truncated sum as a binomial sum plus a harmonic sum.
Separate indices divisible by p from the other indices. For the latter,
reflection pairs the denominators. For the former we prove a relative
form of the Jacobsthal binomial congruence using products over p-units.
Neither the harmonic estimate nor the product estimate requires that
the interval length be a power of p.
-/

open Finset
namespace A332786Step

variable {p n : ℕ} [hp : Fact p.Prime]

def R (p : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ 1

variable {x y a b : ℚ}

lemma rn (n : ℕ) : R p (n:ℚ) := padicNorm.of_nat n
omit hp in lemma r0 : R p 0 := by simp [R]
omit hp in lemma r1 : R p 1 := by simp [R]
lemma R.add (hx : R p x) (hy : R p y) : R p (x+y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)
lemma R.sub (hx : R p x) (hy : R p y) : R p (x-y) :=
  padicNorm.sub.trans (max_le hx hy)
lemma R.mul (hx : R p x) (hy : R p y) : R p (x*y) := by
  unfold R at *
  rw [padicNorm.mul]
  exact mul_le_one₀ hx (padicNorm.nonneg _) hy
lemma R.inv (h : padicNorm p x = 1) : R p (1/x) := by
  rw [R, padicNorm.div, h, padicNorm.one, div_one]
lemma ri (h : ¬ p ∣ n) : R p (1/(n:ℚ)) :=
  R.inv ((padicNorm.nat_eq_one_iff _).mpr h)
lemma rsum {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ i ∈ s, R p (f i)) :
    R p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (r0 (p:=p))
  | @insert i s h ih =>
    rw [sum_insert h]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- Divisibility in the ring of rationals integral at p. -/
def D (p : ℕ) (a x : ℚ) : Prop := ∃ y : ℚ, R p y ∧ x = a*y

lemma D.sub (hx : D p a x) (hy : D p a y) : D p a (x-y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨_,hu.sub hv, (mul_sub ..).symm⟩

lemma D.add (hx : D p a x) (hy : D p a y) : D p a (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨_,hu.add hv, (mul_add ..).symm⟩

lemma dsum {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ i ∈ s, D p a (f i)) :
    D p a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,r0,by simp⟩
  | @insert i s h ih =>
    rw [sum_insert h]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

lemma D.cancel (h : D p a (x*y)) (hu : padicNorm p x = 1) : D p a y := by
  have hn : x ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨z,hz,e⟩ := h
  refine ⟨_,hz.mul (R.inv hu),?_⟩
  rw [← mul_assoc, ← e]
  field_simp

lemma two (h5 : 5 ≤ p) : padicNorm p 2 = 1 := by
  have h : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  simpa using (padicNorm.nat_eq_one_iff (p:=p) 2).mpr h

def U (p n : ℕ) := (Icc 1 n).filter fun i => ¬ p ∣ i

omit hp in lemma inside {i : ℕ} (hn : p ∣ n) (hi : i ∈ U p n) :
    0 < i ∧ i < n ∧ ¬ p ∣ i := by
  obtain ⟨hi,hp'⟩ := mem_filter.mp hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  exact ⟨h1, lt_of_le_of_ne h2 (by rintro rfl; contradiction), hp'⟩

omit hp in lemma flipU (hn : p ∣ n) (i : ℕ) (hi : i ∈ U p n) : n-i ∈ U p n := by
  obtain ⟨_,lt,nd⟩ := inside hn hi
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    fun h => nd ((Nat.dvd_sub_iff_right lt.le hn).mp h)⟩

omit hp in lemma flipSum (hn : p ∣ n) (f : ℕ → ℚ) :
    ∑ i ∈ U p n, f (n-i) = ∑ i ∈ U p n, f i :=
  sum_nbij' (n - ·) (n - ·) (flipU hn) (flipU hn)
    (fun _ hi => Nat.sub_sub_self (inside hn hi).2.1.le)
    (fun _ hi => Nat.sub_sub_self (inside hn hi).2.1.le) (fun _ _ => rfl)

-- A permutation multiplier congruent to two at p and one on the
-- complementary factor. Simply doubling would fail for even n.
lemma multiplier (h5 : 5 ≤ p) (hpos : n ≠ 0) :
    ∃ q : ℕ, n.Coprime q ∧ ¬ p ∣ q ∧ padicNorm p ((q:ℚ)^2 - 1) = 1 := by
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos p hp.out.ne_one
  obtain ⟨q,hq,hqu⟩ := Nat.chineseRemainder (hp.out.coprime_iff_not_dvd.mpr hu) 2 1
  have nd : ¬ p ∣ q := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((hq.dvd_iff (dvd_refl _)).mp h)
    omega
  refine ⟨q,?_,nd,?_⟩
  · rw [he, Nat.coprime_mul_iff_left]
    exact ⟨(hp.out.coprime_iff_not_dvd.mpr nd).pow_left e,
      Nat.Coprime.symm (by rw [Nat.coprime_iff_gcd_eq_one, hqu.gcd_eq]; simp)⟩
  · have hq0 : 0 < q := Nat.pos_of_ne_zero (fun e => nd (e ▸ dvd_zero _))
    have step : ¬p ∣ q^2-1 := by
      intro hd
      have hh : q^2 ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (Nat.one_le_pow 2 q hq0)).mpr hd).symm
      have heq : 2^2 = (1:ℕ) := ((hq.pow 2).symm.trans hh).eq_of_lt_of_lt (by omega) (by omega)
      omega
    have h := (padicNorm.nat_eq_one_iff _).mpr step
    rw [Nat.cast_sub (by have := Nat.one_le_pow 2 q hq0; omega), Nat.cast_pow, Nat.cast_one] at h
    exact h

end A332786Step

/-! ### Reciprocal squares and the harmonic sum -/
namespace A332786Step

variable {p n : ℕ} [hp : Fact p.Prime]

lemma sqsum (h5 : 5 ≤ p) (hn : p ∣ n) (hn0 : n ≠ 0) :
    D p (n:ℚ) (∑ i ∈ U p n, (1/(i:ℚ))^2) := by
  obtain ⟨q,hcq,hq,hq2⟩ := multiplier h5 hn0
  let f (i : ℕ) := q*i % n
  have frm (i : ℕ) : (f i:ℚ) + (n:ℚ)*↑(q*i/n) = (q:ℚ)*i := by
    exact_mod_cast Nat.mod_add_div (q*i) n
  have maps (i : ℕ) (hi : i ∈ U p n) : f i ∈ U p n := by
    have nd : ¬ p ∣ f i := by
      have hh : f i ≡ q*i [MOD n] := by simp [Nat.ModEq, f]
      exact fun he => (inside hn hi).2.2 <|
        (hp.out.dvd_mul.mp ((hh.dvd_iff hn).mp he)).resolve_left hq
    have hz : f i ≠ 0 := by intro h; exact nd (h ▸ dvd_zero _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz,
       (Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)).le⟩, nd⟩
  have inj : Set.InjOn f (↑(U p n)) := by
    intro i hi j hj h
    have eq : q*i ≡ q*j [MOD n] := h
    exact (eq.cancel_left_of_coprime hcq).eq_of_lt_of_lt
      (inside hn hi).2.1 (inside hn hj).2.1
  have image : (U p n).image f = U p n := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr maps)
    rw [card_image_of_injOn inj]
  apply D.cancel (x := (q:ℚ)^2 - 1) _ hq2
  rw [sub_mul, one_mul]
  have reindex : ∑ i ∈ U p n, (1/(f i:ℚ))^2 = ∑ i ∈ U p n, (1/(i:ℚ))^2 := by
    calc
      _ = ∑ j ∈ (U p n).image f, (1/(j:ℚ))^2 := (sum_image inj).symm
      _ = _ := by rw [image]
  conv => arg 3; lhs; rhs; rw [← reindex]
  rw [mul_sum, ← sum_sub_distrib]
  apply dsum
  intro i hi
  obtain ⟨hi0,_,hdi⟩ := inside hn hi
  obtain ⟨hf0,_,hdf⟩ := inside hn (maps i hi)
  have hc : (i:ℚ) ≠ 0 := by positivity
  have hd : (f i:ℚ) ≠ 0 := by positivity
  refine ⟨_,((rn (p:=p) (q*i/n)).mul (((rn q).mul (rn i)).add (rn (f i)))).mul
    (((ri hdi).mul (ri hdi)).mul ((ri hdf).mul (ri hdf))), ?_⟩
  have hz : (n:ℚ) * ↑(q*i/n) = (q:ℚ)*i - f i := by linarith [frm i]
  field_simp
  linear_combination - ((q:ℚ)*i + f i) * hz

lemma tsum (h5 : 5 ≤ p) (hn : p ∣ n) (hn0 : n ≠ 0) :
    D p (n:ℚ) (∑ i ∈ U p n, (1/(i:ℚ)) * (1/((n:ℚ)-i))) := by
  have hh := sqsum h5 hn hn0
  rw [← sub_add_cancel (∑ i ∈ U p n, (1/(i:ℚ)) * (1/((n:ℚ)-i)))
    (-(∑ i ∈ U p n, (1/(i:ℚ))^2)), sub_neg_eq_add, ← sub_eq_add_neg]
  apply D.sub _ hh
  rw [← sum_add_distrib]
  apply dsum
  intro i hi
  obtain ⟨a,b,c⟩ := inside hn hi
  obtain ⟨d,_,e⟩ := inside hn (flipU hn i hi)
  have h0 : (i:ℚ) ≠ 0 := by positivity
  have h1 : (n:ℚ) - i ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast b.ne')
  refine ⟨_,((ri c).mul (ri c)).mul (ri e),?_⟩
  rw [Nat.cast_sub b.le]
  field_simp
  ring

lemma harmonic (h5 : 5 ≤ p) (hn : p ∣ n) (hn0 : n ≠ 0) :
    D p ((n:ℚ)^2) (∑ i ∈ U p n, 1/(i:ℚ)) := by
  obtain ⟨w,hw,eq⟩ := tsum h5 hn hn0
  apply D.cancel (x:=2) _ (two h5)
  refine ⟨w,hw,?_⟩
  rw [sq, mul_assoc, ← eq, two_mul, mul_sum]
  conv => lhs; rhs; rw [← flipSum hn (fun i => 1/(i:ℚ))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨a,b,_⟩ := inside hn hi
  have h0 : (i:ℚ) ≠ 0 := by positivity
  have h1 : (n:ℚ) - i ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast b.ne')
  rw [Nat.cast_sub b.le]
  field_simp
  ring

end A332786Step

/-! ### Reflecting the product, including its second-order remainder -/
namespace A332786Step

variable {p n : ℕ} [hp : Fact p.Prime]

lemma expand {s : Finset ℕ} {f : ℕ → ℚ} {x : ℚ} (hx : R p x)
    (hf : ∀ i ∈ s, R p (f i)) :
    ∃ w, R p w ∧ ∏ i ∈ s, (1+x*f i) = 1 + x * (∑ i ∈ s, f i) + x^2 * w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,r0,by simp⟩
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, R p (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    obtain ⟨w,hw,eq⟩ := ih hs
    refine ⟨_,hw.add ((hf i (mem_insert_self ..)).mul ((rsum hs).add (hx.mul hw))),?_⟩
    rw [prod_insert hi, eq, sum_insert hi]
    ring

def block (p n k : ℕ) : ℚ := ∏ i ∈ U p n, (1 + (k:ℚ)*(1/(i:ℚ)))

lemma block_unit {k : ℕ} (h5 : 5 ≤ p) (hk : p ∣ k) :
    padicNorm p (block p n k + 1) = 1 := by
  have hr : ∀ i ∈ U p n, R p (1 / (i:ℚ)) := fun i hi => ri (mem_filter.mp hi).2
  obtain ⟨w,hw,eq⟩ := expand (rn k) hr
  have hu := (rsum hr).add ((rn k).mul hw)
  have he : block p n k + 1 = 2 + (k:ℚ)*((∑ i ∈ U p n, 1/(i:ℚ)) + k*w) := by
    unfold block
    rw [eq]
    ring
  have lt : padicNorm p ((k:ℚ)*((∑ i ∈ U p n, 1/(i:ℚ)) + k*w)) < 1 := by
    rw [padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) hu)
      ((padicNorm.nat_lt_one_iff _).mpr hk)
  rw [he, padicNorm.add_eq_max_of_ne (by rw [two h5]; exact lt.ne'), two h5, max_eq_left lt.le]

-- For P = ∏ (1 + k/i), multiply P by its reflection. The paired
-- factor is 1 + k(n+k)/(i(n-i)). Its linear term gains n from tsum,
-- and its quadratic remainder gains n since k/n is integral at p.
lemma block_D {k : ℕ} (h5 : 5 ≤ p) (hn : p ∣ n) (hn0 : n ≠ 0) (hk : p ∣ k)
    (hr : R p ((k:ℚ)/n)) :
    D p ((n:ℚ)*k*(n+k)) (block p n k - 1) := by
  let f (i : ℕ) := (1/(i:ℚ))*(1/((n:ℚ)-i))
  let t := (k:ℚ)*(n+k)
  have he : block p n k ^ 2 = ∏ i ∈ U p n, (1+t*f i) := by
    have rev : (∏ i ∈ U p n, (1 + (k:ℚ)*(1/((n-i:ℕ):ℚ)))) = block p n k :=
      prod_nbij' (n - ·) (n - ·) (flipU hn) (flipU hn)
        (fun _ hi => Nat.sub_sub_self (inside hn hi).2.1.le)
        (fun _ hi => Nat.sub_sub_self (inside hn hi).2.1.le) (fun _ _ => rfl)
    rw [sq]
    conv => lhs; rhs; rw [← rev]
    unfold block
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    obtain ⟨a,b,_⟩ := inside hn hi
    have h0 : (i:ℚ) ≠ 0 := by positivity
    have h1 : (n:ℚ) - i ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast b.ne')
    dsimp only [t, f]
    rw [Nat.cast_sub b.le]
    field_simp
    ring
  have hf : ∀ i ∈ U p n, R p (f i) := by
    intro i hi
    have h := (ri (inside hn hi).2.2).mul (ri (inside hn (flipU hn i hi)).2.2)
    rw [Nat.cast_sub (inside hn hi).2.1.le] at h
    exact h
  obtain ⟨w,hw,eq⟩ := expand ((rn k).mul ((rn n).add (rn k))) hf
  obtain ⟨u,hu,eu⟩ := tsum h5 hn hn0
  change (∑ i ∈ U p n, f i) = (n:ℚ)*u at eu
  apply D.cancel _ (block_unit (n:=n) h5 hk)
  rw [show (block p n k + 1)*(block p n k - 1) = block p n k ^ 2 - 1 by ring, he]
  unfold t
  rw [eq,eu]
  refine ⟨_,hu.add ((hr.mul ((rn n).add (rn k))).mul hw),?_⟩
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn0
  field_simp
  ring

end A332786Step

/-! ### A relative binomial congruence, retaining the smaller binomial coefficient -/
namespace A332786Step

variable {p n : ℕ}

lemma choose_prod (n k : ℕ) :
    ((k+n).choose n:ℚ) = ∏ i ∈ Icc 1 n, (1 + (k:ℚ)*(1/(i:ℚ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), ← ih, ← Nat.add_assoc]
    have h : ((k+n+1).choose (n+1):ℚ) * ((n:ℚ)+1) =
        ((k:ℚ)+n+1) * ((k+n).choose n:ℚ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (k+n) n).symm
    push_cast
    field_simp
    linarith

lemma bijM (hp : 0 < p) (f g : ℕ → ℚ) (hf : ∀ i ∈ Icc 1 n, f i = g (p*i)) :
    ∏ i ∈ Icc 1 n, f i = ∏ i ∈ Icc 1 (p*n) with p ∣ i, g i := by
  apply prod_bij (fun i _ => p*i)
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hl,Nat.mul_le_mul_left _ hu⟩,
      dvd_mul_right ..⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro j hj
    obtain ⟨hb,k,rfl⟩ := mem_filter.mp hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    exact ⟨k,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,
      le_of_mul_le_mul_left hu hp⟩,rfl⟩
  · exact hf

lemma scaled (hp : 0 < p) (n k : ℕ) :
    ((p*(k+n)).choose (p*n):ℚ) = ((k+n).choose n : ℚ)*block p (p*n) (p*k) := by
  rw [Nat.mul_add, choose_prod, choose_prod]
  unfold block U
  rw [← prod_filter_mul_prod_filter_not (Icc 1 (p*n)) (fun i => p ∣ i)]
  congr 1
  symm
  apply bijM hp
  intro i hi
  have hn : (p:ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

variable [hp : Fact p.Prime]

-- The choice of the factor with smaller valuation can be made in either
-- order by binomial symmetry. The two arguments below are p*n and p*k.
lemma jacOne {k : ℕ} (h5 : 5 ≤ p) (hn : 0 < n) (hr : R p ((↑(p*k):ℚ)/(↑(p*n):ℚ))) :
    D p ((↑(p*n):ℚ)*↑(p*k)*↑(p*(k+n))*↑((k+n).choose n))
      (((p*(k+n)).choose (p*n):ℚ) - ((k+n).choose n:ℚ)) := by
  have h := block_D h5 (dvd_mul_right p n) (Nat.mul_pos hp.out.pos hn).ne'
    (dvd_mul_right p k) hr
  obtain ⟨w,hw,eq⟩ := h
  refine ⟨_,hw,?_⟩
  rw [scaled hp.out.pos, ← mul_sub_one, eq, Nat.mul_add, Nat.cast_add]
  ring

lemma jac {k : ℕ} (h5 : 5 ≤ p) (hn : 0 < n) (hk : 0 < k) :
    D p ((↑(p*n):ℚ)*↑(p*k)*↑(p*(k+n))*↑((k+n).choose n))
      (((p*(k+n)).choose (p*n):ℚ) - ((k+n).choose n:ℚ)) := by
  have hh (i : ℕ) (hi : 0 < i) : 0 < padicNorm p (↑(p*i):ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero
      (by exact_mod_cast (Nat.mul_pos hp.out.pos hi).ne')).symm
  rcases le_total (padicNorm p (↑(p*k):ℚ)) (padicNorm p (↑(p*n):ℚ)) with h|h
  · apply jacOne h5 hn
    rw [R, padicNorm.div, div_le_one (hh _ hn)]
    exact h
  · have H := jacOne (k:=n) h5 hk (by
      rw [R, padicNorm.div, div_le_one (hh _ hk)]
      exact h)
    rw [Nat.add_comm n k, mul_comm (↑(p*k):ℚ),
      Nat.choose_symm_of_eq_add (show p*(k+n) = p*k + p*n from Nat.mul_add ..),
      Nat.choose_symm_of_eq_add (show k+n = k+n from rfl)] at H
    exact H

end A332786Step

/-! ### Binomial transform and the terms away from p -/
namespace A332786Step

variable {p n : ℕ}

def W (n i : ℕ) : ℚ := ((n.choose i : ℚ) + 1)/i
def S (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, W n i

lemma lower {i n : ℕ} (hi : 0 < i) (hn : 0 < n) :
    (n.choose i:ℚ)*i = (n:ℚ)*↑((n-1).choose (i-1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm

lemma doubling (n : ℕ) :
    S n = 2 * ∑ i ∈ Icc 1 n, (2:ℚ)^(i-1)/i := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have hsum : ∑ i ∈ Icc 1 (n+1), (n+1).choose i = 2^(n+1)-1 := by
      have hh := Nat.sum_range_choose (n+1)
      have he : Icc 0 (n+1) = insert 0 (Icc 1 (n+1)) := by ext i; simp; omega
      rw [Finset.range_eq_Ico, Ico_add_one_right_eq_Icc, he,
        sum_insert (by simp), Nat.choose_zero_right] at hh
      omega
    have cast : ∑ i ∈ Icc 1 (n+1), ((n+1).choose i:ℚ) = (2:ℚ)^(n+1)-1 := by
      rw [← Nat.cast_sum, hsum, Nat.cast_sub (by have := Nat.one_le_pow (n+1) 2 (by decide); omega)]
      push_cast
      rfl
    have hW : ∀ i ∈ Icc 1 (n+1), W (n+1) i = W n i + ((n+1).choose i:ℚ)/(n+1) := by
      intro i hi
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show 0 < i from (mem_Icc.mp hi).1).ne'
      have hl := lower (i:=i+1) (n:=n+1) (by omega) (by omega)
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, Nat.choose_succ_succ] at hl
      unfold W
      rw [Nat.choose_succ_succ]
      push_cast
      field_simp
      linarith
    have hstep : S (n+1) = S n + 1/((n:ℚ)+1) + ((2:ℚ)^(n+1)-1)/(n+1) := by
      unfold S
      rw [sum_congr rfl hW, sum_add_distrib, ← sum_div, cast, sum_Icc_succ_top (by omega)]
      simp [W]
    rw [hstep, ih, sum_Icc_succ_top (by omega : 1 ≤ n+1) (fun i => (2:ℚ)^(i-1)/i)]
    rw [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

variable [hp : Fact p.Prime]

lemma off (h5 : 5 ≤ p) (hn : p ∣ n) (hn0 : n ≠ 0) :
    D p ((n:ℚ)^2) (∑ i ∈ U p n, W n i) := by
  have he : ∑ i ∈ U p n, W n i =
      (∑ i ∈ U p n, (n.choose i:ℚ)/i) + ∑ i ∈ U p n, 1/(i:ℚ) := by
    simp only [W, add_div, sum_add_distrib]
  rw [he]
  apply D.add _ (harmonic h5 hn hn0)
  apply D.cancel (x:=2) _ (two h5)
  rw [two_mul]
  conv => arg 3; rhs; rw [← flipSum hn (fun i => (n.choose i:ℚ)/i)]
  rw [← sum_add_distrib]
  apply dsum
  intro i hi
  obtain ⟨a,b,c⟩ := inside hn hi
  obtain ⟨_,_,e⟩ := inside hn (flipU hn i hi)
  have h0 : (i:ℚ) ≠ 0 := by positivity
  have h1 : (n:ℚ) - i ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast b.ne')
  refine ⟨_,((rn ((n-1).choose (i-1))).mul ((ri c).mul (ri c))).mul (ri e),?_⟩
  rw [Nat.choose_symm b.le, Nat.cast_sub b.le]
  field_simp
  linear_combination (n:ℚ) * lower a (Nat.pos_of_ne_zero hn0)

end A332786Step

/-! ### Reassembling the sum at indices divisible by p -/
namespace A332786Step

variable {p n : ℕ} [hp : Fact p.Prime]

-- After dividing by p*i the factor p*k is left over. Together
-- with the smaller binomial it supplies the remaining factor p*n.
lemma term (h5 : 5 ≤ p) {i : ℕ} (hi : i ∈ Icc 1 n) :
    D p ((↑(p*n):ℚ)^2) (W (p*n) (p*i) - W n i / p) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hn : 0 < n := by omega
  have hp0 : 0 < p := hp.out.pos
  have hi0 : 0 < i := hl
  rcases eq_or_lt_of_le hu with rfl|hlt
  · refine ⟨0,r0,?_⟩
    simp only [W, Nat.choose_self, Nat.cast_one, Nat.cast_mul]
    field_simp
    ring
  let k := n-i
  have hk : 0 < k := by unfold k; omega
  have hki : k+i = n := Nat.sub_add_cancel hu
  have h := jac h5 hi0 hk

  rw [hki] at h
  obtain ⟨w,hw,eq⟩ := h
  have hch : (n.choose i:ℚ)*k = (n:ℚ)*↑((n-1).choose (k-1)) := by
    rw [← Nat.choose_symm_of_eq_add hki.symm]
    exact lower hk hn
  refine ⟨_,(rn ((n-1).choose (k-1))).mul hw,?_⟩
  have hcoe : (p:ℚ) * n ≠ 0 := by positivity
  unfold W
  push_cast at eq ⊢
  field_simp
  linear_combination eq + (p:ℚ)^3*i*n*w*hch

lemma step (h5 : 5 ≤ p) (hn : 0 < n) :
    D p ((↑(p*n):ℚ)^2) (S (p*n) - S n / p) := by
  have hp0 := hp.out.pos
  have mult : ∑ i ∈ Icc 1 n, W (p*n) (p*i) =
      ∑ i ∈ Icc 1 (p*n) with p ∣ i, W (p*n) i := by
    apply sum_bij (fun i _ => p*i)
    · intro i hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp0 hl,Nat.mul_le_mul_left _ hu⟩,
        dvd_mul_right ..⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hp0 he
    · intro j hj
      obtain ⟨hb,k,rfl⟩ := mem_filter.mp hj
      obtain ⟨hl,hu⟩ := mem_Icc.mp hb
      exact ⟨k,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,
        le_of_mul_le_mul_left hu hp0⟩,rfl⟩
    · intros; rfl
  unfold S
  rw [← sum_filter_add_sum_filter_not (Icc 1 (p*n)) (fun i => p ∣ i),
    ← mult, add_sub_right_comm, sum_div, ← sum_sub_distrib]
  exact (dsum (fun _ hi => term h5 hi)).add
    (off h5 (dvd_mul_right p n) (Nat.mul_pos hp0 hn).ne')

end A332786Step

/-! ### Scaling back to the required valuation -/
namespace A332786Step

lemma val {p : ℕ} [hp : Fact p.Prime] {a : ℕ} {x : ℚ}
    (h : D p ((p:ℚ)^a) x) : x = 0 ∨ (a:ℤ) ≤ padicValRat p x := by
  obtain ⟨y,hy,rfl⟩ := h
  by_cases hz : y = 0
  · exact Or.inl (by rw [hz,mul_zero])
  have hy' : 0 ≤ padicValRat p y := by
    unfold R at hy
    rw [padicNorm.eq_zpow_of_nonzero hz, ← zpow_zero (p:ℚ),
      zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt : (1:ℚ) < p)] at hy
    omega
  have p0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  right
  rw [padicValRat.mul (pow_ne_zero _ p0) hz, padicValRat.pow, padicValRat.self hp.out.one_lt]
  simpa using hy'

end A332786Step

open A332786Step in
theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R1.H1 := by
  intro p e m hp h5 hm _
  let _ : Fact p.Prime := ⟨hp⟩
  let F (n : ℕ) := ∑ i ∈ Icc 1 n, (2:ℚ)^(i-1)/i
  let n := p^e*m
  have hp0 : 0 < p := hp.pos
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨w,hw,eq⟩ := step h5 hn
  rw [doubling,doubling] at eq
  change 2*F (p*n) - 2*F n/p = (↑(p*n):ℚ)^2*w at eq
  let d := (p:ℚ)^(e+1)*(-1/(↑(p*n):ℚ) + F (p*n)) -
      (p:ℚ)^e * (-1/(n:ℚ)+F n)
  have heq : d = (p:ℚ)^(3*(e+1)) * ((m:ℚ)*m*w*(1/2)) := by
    have hs : F (p*n) = F n / p + (↑(p*n):ℚ)^2*w/2 := by linear_combination eq / 2
    have hpq : (p:ℚ) ≠ 0 := by positivity
    dsimp only [d]
    rw [hs, pow_succ, Nat.cast_mul]
    have hn' : (n:ℚ) = (p:ℚ)^e*m := by unfold n; push_cast; rfl
    have hnq' : (m:ℚ) ≠ 0 := by positivity
    rw [hn', Nat.mul_comm 3, pow_mul, pow_succ]
    field_simp
    ring
  have ht := val (p:=p) (a:=3*(e+1)) (x:=d)
    ⟨_,(((rn m).mul (rn m)).mul hw).mul (R.inv (two h5)), heq⟩
  have hj : p^(e+1)*m = p*n := by unfold n; rw [pow_succ']; ring
  dsimp only
  rw [hj]
  push_cast at ht
  exact ht
