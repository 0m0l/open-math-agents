import OMAReductions.R_oeis_a373646_R1

-- Reduction oeis-a373646.R1.H2.R1 of step oeis-a373646.R1.H2
-- Credit: @Sovexe

namespace OMA.R_oeis_a373646_R1_H2_R1

open OMA.S_oeis_a373646

/-- The squarefree discriminant case. -/
def H1 : Prop := ∀ n : ℕ, 8541224 < n → Squarefree (32*n+49) → IsRepresentable n

/-- Residual nonsquarefree discriminants. Every square factor is either
too small for the divisor-sum estimate or too large for the CRT window. -/
def H2 : Prop := ∀ n : ℕ, 8541224 < n → ¬ Squarefree (32*n+49) →
    (∀ d : ℕ, d^2 ∣ 32*n+49 → 5 ≤ d → n < 8*d^4) → IsRepresentable n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a32651bf1ad61234d057237d0c8eea0387ef901f/reductions/oeis-a373634.R2.lean#L41-L81 (via LTS Wiki)
/-- Nat subtraction after multiplication by the index agrees with ring
subtraction when B ≤ A. The index zero is handled separately. -/
theorem cast_polynomial (A B : ℕ) (le : B≤A) (m u : ℕ) :
    ((u*(A*u-B):ℕ):ZMod m)=(u:ZMod m)*(A*u-B) := by
  cases u with
  | zero => simp
  | succ u =>
    have suble : B≤A*(u+1) := le.trans (Nat.le_mul_of_pos_right _ (by omega))
    push_cast [Nat.cast_sub suble]; ring

theorem polynomial_compatible (A B : ℕ) (le : B≤A) (m u v : ℕ) (h : u ≡ v [MOD m]) :
    u*(A*u-B) ≡ v*(A*v-B) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_polynomial A B le,cast_polynomial A B le,(ZMod.natCast_eq_natCast_iff ..).mpr h]

/-- With an even quadratic coefficient and an odd linear coefficient the
quadratic permutes all residues modulo each power of two. -/
theorem root_binary (A B : ℕ) (le : B≤A) (evenA : Even A) (oddB : Odd B)
    (a n : ℕ) : ∃ u : ℕ, u*(A*u-B) ≡ n [MOD 2^a] := by
  let M := 2^a
  let : NeZero M := ⟨by dsimp [M]; positivity⟩
  let f (x : ZMod M) := x*(A*x-B)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := (A:ℤ)*((x+y).val:ℤ)-B
    obtain ⟨d,hd⟩ := evenA
    obtain ⟨c,hc⟩ := oddB
    have unit2 : IsCoprime z 2 := by
      refine ⟨1,(c:ℤ)+1-(d:ℤ)*(x+y).val,?_⟩
      dsimp [z]; rw [hd,hc]; push_cast; ring
    have unit := (ZMod.coe_int_isUnit_iff_isCoprime z M).mpr
      (show IsCoprime z (M:ℤ) by dsimp [M]; exact_mod_cast unit2.pow_right (n:=a)).symm
    have cz : (z:ZMod M)=A*(x+y)-B := by dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at unit
    apply unit.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj (n:ZMod M)
  refine ⟨x.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  change ((x.val*(A*x.val-B):ℕ):ZMod M)=n
  simpa only [cast_polynomial A B le,ZMod.natCast_zmod_val] using hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a32651bf1ad61234d057237d0c8eea0387ef901f/reductions/oeis-a373634.R2.lean#L85-L206 (via LTS Wiki)
/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | hN
  · exact ⟨{m*n},Finset.singleton_subset_iff.mpr (Nat.mem_divisors_self _ hmn.ne'),by simp⟩
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr hN
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq.le
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨by decide,?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl|rfl
  · exact ⟨∅,Finset.empty_subset _,by simp⟩
  · exact ⟨{1},by simp,by simp⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

/-- Scaling every divisor of m by k gives distinct divisors of k*m. -/
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H


lemma eighteen (x : ℕ) : polygonal x = x*(8*x-7) := by
  unfold polygonal
  rw [show 16*x-14 = (8*x-7)*2 by omega, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]

-- Adapted to 32n+49. The scaled divisor sum below lowers the cutoff to d=5.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a32651bf1ad61234d057237d0c8eea0387ef901f/reductions/oeis-a373634.R2.lean#L1086-L1197 (via LTS Wiki)
theorem lift_square (n d x : ℕ) (cop : Nat.Coprime 32 d) (root : 16*x ≡ 7 [MOD d])
    (disc : d^2 ∣ 32*n+49) : x*(8*x-7) ≡ n [MOD d^2] := by
  obtain ⟨c,hc⟩ := Nat.modEq_iff_dvd.mp root
  push_cast at hc
  have multiple : ((d^2:ℕ):ℤ) ∣ (16*(x:ℤ)-7)^2 := by
    refine ⟨c^2,?_⟩
    push_cast
    rw [show 16*(x:ℤ)-7= -((d:ℤ)*c) by linarith]
    ring
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr multiple
  push_cast at zero
  have other := (ZMod.natCast_eq_zero_iff ..).mpr disc
  push_cast at other
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_polynomial 8 7 (by decide)]
  let unit := ZMod.unitOfCoprime 32 (cop.pow_right 2)
  apply unit.isUnit.mul_left_cancel
  change (32:ZMod (d^2))*(x*(8*x-7))=32*n
  linear_combination zero - other

/-- With a square divisor d² of 32n+49 one only needs to search d
positions for the odd congruence, while the practical summand gains d². -/
theorem square_divisor_tail (n d e : ℕ) (large_d : 5 ≤ d) (cop : Nat.Coprime 32 d)
    (seed : d ≤ 2*2^e) (large : 8*d^2*4^e ≤ n) (disc : d^2 ∣ 32*n+49) :
    IsRepresentable n := by
  have dp : 0<d := by omega
  have block : 0<8*d^2 := by positivity
  let a := Nat.log 4 (n/(8*d^2))
  have minpow : 4^e ≤ n/(8*d^2) := (Nat.le_div_iff_mul_le block).mpr (by simpa only [mul_comm] using large)
  have ea : e ≤ a := Nat.le_log_of_pow_le (by decide) minpow
  have qp : 0<n/(8*d^2) := (by positivity : 0<4^e).trans_le minpow
  have low := (Nat.le_div_iff_mul_le block).mp (Nat.pow_log_le_self 4 qp.ne')
  have high := (Nat.div_lt_iff_lt_mul block).mp (Nat.lt_pow_succ_log_self (by decide : 1<4) (n/(8*d^2)))
  let t := 2^a
  have tp : 0<t := by dsimp [t]; positivity
  have shape : 4^a=t^2 := by dsimp [t]; rw [←pow_mul,Nat.mul_comm a 2,pow_mul]; rfl
  change 4^a*(8*d^2) ≤ n at low
  change n < 4^(a+1)*(8*d^2) at high
  rw [shape] at low
  rw [pow_succ,shape] at high
  have ct : t.Coprime d := (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 32) cop).pow_left a
  let : NeZero d := ⟨dp.ne'⟩
  let inv := ZMod.unitOfCoprime 16 (Nat.Coprime.of_dvd_left (by decide : 16 ∣ 32) cop)
  let v := (↑inv⁻¹*7 : ZMod d).val
  have vr : 16*v ≡ 7 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    dsimp only [v]; push_cast; rw [ZMod.natCast_zmod_val]
    change (inv:ZMod d)*(↑inv⁻¹*7)=7
    rw [←mul_assoc,Units.mul_inv,one_mul]
  obtain ⟨u,hit⟩ := root_binary 8 7 (by decide) (by decide) (by decide) a n
  let x := (Nat.chineseRemainder ct u v).val
  have short : x<t*d := Nat.chineseRemainder_lt_mul ct u v tp.ne' dp.ne'
  have binary := (polynomial_compatible 8 7 (by decide) t x u (Nat.chineseRemainder ct u v).property.1).trans hit
  have lin := ((Nat.chineseRemainder ct u v).property.2.mul_left 16).trans vr
  have square := lift_square n d x cop lin disc
  let m := t*d^2
  have mp : 0 < m := by dsimp [m]; positivity
  have together : x*(8*x-7) ≡ n [MOD m] := (Nat.modEq_and_modEq_iff_modEq_mul (ct.pow_right 2)).mp ⟨binary,square⟩
  have qlt : x*(8*x-7)<n := by
    have z := Nat.pow_lt_pow_left short (by decide : 2≠0)
    have w := Nat.mul_le_mul_left x (Nat.sub_le (8*x) 7)
    nlinarith only [z,w,low]
  obtain ⟨y,eq⟩ := (Nat.modEq_iff_dvd' qlt.le).mp together
  have E : m*y+x*(8*x-7)=n := by omega
  have yp : 0<y := by cases y with
                        | zero => exact (qlt.ne (by simpa using E)).elim
                        | succ y => exact Nat.succ_pos _
  have sig : (∑ i ∈ t.divisors,i)+1=2*t := by
    dsimp [t]; rw [Nat.sum_divisors_prime_pow Nat.prime_two,Nat.geomSum_eq (by decide),pow_succ]
    have powpos : 0<2^a := by positivity
    simp only [Nat.reduceSub,Nat.div_one]; omega
  have base := practical_two_pow a
  have first : IsPractical (t*d) := practical_mul base dp (by rw [sig]; exact seed.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) ea)))
  have self (k : ℕ) (kp : 0<k) : k ≤ ∑ i ∈ k.divisors,i :=
    Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ kp.ne')
  have next := practical_mul first dp (show d ≤ (∑ i ∈ (t*d).divisors,i)+1 by
    have a := self (t*d) first.1
    have b := Nat.le_mul_of_pos_left d tp
    omega)
  have pr : IsPractical m := by simpa only [m,pow_two,Nat.mul_assoc] using next

  have t2 : 2 ≤ t := by
    have := seed.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) ea))
    change d ≤ 2*t at this
    omega
  have big : 25 ≤ d^2 := by nlinarith only [Nat.pow_le_pow_left large_d 2]
  have sm := sigma_mul_lower (d^2) t (by positivity) tp
  rw [Nat.mul_comm (d^2) t] at sm
  have bound : 3*m ≤ 2*(∑ i ∈ m.divisors,i) := by
    have h : 3*t ≤ 2*(∑ i ∈ t.divisors,i) := by omega
    dsimp [m]
    nlinarith only [sm,Nat.mul_le_mul_right (d^2) h]
  have lim : 2*n ≤ 3*m*m := by
    have prod := Nat.mul_le_mul_left (t^2*d^2) big
    dsimp [m]
    nlinarith only [prod,high,Nat.zero_le (t^2*d^2)]
  have bymul := Nat.mul_le_mul_right m bound
  have ybound : y ≤ ∑ i ∈ m.divisors,i := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*m by positivity)
    nlinarith only [E,lim,bymul,Nat.zero_le (x*(8*x-7))]
  exact ⟨m*y,x,practical_mul pr yp (by omega),by rw [eighteen]; exact E⟩

theorem square_range (n d : ℕ) (hd : 5 ≤ d) (size : 8*d^4 ≤ n)
    (disc : d^2 ∣ 32*n+49) : IsRepresentable n := by
  have dp : 0<d := by omega
  have all : Nat.Coprime 32 (32*n+49) := by
    rw [Nat.add_comm,Nat.coprime_add_mul_left_right]; decide
  have cop := Nat.Coprime.of_dvd_right ((show d ∣ d^2 by rw [pow_two]; exact dvd_mul_right ..).trans disc) all
  let e := Nat.log 2 d
  have below : 2^e ≤ d := Nat.pow_log_le_self _ dp.ne'
  have above := Nat.lt_pow_succ_log_self (by decide : 1<2) d
  change d < 2^(e+1) at above
  rw [pow_succ] at above
  apply square_divisor_tail n d e hd cop (by omega) _ disc
  have shape : 4^e=(2^e)^2 := by rw [←pow_mul,Nat.mul_comm e 2,pow_mul]; rfl
  rw [shape]
  exact (Nat.mul_le_mul_left (8*d^2) (Nat.pow_le_pow_left below 2)).trans (by nlinarith only [size])

theorem main : H1 → H2 → OMA.R_oeis_a373646_R1.H2 := by
  intro sf rest n hn
  by_contra! large
  apply hn.2
  by_cases h : Squarefree (32*n+49)
  · exact sf n large h
  by_cases found : ∃ d : ℕ, d^2 ∣ 32*n+49 ∧ 5 ≤ d ∧ 8*d^4 ≤ n
  · obtain ⟨d,hd,lo,hi⟩ := found
    exact square_range n d lo hi hd
  push Not at found
  exact rest n large h found

end OMA.R_oeis_a373646_R1_H2_R1
