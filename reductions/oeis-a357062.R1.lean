import OMAStatements.S_oeis_a357062

/-! The fixed-coordinate product used by Conrey and Shah and a second
factorization for fixed gaps bound the near-coordinate contribution.
Only separated modular pairs remain, split by the recovered third coordinate.
-/

namespace GapDivisors

open Finset

private abbrev Triple := ℕ × ℕ × ℕ

private def solutions (n : ℕ) : Finset Triple :=
  ((Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t : Triple =>
    t.1 * t.2.1 * t.2.2 + t.1 + t.2.1 + t.2.2 = n)

theorem mem_solutions {n x y z : ℕ} :
    (x,y,z) ∈ solutions n ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ x*y*z+x+y+z=n := by
  simp only [solutions, mem_filter, mem_product, mem_Icc]
  omega

private def firstSlice (n x : ℕ) : Finset Triple :=
  (solutions n).filter (fun t => t.1 = x)

private def gapSlice (n h : ℕ) : Finset Triple :=
  (solutions n).filter (fun t => t.2.1 = t.1+h)

/-- A fixed first coordinate injects into the divisors of its shifted product. -/
theorem first_slice_bound (n x : ℕ) :
    (firstSlice n x).card ≤ (x*(n-x)+1).divisors.card := by
  apply card_le_card_of_injOn (fun t : Triple => t.1*t.2.1+1)
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨hs, hx⟩ := mem_filter.mp ht
    change a=x at hx
    subst a
    obtain ⟨_,_,_,he⟩ := mem_solutions.mp hs
    have hs : n-x=x*b*c+b+c := by omega
    apply Nat.mem_divisors.mpr
    refine ⟨⟨x*c+1,?_⟩,by positivity⟩
    rw [hs]
    ring
  · rintro ⟨a,b,c⟩ ht ⟨a',b',c'⟩ ht' hh
    obtain ⟨hs, hx⟩ := mem_filter.mp ht
    obtain ⟨hs', hx'⟩ := mem_filter.mp ht'
    change a=x at hx
    change a'=x at hx'
    subst a a'
    obtain ⟨hpos,_,_,he⟩ := mem_solutions.mp hs
    obtain ⟨_,_,_,he'⟩ := mem_solutions.mp hs'
    change x*b+1=x*b'+1 at hh
    have hb : b=b' := Nat.eq_of_mul_eq_mul_left hpos (by omega)
    subst b'
    have hc : (x*b+1)*c=(x*b+1)*c' := by nlinarith only [he,he']
    have hc' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*b+1) hc
    simp [hc']

/-- For a prescribed oriented gap, each divisor determines at most one triple. -/
theorem gap_slice_bound (n h : ℕ) :
    (gapSlice n h).card ≤ (n^2+4-h^2).divisors.card := by
  apply card_le_card_of_injOn (fun t : Triple => t.1*t.2.1+1)
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨hs, hy⟩ := mem_filter.mp ht
    obtain ⟨_,_,_,he⟩ := mem_solutions.mp hs
    change y=x+h at hy
    let d := x*y+1
    let s := x+y
    have hns : n=d*z+s := by dsimp [d,s]; nlinarith only [he]
    have key : n^2+4=h^2+d*(d*z^2+2*s*z+4) := by rw [hns]; dsimp [d,s]; rw [hy]; ring
    have hexact : n^2+4-h^2=d*(d*z^2+2*s*z+4) := by omega
    apply Nat.mem_divisors.mpr
    refine ⟨⟨d*z^2+2*s*z+4,hexact⟩,?_⟩
    rw [hexact]
    dsimp [d]
    positivity
  · rintro ⟨x,y,z⟩ ht ⟨x',y',z'⟩ ht' hh
    obtain ⟨hs, hy⟩ := mem_filter.mp ht
    obtain ⟨hs', hy'⟩ := mem_filter.mp ht'
    change y=x+h at hy
    change y'=x'+h at hy'
    obtain ⟨_,_,_,he⟩ := mem_solutions.mp hs
    obtain ⟨_,_,_,he'⟩ := mem_solutions.mp hs'
    change x*y+1=x'*y'+1 at hh
    subst y y'
    have strict : StrictMono (fun t : ℕ => t*(t+h)+1) := by
      intro a b hab
      apply Nat.add_lt_add_right
      exact (Nat.mul_le_mul_left a (show a+h ≤ b+h by omega)).trans_lt
        (Nat.mul_lt_mul_of_pos_right hab (by omega))
    have hx : x=x' := strict.injective hh
    subst x'
    have hz : (x*(x+h)+1)*z=(x*(x+h)+1)*z' := by nlinarith only [he,he']
    have hz' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*(x+h)+1) hz
    simp [hz']


end GapDivisors

namespace GapDivisors

open Finset Real

private theorem exponent_succ_le_pow_two (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private theorem uniform_factor {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (k:ℝ)+1 ≤ (1+1/(δ*log 2)) * ((p:ℝ)^k)^δ := by
  let c := δ*log 2
  have hc : 0 < c := mul_pos hδ (log_pos (by norm_num))
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpk : (0:ℝ) < p := by linarith
  have hl := log_le_log (by norm_num : 0 < (2:ℝ)) hp'
  have hprod : c*(k:ℝ) ≤ log (p:ℝ)*((k:ℝ)*δ) := by
    calc
      c*(k:ℝ) = log 2*((k:ℝ)*δ) := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  have hexp : 1+c*(k:ℝ) ≤ ((p:ℝ)^k)^δ := by
    rw [← rpow_natCast, ← rpow_mul hpk.le, rpow_def_of_pos hpk]
    exact (add_one_le_exp (c*(k:ℝ))).trans' (by linarith) |>.trans (exp_le_exp.mpr hprod)
  have hpoly : (k:ℝ)+1 ≤ (1+1/c)*(1+c*(k:ℝ)) := by
    calc
      (k:ℝ)+1 ≤ 1+(k:ℝ)+1/c+c*(k:ℝ) := by
        have h1 : 0 ≤ 1/c := by positivity
        have h2 : 0 ≤ c*(k:ℝ) := by positivity
        linarith
      _ = _ := by field_simp; ring
  exact hpoly.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

private theorem large_factor {δ : ℝ} (hδ : 0 < δ) {p B : ℕ}
    (hB : (2:ℝ)^(1/δ) ≤ B) (hp : B ≤ p) (k : ℕ) :
    (k:ℝ)+1 ≤ ((p:ℝ)^k)^δ := by
  have hp' : (B:ℝ) ≤ p := by exact_mod_cast hp
  have h₂ : (2:ℝ) ≤ (p:ℝ)^δ := by
    have h := rpow_le_rpow (by positivity) (hB.trans hp') hδ.le
    rw [← rpow_mul (by norm_num : 0 ≤ (2:ℝ)), one_div, inv_mul_cancel₀ hδ.ne', rpow_one] at h
    exact h
  calc
    (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast exponent_succ_le_pow_two k
    _ ≤ ((p:ℝ)^δ)^k := pow_le_pow_left₀ (by norm_num) h₂ k
    _ = ((p:ℝ)^k)^δ := by
      rw [← rpow_natCast _ k, ← rpow_mul (by positivity : 0 ≤ (p:ℝ)),
        mul_comm δ, rpow_mul (by positivity : 0 ≤ (p:ℝ)), rpow_natCast]

private theorem prod_rpow {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ s, 0 ≤ f p) (δ : ℝ) :
    (∏ p ∈ s, f p ^ δ) = (∏ p ∈ s, f p)^δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_rpow (hf a (mem_insert_self ..))
      (prod_nonneg fun p hp => hf p (mem_insert_of_mem hp)),
      ih (fun p hp => hf p (mem_insert_of_mem hp))]

/-- A uniform subpolynomial bound for the ordinary divisor count. -/
theorem divisor_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card:ℝ) ≤ C*(n:ℝ)^δ := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((2:ℝ)^(1/δ))
  let C := 1+1/(δ*log 2)
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C^B,pow_pos (by linarith) _,?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hδ.ne']
  let S := n.primeFactors
  let weight := fun p : ℕ => if p<B then C else 1
  let f := fun p : ℕ => (p:ℝ)^(n.factorization p)
  have hw : ∀ p : ℕ, 0 ≤ weight p := by
    intro p
    dsimp [weight]
    split <;> linarith
  have hf : ∀ p : ℕ, 0 ≤ f p := by intro p; exact pow_nonneg (by positivity) _
  have hfactor : ∀ p ∈ S, (n.factorization p:ℝ)+1 ≤ weight p * (f p)^δ := by
    intro p hp
    by_cases hpB : p < B
    · simpa [weight,f,C,hpB] using
        uniform_factor hδ (Nat.prime_of_mem_primeFactors hp).two_le (n.factorization p)
    · simpa [weight,f,hpB] using large_factor hδ hB.le (Nat.le_of_not_lt hpB) (n.factorization p)
  have hweights : (∏ p ∈ S, weight p) ≤ C^B := by
    have hcut : (S.filter (fun p => p<B)).card ≤ B := by
      have sub : S.filter (fun p => p<B) ⊆ range B :=
        fun p hp => mem_range.mpr (mem_filter.mp hp).2
      simpa using card_le_card sub
    calc
      (∏ p ∈ S, weight p) = C^((S.filter (fun p => p<B)).card) := by
        classical
        unfold weight
        rw [← prod_filter]
        simp
      _ ≤ C^B := pow_le_pow_right₀ hc hcut
  have hprod : (∏ p ∈ S, f p) = (n:ℝ) := by
    have fact := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at fact
    dsimp [S,f]
    exact_mod_cast fact
  calc
    (n.divisors.card:ℝ) = ∏ p ∈ S, ((n.factorization p:ℝ)+1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ S, weight p * (f p)^δ :=
      prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ S, weight p) * (n:ℝ)^δ := by
      rw [prod_mul_distrib, prod_rpow (fun p _ => hf p), hprod]
    _ ≤ C^B * (n:ℝ)^δ := mul_le_mul_of_nonneg_right hweights (by positivity)


end GapDivisors

namespace GapDivisors

open Finset Filter Asymptotics

private def orbit (t : Triple) : Finset Triple :=
  [(t.1,t.2.1,t.2.2), (t.1,t.2.2,t.2.1), (t.2.1,t.1,t.2.2),
    (t.2.1,t.2.2,t.1), (t.2.2,t.1,t.2.1), (t.2.2,t.2.1,t.1)].toFinset

private theorem orbit_cap (t : Triple) : (orbit t).card ≤ 6 :=
  List.toFinset_card_le _

private def sorted (n : ℕ) : Finset Triple :=
  (solutions n).filter (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2)

theorem ordered_le (n : ℕ) : (solutions n).card ≤ 6*(sorted n).card := by
  have hIncl : solutions n ⊆ (sorted n).biUnion orbit := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨hx,hy,hz,he⟩ := mem_solutions.mp ht
    have pack {a b c : ℕ} (hpos : 0<a ∧ 0<b ∧ 0<c)
        (hord : a≤b ∧ b≤c) (heq : a*b*c+a+b+c=n)
        (ho : (x,y,z) ∈ orbit (a,b,c)) :
        (x,y,z) ∈ (sorted n).biUnion orbit :=
      mem_biUnion.mpr ⟨(a,b,c),mem_filter.mpr ⟨mem_solutions.mpr
        ⟨hpos.1,hpos.2.1,hpos.2.2,heq⟩,hord⟩,ho⟩
    by_cases hxy : x≤y
    · by_cases hyz : y≤z
      · exact pack ⟨hx,hy,hz⟩ ⟨hxy,hyz⟩ he (by simp [orbit])
      by_cases hxz : x≤z
      · exact pack ⟨hx,hz,hy⟩ ⟨hxz,by omega⟩ (by nlinarith only [he]) (by simp [orbit])
      · exact pack ⟨hz,hx,hy⟩ ⟨by omega,hxy⟩ (by nlinarith only [he]) (by simp [orbit])
    by_cases hxz : x≤z
    · exact pack ⟨hy,hx,hz⟩ ⟨by omega,hxz⟩ (by nlinarith only [he]) (by simp [orbit])
    by_cases hyz : y≤z
    · exact pack ⟨hy,hz,hx⟩ ⟨hyz,by omega⟩ (by nlinarith only [he]) (by simp [orbit])
    · exact pack ⟨hz,hy,hx⟩ ⟨by omega,by omega⟩ (by nlinarith only [he]) (by simp [orbit])
  have hcard := card_biUnion_le_card_mul (sorted n) orbit 6 (fun t _ => orbit_cap t)
  rw [mul_comm] at hcard
  exact (card_le_card hIncl).trans hcard

private def near (n T : ℕ) : Finset Triple :=
  (sorted n).filter (fun t => t.1 ≤ T ∨ t.2.1-t.1 ≤ T ∨ t.2.2-t.2.1 ≤ T)

private def nextFamily (n h : ℕ) : Finset Triple :=
  (firstSlice n h ∪ gapSlice n h) ∪
    (gapSlice n h).image (fun t => (t.2.2,t.1,t.2.1))

/-- Three fibers per height cover all sorted triples near a coordinate boundary. -/
theorem near_cast_bound {n T : ℕ} {D : ℝ}
    (hD : ∀ m : ℕ, m ≤ n^2+4 → (m.divisors.card : ℝ) ≤ D) :
    ((near n T).card : ℝ) ≤ (T+1)* (3*D) := by
  have hIncl : near n T ⊆ (range (T+1)).biUnion (nextFamily n) := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨hs,hcond⟩ := mem_filter.mp ht
    obtain ⟨hS,hord⟩ := mem_filter.mp hs
    change x≤T ∨ y-x≤T ∨ z-y≤T at hcond
    change x≤y ∧ y≤z at hord
    rcases hcond with hx | hy | hz
    · exact mem_biUnion.mpr ⟨x,mem_range.mpr (by omega),
        mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hS,rfl⟩))⟩
    · exact mem_biUnion.mpr ⟨y-x,mem_range.mpr (by omega),
        mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hS,by change y=x+(y-x); omega⟩))⟩
    · obtain ⟨hx,hy,hz',he⟩ := mem_solutions.mp hS
      refine mem_biUnion.mpr ⟨z-y,mem_range.mpr (by omega),mem_union_right _ ?_⟩
      apply mem_image.mpr
      refine ⟨(y,z,x),mem_filter.mpr ⟨mem_solutions.mpr ⟨hy,hz',hx,?_⟩,?_⟩,rfl⟩
      · nlinarith only [he]
      · change z=y+(z-y)
        omega
  have hEach (h : ℕ) : ((nextFamily n h).card:ℝ) ≤ 3*D := by
    have hfirst : ((firstSlice n h).card:ℝ) ≤ D := by
      have hc : ((firstSlice n h).card:ℝ) ≤ ((h*(n-h)+1).divisors.card:ℝ) := by
        exact_mod_cast first_slice_bound n h
      apply hc.trans (hD _ ?_)
      by_cases hle : h≤n
      · have hmul := Nat.mul_le_mul hle (Nat.sub_le n h)
        rw [pow_two]
        omega
      · have hz : n-h=0 := by omega
        simp [hz]
    have hgap : ((gapSlice n h).card:ℝ) ≤ D :=
      (by exact_mod_cast gap_slice_bound n h : ((gapSlice n h).card:ℝ) ≤ _).trans
        (hD _ (Nat.sub_le ..))
    have hcard : (nextFamily n h).card ≤ (firstSlice n h).card+2*(gapSlice n h).card := by
      unfold nextFamily
      have h1 := card_union_le (firstSlice n h) (gapSlice n h)
      have h2 := card_union_le (firstSlice n h ∪ gapSlice n h)
        ((gapSlice n h).image (fun t => (t.2.2,t.1,t.2.1)))
      have h3 := card_image_le (s := gapSlice n h) (f := fun t => (t.2.2,t.1,t.2.1))
      omega
    have hc : ((nextFamily n h).card:ℝ) ≤ ((firstSlice n h).card:ℝ)+2*((gapSlice n h).card:ℝ) := by
      exact_mod_cast hcard
    linarith
  have hCard := (card_le_card hIncl).trans (card_biUnion_le (s := range (T+1)) (t := nextFamily n))
  have hCard' : ((near n T).card:ℝ) ≤ ∑ h ∈ range (T+1), ((nextFamily n h).card:ℝ) := by
    exact_mod_cast hCard
  apply hCard'.trans
  simpa using (sum_le_sum fun h (_ : h ∈ range (T+1)) => hEach h)

/-- Small coordinates and small pair gaps contribute at most the desired order. -/
theorem near_bigO (ε : ℝ) (hε : 0 < ε) :
    (fun n : ℕ => ((near n ⌊(n:ℝ)^(ε/2)⌋₊).card:ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ)^ε) := by
  obtain ⟨C,hC,hdiv⟩ := divisor_bound (ε/4) (by positivity)
  apply IsBigO.of_bound (6*C*(5:ℝ)^(ε/4))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1:ℝ) ≤ (n:ℝ)^(ε/2) := Real.one_le_rpow hn' (by positivity)
  have hD (m : ℕ) (hm : m≤n^2+4) :
      (m.divisors.card:ℝ) ≤ C*(5:ℝ)^(ε/4)*(n:ℝ)^(ε/2) := by
    have hm' : (m:ℝ)≤(n:ℝ)^2+4 := by exact_mod_cast hm
    have hm5 : (m:ℝ)≤5*(n:ℝ)^2 := by nlinarith only [hm', hn', sq_nonneg ((n:ℝ)-1)]
    apply (hdiv m).trans
    calc
      C*(m:ℝ)^(ε/4) ≤ C*(5*(n:ℝ)^2)^(ε/4) := by gcongr
      _ = _ := by
        have he : (2:ℝ)*(ε/4)=ε/2 := by ring
        rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        push_cast
        rw [he]
  have hfloor₀ : ((⌊(n:ℝ)^(ε/2)⌋₊ : ℕ):ℝ) ≤ (n:ℝ)^(ε/2) :=
    Nat.floor_le (by positivity)
  have hfloor : ((⌊(n:ℝ)^(ε/2)⌋₊ : ℕ):ℝ)+1 ≤ 2*(n:ℝ)^(ε/2) := by
    linarith
  have hnear := near_cast_bound (T := ⌊(n:ℝ)^(ε/2)⌋₊) hD
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply hnear.trans
  calc
    _ ≤ (2*(n:ℝ)^(ε/2))*(3*(C*(5:ℝ)^(ε/4)*(n:ℝ)^(ε/2))) :=
      mul_le_mul_of_nonneg_right hfloor (by positivity)
    _ = _ := by
      have hp : (n:ℝ)^ε = (n:ℝ)^(ε/2) * (n:ℝ)^(ε/2) := by
        rw [← Real.rpow_add (by positivity : (0:ℝ)<n), show ε/2+ε/2=ε by ring]
      rw [hp]
      ring


end GapDivisors

namespace GapDivisors

open Finset

/-- Shifted division reconstructs the third coordinate from the first two. -/
private def pairs (n T : ℕ) (side : Bool) : Finset (ℕ × ℕ) :=
  ((Icc 1 n ×ˢ Icc 1 n).filter fun p =>
    let d := p.1*p.2+1
    let z := n/d
    T<p.1 ∧ p.1+T<p.2 ∧ p.2+T<z ∧ n%d=p.1+p.2 ∧ decide (z^2 ≤ n) = side)

private def far (n T : ℕ) (side : Bool) : Finset Triple :=
  (sorted n).filter fun t =>
    T<t.1 ∧ t.1+T<t.2.1 ∧ t.2.1+T<t.2.2 ∧ decide (t.2.2^2 ≤ n) = side

private theorem recover_quotient {n x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (he : x*y*z+x+y+z=n) :
    n/(x*y+1)=z ∧ n%(x*y+1)=x+y := by
  have hlt : x+y < x*y+1 := by
    obtain ⟨a,ha⟩ : ∃ a, x=a+2 := ⟨x-2,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, y=b+2 := ⟨y-2,by omega⟩
    rw [ha,hb]
    nlinarith
  have hn : n=(x*y+1)*z+(x+y) := by nlinarith only [he]
  rw [hn, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl,rfl⟩

private theorem far_le_pairs {n T : ℕ} (hT : 1 ≤ T) (side : Bool) :
    (far n T side).card ≤ (pairs n T side).card := by
  apply card_le_card_of_injOn (fun t : Triple => (t.1,t.2.1))
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨hs,hd⟩ := mem_filter.mp ht
    obtain ⟨hS,_⟩ := mem_filter.mp hs
    obtain ⟨hx,hy,_,he⟩ := mem_solutions.mp hS
    change T<x ∧ x+T<y ∧ y+T<z ∧ decide (z^2≤n)=side at hd
    have hv := recover_quotient (by omega) (by omega) he
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hx,by change x≤n; omega⟩,mem_Icc.mpr ⟨hy,by change y≤n; omega⟩⟩,?_⟩
    change T<x ∧ x+T<y ∧ y+T<n/(x*y+1) ∧ n%(x*y+1)=x+y ∧
      decide ((n/(x*y+1))^2≤n)=side
    exact ⟨hd.1,hd.2.1,hv.1.symm ▸ hd.2.2.1,hv.2,hv.1.symm ▸ hd.2.2.2⟩
  · rintro ⟨x,y,z⟩ ht ⟨x',y',z'⟩ ht' hh
    have hx : x=x' := congrArg Prod.fst hh
    have hy : y=y' := congrArg Prod.snd hh
    subst x' y'
    obtain ⟨hs, _⟩ := mem_filter.mp ht
    obtain ⟨hs', _⟩ := mem_filter.mp ht'
    obtain ⟨_,_,_,he⟩ := mem_solutions.mp (mem_filter.mp hs).1
    obtain ⟨_,_,_,he'⟩ := mem_solutions.mp (mem_filter.mp hs').1
    have hm : (x*y+1)*z=(x*y+1)*z' := by nlinarith only [he,he']
    have hz := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x*y+1) hm
    simp [hz]

private theorem pairs_le_far {n T : ℕ} (side : Bool) :
    (pairs n T side).card ≤ (far n T side).card := by
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1,p.2,n/(p.1*p.2+1)))
  · rintro ⟨x,y⟩ hp
    have hh := (mem_filter.mp hp).2
    let z := n/(x*y+1)
    change T<x ∧ x+T<y ∧ y+T<z ∧ n%(x*y+1)=x+y ∧ decide (z^2≤n)=side at hh
    have hz := Nat.mod_add_div n (x*y+1)
    rw [hh.2.2.2.1] at hz
    have he : x*y*z+x+y+z=n := by
      change x+y+(x*y+1)*z=n at hz
      nlinarith only [hz]
    have ht : (x,y,z) ∈ solutions n :=
      mem_solutions.mpr ⟨by omega,by omega,by omega,he⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht,?_⟩,?_⟩
    · change x≤y ∧ y≤z
      omega
    · exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ h
    exact Prod.ext (congrArg (fun t : Triple => t.1) h) (congrArg (fun t : Triple => t.2.1) h)

/-- A separated sorted triple corresponds bijectively to a modular pair. -/
theorem far_card {n T : ℕ} (hT : 1 ≤ T) (side : Bool) :
    (far n T side).card = (pairs n T side).card :=
  le_antisymm (far_le_pairs hT side) (pairs_le_far side)

theorem sorted_partition_bound (n T : ℕ) (hT : 1 ≤ T) :
    (sorted n).card ≤ (near n T).card+(pairs n T true).card+(pairs n T false).card := by
  have hsub : sorted n ⊆ (near n T ∪ far n T true) ∪ far n T false := by
    rintro ⟨x,y,z⟩ ht
    have horder := (mem_filter.mp ht).2
    change x≤y ∧ y≤z at horder
    by_cases hc : x≤T ∨ y-x≤T ∨ z-y≤T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,hc⟩))
    have hdis : T<x ∧ x+T<y ∧ y+T<z := by omega
    by_cases hz : z^2≤n
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨ht,⟨hdis.1,hdis.2.1,hdis.2.2,by simp [hz]⟩⟩))
    · exact mem_union_right _
        (mem_filter.mpr ⟨ht,⟨hdis.1,hdis.2.1,hdis.2.2,by simp [hz]⟩⟩)
  have h := card_le_card hsub
  have h₁ := card_union_le (near n T) (far n T true)
  have h₂ := card_union_le (near n T ∪ far n T true) (far n T false)
  have h₃ := far_le_pairs (n := n) hT true
  have h₄ := far_le_pairs (n := n) hT false
  omega


end GapDivisors

namespace OMA.R_oeis_a357062_R1

open Filter Asymptotics GapDivisors

/-- Separated modular pairs whose reconstructed third coordinate is at most sqrt n. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε →
  (fun n : ℕ => ((pairs n ⌊(n:ℝ)^(ε/2)⌋₊ true).card:ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ)^ε)

/-- Separated modular pairs whose reconstructed third coordinate exceeds sqrt n. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε →
  (fun n : ℕ => ((pairs n ⌊(n:ℝ)^(ε/2)⌋₊ false).card:ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ)^ε)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357062.main := by
  intro h₁ h₂ ε hε
  have h := (((near_bigO ε hε).add (h₁ ε hε)).add (h₂ ε hε)).const_mul_left 6
  apply (IsBigO.of_bound 1 ?_).trans h
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let T := ⌊(n:ℝ)^(ε/2)⌋₊
  have hT : 1 ≤ T := by
    apply Nat.le_floor
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    simpa using Real.one_le_rpow hnR (show 0 ≤ ε/2 by positivity)
  have hbound : (solutions n).card ≤
      6*((near n T).card+(pairs n T true).card+(pairs n T false).card) :=
    (ordered_le n).trans (Nat.mul_le_mul_left 6 (sorted_partition_bound n T hT))
  change ‖((solutions n).card:ℝ)‖ ≤ 1 * ‖(6:ℝ) *
    (((near n T).card:ℝ)+((pairs n T true).card:ℝ)+((pairs n T false).card:ℝ))‖
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hbound


end OMA.R_oeis_a357062_R1
