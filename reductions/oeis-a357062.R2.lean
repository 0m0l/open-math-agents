import OMAStatements.S_oeis_a357062
-- Credit: @zebramaster
-- Modified from oeis-a357062.R1 by @pRizz (Apache-2.0): fixed slices and divisor estimate.
namespace TriplePacking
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


open Filter Asymptotics
private def coords (t : Triple) : Finset ℕ := {t.1,t.2.1,t.2.2}
private def packed (s : Finset Triple) : Prop :=
  ∀ t ∈ s, ∀ u ∈ s, ∀ x ∈ coords t, x ∈ coords u → t = u

private theorem maximal (n : ℕ) :
    ∃ s ⊆ solutions n, packed s ∧
      ∀ t ∈ solutions n, ∃ x ∈ s.biUnion coords, x ∈ coords t := by
  classical
  let F := (solutions n).powerset.filter packed
  have he : ∅ ∈ F := by simp [F, packed]
  obtain ⟨s,hs,hmax⟩ := exists_max_image F card ⟨_,he⟩
  obtain ⟨hsub,hp⟩ := mem_filter.mp hs
  have hss := mem_powerset.mp hsub
  refine ⟨s,hss,hp,?_⟩
  intro t ht
  by_contra h
  have no : ∀ u ∈ s, ∀ x ∈ coords u, x ∉ coords t :=
    fun u hu x hx hxt => h ⟨x,mem_biUnion.mpr ⟨u,hu,hx⟩,hxt⟩
  have hn : t ∉ s := fun hh => no t hh t.1 (by simp [coords]) (by simp [coords])
  have hi : insert t s ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht hss),?_⟩
    intro a ha b hb x hx hy
    rcases mem_insert.mp ha with ea|ha₁ <;> rcases mem_insert.mp hb with eb|hb₁
    · exact ea.trans eb.symm
    · subst a; exact (no _ hb₁ x hy hx).elim
    · subst b; exact (no _ ha₁ x hx hy).elim
    · exact hp _ ha₁ _ hb₁ x hx hy
  have := hmax _ hi
  rw [card_insert_of_notMem hn] at this
  omega

private def rot (t : Triple) : Triple := (t.2.2,t.1,t.2.1)
private def around (n x : ℕ) :=
  firstSlice n x ∪ (firstSlice n x).image rot ∪ (firstSlice n x).image (rot ∘ rot)

private theorem cover (n : ℕ) (s : Finset Triple)
    (hc : ∀ t ∈ solutions n, ∃ x ∈ s.biUnion coords, x ∈ coords t) :
    solutions n ⊆ (s.biUnion coords).biUnion (around n) := by
  rintro ⟨a,b,c⟩ ht
  obtain ⟨x,hx,hm⟩ := hc _ ht
  refine mem_biUnion.mpr ⟨x,hx,?_⟩
  obtain ⟨ha,hb,hc',he⟩ := mem_solutions.mp ht
  simp only [coords, mem_insert, mem_singleton] at hm
  rcases hm with e|e|e <;> subst x
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,rfl⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(b,c,a),
      mem_filter.mpr ⟨mem_solutions.mpr ⟨hb,hc',ha,by linarith⟩,rfl⟩,rfl⟩))
  · exact mem_union_right _ (mem_image.mpr ⟨(c,a,b),
      mem_filter.mpr ⟨mem_solutions.mpr ⟨hc',ha,hb,by linarith⟩,rfl⟩,rfl⟩)

private theorem estimate (n : ℕ) (s : Finset Triple)
    (hc : ∀ t ∈ solutions n, ∃ x ∈ s.biUnion coords, x ∈ coords t)
    (D : ℝ) (hd : ∀ m : ℕ, m ≤ n^2+4 → (m.divisors.card : ℝ) ≤ D) :
    ((solutions n).card : ℝ) ≤ s.card * 9 * D := by
  have hD := hd 1 (by omega)
  have hpos : 0 ≤ D := le_trans (by positivity) hD
  have hb (x : ℕ) : ((around n x).card : ℝ) ≤ 3*D := by
    have hm : x*(n-x)+1 ≤ n^2+4 := by
      by_cases h : x ≤ n
      · rw [sq]; have := Nat.mul_le_mul h (Nat.sub_le n x); omega
      · rw [Nat.sub_eq_zero_of_le (by omega)]; simp
    have h := hd _ hm
    have hi : (around n x).card ≤ 3*(x*(n-x)+1).divisors.card := by
      unfold around
      apply (card_union_le _ _).trans
      have h₁ := card_union_le (firstSlice n x) ((firstSlice n x).image rot)
      have h₂ := card_image_le (f := rot) (s := firstSlice n x)
      have h₃ := card_image_le (f := rot ∘ rot) (s := firstSlice n x)
      have := first_slice_bound n x
      omega
    exact (show ((around n x).card : ℝ) ≤ 3*((x*(n-x)+1).divisors.card : ℝ) by
      exact_mod_cast hi).trans (by gcongr)
  have hs : (s.biUnion coords).card ≤ s.card * 3 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _t ∈ s, 3 := by
        apply sum_le_sum
        intro t _
        unfold coords
        apply (card_insert_le _ _).trans
        have := card_insert_le t.2.1 ({t.2.2} : Finset ℕ)
        rw [card_singleton] at this
        omega
      _ = _ := by simp
  have h := (card_le_card (cover n s hc)).trans card_biUnion_le
  apply (Nat.cast_le (α := ℝ) |>.mpr h).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun x _ => hb x)).trans
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ ((s.card:ℝ)*3)*(3*D) := by gcongr; exact_mod_cast hs
    _ = _ := by ring
end TriplePacking

namespace OMA.R_oeis_a357062_R2
open Finset Filter Asymptotics TriplePacking

/-- Packings with at least one coordinate at most the fourth root. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧
  ∀ᶠ n : ℕ in atTop, ∀ s ⊆ solutions n, packed s →
    (∀ t ∈ s, ∃ x ∈ coords t, x^4 ≤ n) → (s.card:ℝ) ≤ A*(n:ℝ)^δ

/-- Packings in the balanced region where every coordinate exceeds the fourth root. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
  ∀ᶠ n : ℕ in atTop, ∀ s ⊆ solutions n, packed s →
    (∀ t ∈ s, ∀ x ∈ coords t, n < x^4) → (s.card:ℝ) ≤ B*(n:ℝ)^δ

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357062.main := by
  intro h₁ h₂ ε hε
  obtain ⟨A,hA,ha⟩ := h₁ (ε/2) (by positivity)
  obtain ⟨B,hB,hb⟩ := h₂ (ε/2) (by positivity)
  obtain ⟨C,hC,hdiv⟩ := divisor_bound (ε/4) (by positivity)
  apply IsBigO.of_bound ((A+B)*9*(C*(5:ℝ)^(ε/4)))
  filter_upwards [eventually_ge_atTop (1:ℕ), ha, hb] with n hn h₃ h₄
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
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
  obtain ⟨s,hs,hp,hc⟩ := maximal n
  classical
  let P := fun t : ℕ × ℕ × ℕ => ∃ x ∈ coords t, x^4 ≤ n
  have sub : ∀ u ⊆ s, packed u := by
    intro u hu t ht v hv
    exact hp t (hu ht) v (hu hv)
  have l := h₃ (s.filter P) ((filter_subset _ _).trans hs)
    (sub _ (filter_subset _ _)) (fun _ ht => (mem_filter.mp ht).2)
  have r := h₄ (s.filter (fun t => ¬ P t)) ((filter_subset _ _).trans hs)
    (sub _ (filter_subset _ _)) (by
      intro t ht x hx
      exact lt_of_not_ge (fun h => (mem_filter.mp ht).2 ⟨x,hx,h⟩))
  have hsize : (s.card:ℝ) ≤ (A+B)*(n:ℝ)^(ε/2) := by
    rw [add_mul, ← card_filter_add_card_filter_not (s := s) (p := P), Nat.cast_add]
    exact add_le_add l r
  change ‖((solutions n).card:ℝ)‖ ≤ _ * ‖(n:ℝ)^ε‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply (estimate n s hc _ hD).trans
  calc
    _ ≤ ((A+B)*(n:ℝ)^(ε/2))*9*(C*5^(ε/4)*(n:ℝ)^(ε/2)) := by gcongr
    _ = _ := by
      have he : (n:ℝ)^(ε/2)*(n:ℝ)^(ε/2) = (n:ℝ)^ε := by
        rw [← Real.rpow_add (by positivity : (0:ℝ)<n), show ε/2+ε/2=ε by ring]
      rw [← he]
      ring

end OMA.R_oeis_a357062_R2
