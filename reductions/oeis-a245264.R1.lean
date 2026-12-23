import OMAStatements.S_oeis_a245264

/-!
# Directed growth of Gaussian rationals

The graph starts at zero, with moves given by translation by one, multiplication
by i, and inversion at nonzero points. Each generation is finite and nonempty.
Two consecutive inversions cancel, giving a second-order cardinality bound.
Translation and reciprocal-after-translation on positive reals form disjoint
branches with respective costs one and two, giving a Fibonacci lower bound.
Any ratio limit lies between the golden ratio and one plus the square root of
three. The remaining strict lower threshold has an integer block criterion.

Credit: @jh005479-sudo. Registry statement: @max-otc. Earlier exact generation
counts through generation seventeen were computed by @nijv.
-/

namespace ParallelA245264

open OMA.S_oeis_a245264 Set Filter
open scoped Topology

theorem gaussian_generation_facts :
    let ball (n : ℕ) := (state n).2
    let count (n : ℕ) := (gen n).ncard
    let ratio (n : ℕ) : ℝ := (count (n+1):ℝ)/count n
    (∀ n : ℕ, (gen n).Finite ∧ 0 < count n) ∧
    (∀ n : ℕ, count (n+2) ≤ 2*count (n+1)+2*count n) ∧
    (∀ n : ℕ, Nat.fib (n+1) ≤ (ball (n+1)).ncard) ∧
    (∀ L : ℝ, Tendsto ratio atTop (𝓝 L) → Real.goldenRatio ≤ L ∧
    L^2 ≤ 2*L+2 ∧ L ≤ 1+Real.sqrt 3 ∧ L < 3) ∧
    (∀ L : ℝ, Tendsto ratio atTop (𝓝 L) → ∀ m : ℕ,
    Tendsto (fun n => (count (n+m):ℝ)/count n) atTop (𝓝 (L^m))) ∧
    ((type_of% @OMA.S_oeis_a245264.main) ↔ CauchySeq ratio ∧ ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ, ∀ n, N ≤ n → (2^m+1)*count n ≤ count (n+m)) := by
  intro ball count ratio
  let child (x y : ℂ) : Prop := y=x+1 ∨ y=Complex.I*x ∨ (x≠0 ∧ y=x⁻¹)

  have specs (n : ℕ) :
      (∀ y, y ∈ gen (n+1) ↔ (∃ x ∈ gen n, child x y) ∧ y ∉ ball n) ∧
      (∀ y, y ∈ ball (n+1) ↔ y ∈ ball n ∨ ∃ x ∈ gen n, child x y) := by
    refine ⟨fun _ => Iff.rfl,?_⟩
    intro y
    change (y ∈ ball n ∨ (∃ x ∈ gen n, child x y) ∧ y ∉ ball n) ↔ _
    by_cases hz : y ∈ ball n <;> simp [hz]

  have gen_ball (n : ℕ) : gen n ⊆ ball n := by
    cases n with
    | zero => exact fun _ h => h
    | succ n =>
      intro y h
      exact ((specs n).2 y).mpr (Or.inr (((specs n).1 y).mp h).1)

  have ball_mono : Monotone ball := monotone_nat_of_le_succ fun n y hy => ((specs n).2 y).mpr (Or.inl hy)

  have ball_child {x y : ℂ} (n : ℕ) (hx : x ∈ ball n) (hy : child x y) : y ∈ ball (n+1) := by
    induction n with
    | zero => exact ((specs 0).2 _).mpr (Or.inr ⟨x,hx,hy⟩)
    | succ n ih =>
      rcases ((specs n).2 _).mp hx with old | recent
      · exact ball_mono (Nat.le_succ _) (ih old)
      · by_cases h : x ∈ ball n
        · exact ball_mono (Nat.le_succ _) (ih h)
        · exact ((specs (n+1)).2 _).mpr (Or.inr ⟨x,((specs n).1 _).mpr ⟨recent,h⟩,hy⟩)

  have finite_gen (n : ℕ) : (gen n).Finite := by
    induction n with
    | zero => exact finite_singleton 0
    | succ n ih =>
      apply ((ih.image (fun x : ℂ => x+1)).union ((ih.image (fun x => Complex.I*x)).union
        (ih.image (fun x => x⁻¹)))).subset
      intro y hy
      obtain ⟨x,hx,hm⟩ := (((specs n).1 _).mp hy).1
      rcases hm with rfl | rfl | ⟨_,rfl⟩
      · exact Or.inl ⟨_,hx,rfl⟩
      · exact Or.inr (Or.inl ⟨_,hx,rfl⟩)
      · exact Or.inr (Or.inr ⟨_,hx,rfl⟩)

  have ball_layers (n : ℕ) : ball (n+1) = ball n ∪ gen (n+1) := by
    ext y
    rw [(specs n).2]
    change _ ↔ y ∈ ball n ∨ y ∈ gen (n+1)
    rw [(specs n).1]
    by_cases hz : y ∈ ball n <;> simp [hz]

  have finite_ball (n : ℕ) : (ball n).Finite := by
    induction n with
    | zero => exact finite_singleton 0
    | succ n ih => rw [ball_layers]; exact ih.union (finite_gen _)

  have nat_mem_ball (n : ℕ) : (n:ℂ) ∈ ball n := by
    induction n with
    | zero => change ((0:ℕ):ℂ) ∈ ({0}:Set ℂ); simp
    | succ n ih => exact ball_child n ih (Or.inl (by push_cast;ring))

  have count_pos (n : ℕ) : 0 < count n := by
    apply (Set.ncard_pos (finite_gen n)).mpr
    by_contra! empty
    have stable (k : ℕ) : gen (n+k) = ∅ ∧ ball (n+k) = ball n := by
      induction k with
      | zero => simpa using empty
      | succ k ih =>
        have en : gen (n+k+1) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨x,hx,_⟩ := (((specs (n+k)).1 _).mp hy).1
          simp [ih.1] at hx
        refine ⟨en,?_⟩
        change ball (n+k+1) = ball n
        rw [ball_layers,ih.2,en,Set.union_empty]
    have inc : Set.range (fun k : ℕ => (k:ℂ)) ⊆ ball n := by
      rintro _ ⟨k,rfl⟩
      have h := ball_mono (Nat.le_add_left k n) (nat_mem_ball k)
      rwa [(stable k).2] at h
    exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))) ((finite_ball _).subset inc)

  have two_step (n : ℕ) : count (n+2) ≤ 2*count (n+1) + 2*count n := by
    let T := fun x : ℂ => x+1
    let U := fun x : ℂ => Complex.I*x
    let V := fun x : ℂ => x⁻¹
    let a := T '' gen (n+1)
    let b := U '' gen (n+1)
    let c := (V ∘ T) '' gen n
    let d := (V ∘ U) '' gen n
    have covering : gen (n+2) ⊆ (a ∪ b) ∪ (c ∪ d) := by
      intro y hy
      obtain ⟨⟨x,hx,op⟩,new⟩ := ((specs (n+1)).1 _).mp hy
      rcases op with rfl | rfl | ⟨_,rfl⟩
      · exact Or.inl (Or.inl ⟨_,hx,rfl⟩)
      · exact Or.inl (Or.inr ⟨_,hx,rfl⟩)
      obtain ⟨z,hz,op⟩ := (((specs n).1 _).mp hx).1
      rcases op with rfl | rfl | ⟨_,rfl⟩
      · exact Or.inr (Or.inl ⟨_,hz,rfl⟩)
      · exact Or.inr (Or.inr ⟨_,hz,rfl⟩)
      · exact False.elim (new (by simpa using ball_mono (Nat.le_succ _) (gen_ball n hz)))
    have fin := (((finite_gen (n+1)).image T).union ((finite_gen (n+1)).image U)).union
      (((finite_gen n).image (V ∘ T)).union ((finite_gen n).image (V ∘ U)))
    have h := Set.ncard_le_ncard covering fin
    have ha : a.ncard ≤ count (n+1) := Set.ncard_image_le (finite_gen _)
    have hb : b.ncard ≤ count (n+1) := Set.ncard_image_le (finite_gen _)
    have hc : c.ncard ≤ count n := Set.ncard_image_le (finite_gen _)
    have hd : d.ncard ≤ count n := Set.ncard_image_le (finite_gen _)
    change count (n+2) ≤ _ at h
    have h₁ := Set.ncard_union_le (a ∪ b) (c ∪ d)
    have h₂ := Set.ncard_union_le a b
    have h₃ := Set.ncard_union_le c d
    omega

  have ratio_upper {L : ℝ} (h : Tendsto ratio atTop (𝓝 L)) :
      L^2 ≤ 2*L+2 ∧ L ≤ 1 + Real.sqrt 3 ∧ L < 3 := by
    have point (n : ℕ) : ratio (n+1)*ratio n ≤ 2*ratio n+2 := by
      have hc : (0:ℝ) < count n := by exact_mod_cast count_pos n
      have hd : (0:ℝ) < count (n+1) := by exact_mod_cast count_pos (n+1)
      unfold ratio
      field_simp [hc.ne',hd.ne']
      nlinarith [show (count (n+2):ℝ) ≤ 2*count (n+1)+2*count n by exact_mod_cast two_step n]
    have l := ((tendsto_add_atTop_iff_nat 1).mpr h).mul h
    have r : Tendsto (fun n => 2*ratio n+2) atTop (𝓝 (2*L+2)) := (h.const_mul 2).add_const 2
    have poly : L^2 ≤ 2*L+2 := by simpa [pow_two] using le_of_tendsto_of_tendsto' l r point
    refine ⟨poly,?_,?_⟩
    · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
    · by_contra! hb
      nlinarith [mul_nonneg (by linarith : 0 ≤ L-3) (by linarith : 0 ≤ L+1)]

  let layer (n : ℕ) : Set ℝ :=
    (Nat.rec (motive := fun _ => Set ℝ × Set ℝ) ({1},{2}) (fun _ z =>
      (z.2, (fun x => x+1) '' z.2 ∪ (fun x => (x+1)⁻¹) '' z.1)) n).1

  have layer_props (n : ℕ) : (layer n).Finite ∧ (∀ x ∈ layer n, 0 < x) ∧
      (∀ x ∈ layer n, (x:ℂ) ∈ ball (n+1)) ∧ (layer n).ncard = Nat.fib (n+1) := by
    induction n using Nat.twoStepInduction with
    | zero =>
      refine ⟨finite_singleton _,?_,?_,by simp [layer]⟩
      · intro x hx; have : x=1 := hx; positivity
      · intro x hx; have h : x=1 := hx
        simpa [h] using nat_mem_ball 1
    | one =>
      refine ⟨finite_singleton _,?_,?_,by simp [layer]⟩
      · intro x hx; have : x=2 := hx; positivity
      · intro x hx; have h : x=2 := hx
        simpa [h] using nat_mem_ball 2
    | more n a b =>
      let T := fun x : ℝ => x+1
      let S := fun x : ℝ => (x+1)⁻¹
      change ((T '' layer (n+1)) ∪ (S '' layer n)).Finite ∧ _
      refine ⟨(b.1.image T).union (a.1.image S),?_,?_,?_⟩
      · intro x hx
        rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
        · linarith [b.2.1 y hy]
        · exact inv_pos.mpr (by linarith [a.2.1 y hy])
      · intro x hx
        rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
        · apply ball_child (n+2) (b.2.2.1 y hy)
          exact Or.inl (by push_cast;ring)
        · have hy1 : (0:ℝ) < y+1 := by linarith [a.2.1 y hy]
          have step : ((y:ℂ)+1) ∈ ball (n+2) :=
            ball_child (n+1) (a.2.2.1 y hy) (Or.inl rfl)
          apply ball_child (n+2) step
          refine Or.inr (Or.inr ⟨?_,?_⟩)
          · exact_mod_cast hy1.ne'
          · push_cast
            rfl
      · change (T '' layer (n+1) ∪ S '' layer n).ncard = _
        have dis : Disjoint (T '' layer (n+1)) (S '' layer n) := by
          apply Set.disjoint_left.mpr
          rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
          have f : 1 < x+1 := by linarith [b.2.1 x hx]
          have g : (y+1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [a.2.1 y hy])
          change (y+1)⁻¹=x+1 at h
          linarith
        have it : Function.Injective T := fun x y h => by unfold T at h; linarith
        have is : Function.Injective S := fun x y h => by
          change (x+1)⁻¹=(y+1)⁻¹ at h
          have := inv_injective h
          linarith
        rw [Set.ncard_union_eq dis (b.1.image T) (a.1.image S),it.injOn.ncard_image,is.injOn.ncard_image,
          b.2.2.2,a.2.2.2,Nat.fib_add_two (n := n+1)]
        omega

  have fibonacci_lower (n : ℕ) : Nat.fib (n+1) ≤ (ball (n+1)).ncard := by
    rw [← (layer_props n).2.2.2]
    exact Set.ncard_le_ncard_of_injOn (fun x : ℝ => (x:ℂ)) (layer_props _).2.2.1
      Complex.ofReal_injective.injOn (finite_ball _)

  have ball_card_step (n : ℕ) : (ball (n+1)).ncard = (ball n).ncard + count (n+1) := by
    rw [ball_layers]
    apply Set.ncard_union_eq _ (finite_ball _) (finite_gen _)
    exact Set.disjoint_left.mpr fun y old h => (((specs n).1 _).mp h).2 old

  have geometric_floor (n : ℕ) :
      Real.goldenRatio^n ≤ Real.goldenRatio*(Nat.fib (n+1):ℝ) := by
    let g := Real.goldenRatio
    change g^n ≤ g*(Nat.fib (n+1):ℝ)
    induction n using Nat.twoStepInduction with
    | zero => simpa [g] using Real.one_lt_goldenRatio.le
    | one => simp
    | more n a b =>
      have fibstep := Nat.fib_add_two (n := n+1)
      have r : (Nat.fib (n+2+1):ℝ) = Nat.fib (n+1) + (Nat.fib (n+2):ℝ) := by exact_mod_cast fibstep
      rw [r,pow_add,show g^2=g+1 from Real.goldenRatio_sq]
      rw [pow_succ] at b
      nlinarith

  have ratio_lower {L : ℝ} (h : Tendsto ratio atTop (𝓝 L)) : Real.goldenRatio ≤ L := by
    by_contra! hl
    let g := Real.goldenRatio
    obtain ⟨r,hr,hrg⟩ := exists_between (max_lt hl Real.one_lt_goldenRatio)
    have hL : L < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hr1 : 1 < r := lt_of_le_of_lt (le_max_right _ _) hr
    have hr0 : 0 < r := by linarith
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const hL)
    have inc (n : ℕ) (hn : N ≤ n) : (count (n+1):ℝ) ≤ r*(count n:ℝ) :=
      ((div_lt_iff₀ (by exact_mod_cast count_pos n : (0:ℝ) < count n)).mp (hN n hn)).le
    let C : ℝ := count N
    let B : ℝ := (ball N).ncard + C*r/(r-1)
    have pC : 0 ≤ C := by dsimp [C]; positivity
    have hB : C*r ≤ (r-1)*B := by
      dsimp [B]
      have hquot : C*r/(r-1)*(r-1)=C*r := div_mul_cancel₀ _ (by linarith)
      nlinarith [mul_nonneg (by linarith : 0 ≤ r-1) (Nat.cast_nonneg (α := ℝ) (ball N).ncard)]
    have bound (k : ℕ) : (count (N+k):ℝ) ≤ C*r^k ∧ ((ball (N+k)).ncard:ℝ) ≤ B*r^k := by
      induction k with
      | zero =>
        have vb : (0:ℝ) ≤ C*r/(r-1) := div_nonneg (mul_nonneg pC hr0.le) (by linarith)
        constructor
        · simp [C]
        · simpa [B] using (le_add_of_nonneg_right vb : ((ball N).ncard:ℝ) ≤ (ball N).ncard+C*r/(r-1))
      | succ k ih =>
        have c : (count (N+k+1):ℝ) ≤ r*(C*r^k) :=
          (inc _ (by omega)).trans (mul_le_mul_of_nonneg_left ih.1 hr0.le)
        constructor
        · change (count (N+k+1):ℝ) ≤ C*r^(k+1)
          rw [pow_succ]; linarith
        · change ((ball (N+k+1)).ncard:ℝ) ≤ B*r^(k+1)
          rw [ball_card_step,Nat.cast_add,pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right hB (pow_nonneg hr0.le k),ih.2]
    have pg : 1 < g := Real.one_lt_goldenRatio
    have big : ∀ k : ℕ, (g/r)^k ≤ g*B*r := by
      intro k
      rw [div_pow]
      apply (div_le_iff₀ (pow_pos hr0 k)).mpr
      have m : g^k ≤ g^(N+k) := pow_le_pow_right₀ pg.le (by omega)
      have u := geometric_floor (N+k)
      have v : (Nat.fib (N+k+1):ℝ) ≤ (ball (N+k+1)).ncard := by exact_mod_cast fibonacci_lower (N+k)
      have w := (bound (k+1)).2
      change ((ball (N+k+1)).ncard:ℝ) ≤ B*r^(k+1) at w
      rw [pow_succ] at w
      change g^(N+k) ≤ g*_ at u
      have := mul_le_mul_of_nonneg_left (v.trans w) (le_of_lt (lt_trans zero_lt_one pg))
      nlinarith
    have huge := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr0).mpr hrg)).eventually
      (eventually_gt_atTop (g*B*r))
    obtain ⟨k,hk⟩ := huge.exists
    exact (not_lt_of_ge (big k)) hk

  have block_limit {L : ℝ} (h : Tendsto ratio atTop (𝓝 L)) (m : ℕ) :
      Tendsto (fun n => (count (n+m):ℝ)/count n) atTop (𝓝 (L^m)) := by
    induction m with
    | zero =>
      have eq : (fun n => (count (n+0):ℝ)/(count n:ℝ)) = (fun _ : ℕ => (1:ℝ)) := by
        funext n
        simp [(by exact_mod_cast (count_pos n).ne' : (count n:ℝ) ≠ 0)]
      rw [eq,pow_zero]
      exact tendsto_const_nhds
    | succ m ih =>
      have lim := ih.mul ((tendsto_add_atTop_iff_nat m).mpr h)
      rw [pow_succ]
      convert lim using 1
      funext n
      change (count (n+(m+1)):ℝ)/count n = ((count (n+m):ℝ)/count n)*((count (n+m+1):ℝ)/count (n+m))
      rw [Nat.add_assoc]
      field_simp [(by exact_mod_cast (count_pos (n+m)).ne' : (count (n+m):ℝ) ≠ 0)]

  have block_criterion :
      (type_of% @OMA.S_oeis_a245264.main) ↔ CauchySeq ratio ∧
        ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ, ∀ n, N ≤ n → (2^m+1)*count n ≤ count (n+m) := by
    constructor
    · rintro ⟨L,h,hL,_⟩
      change Tendsto ratio atTop (𝓝 L) at h
      have u := (tendsto_pow_atTop_atTop_of_one_lt (show 1 < L/2 by linarith)).eventually
        (eventually_gt_atTop (2:ℝ))
      obtain ⟨m,hm⟩ := u.exists
      have hm0 : 0 < m := by
        by_contra! hz
        obtain rfl : m = 0 := by omega
        norm_num at hm
      have gt : (2:ℝ)^m+1 < L^m := by
        rw [div_pow,lt_div_iff₀ (by positivity)] at hm
        have z : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
        linarith
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((block_limit h m).eventually_const_lt gt)
      refine ⟨h.cauchySeq,m,hm0,N,?_⟩
      intro n hn
      have z := ((lt_div_iff₀ (by exact_mod_cast count_pos n : (0:ℝ) < count n)).mp (hN n hn)).le
      exact_mod_cast z
    · rintro ⟨hc,m,hm,N,hN⟩
      obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
      have z : ∀ᶠ n : ℕ in atTop, (2:ℝ)^m+1 ≤ (count (n+m):ℝ)/count n := by
        filter_upwards [eventually_ge_atTop N] with n hn
        apply (le_div_iff₀ (by exact_mod_cast count_pos n : (0:ℝ) < count n)).mpr
        exact_mod_cast hN n hn
      have v := ge_of_tendsto (block_limit hL m) z
      have lb := ratio_lower hL
      refine ⟨L,hL,?_,(ratio_upper hL).2.2⟩
      by_contra! bad
      have hL0 : 0 ≤ L := Real.goldenRatio_pos.le.trans lb
      linarith [pow_le_pow_left₀ hL0 bad m]
  exact ⟨fun n => ⟨finite_gen n,count_pos n⟩, two_step, fibonacci_lower, fun _ h => ⟨ratio_lower h,ratio_upper h⟩, fun _ h => block_limit h, block_criterion⟩

theorem generations_are_finite_and_nonempty :
    let count (n : ℕ) := (gen n).ncard
    ∀ n : ℕ, (gen n).Finite ∧ 0 < count n :=
  gaussian_generation_facts.1

theorem successive_inversions_bound :
    let count (n : ℕ) := (gen n).ncard
    ∀ n : ℕ, count (n+2) ≤ 2*count (n+1)+2*count n :=
  gaussian_generation_facts.2.1

theorem fibonacci_ball_bound :
    let ball (n : ℕ) := (state n).2
    ∀ n : ℕ, Nat.fib (n+1) ≤ (ball (n+1)).ncard :=
  gaussian_generation_facts.2.2.1

theorem ratio_limit_bounds :
    let count (n : ℕ) := (gen n).ncard
    let ratio (n : ℕ) : ℝ := (count (n+1):ℝ)/count n
    ∀ L : ℝ, Tendsto ratio atTop (𝓝 L) → Real.goldenRatio ≤ L ∧
        L^2 ≤ 2*L+2 ∧ L ≤ 1+Real.sqrt 3 ∧ L < 3 :=
  gaussian_generation_facts.2.2.2.1

theorem finite_block_limits :
    let count (n : ℕ) := (gen n).ncard
    let ratio (n : ℕ) : ℝ := (count (n+1):ℝ)/count n
    ∀ L : ℝ, Tendsto ratio atTop (𝓝 L) → ∀ m : ℕ,
        Tendsto (fun n => (count (n+m):ℝ)/count n) atTop (𝓝 (L^m)) :=
  gaussian_generation_facts.2.2.2.2.1

theorem block_growth_criterion :
    let count (n : ℕ) := (gen n).ncard
    let ratio (n : ℕ) : ℝ := (count (n+1):ℝ)/count n
    (type_of% @OMA.S_oeis_a245264.main) ↔ CauchySeq ratio ∧ ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ, ∀ n, N ≤ n → (2^m+1)*count n ≤ count (n+m) :=
  gaussian_generation_facts.2.2.2.2.2

end ParallelA245264

namespace OMA.R_oeis_a245264_R1

open OMA.S_oeis_a245264 ParallelA245264 Filter

/-- The consecutive generation ratios form a Cauchy sequence. -/
def H1 : Prop :=
  let count (n : ℕ) := (gen n).ncard
  let ratio (n : ℕ) : ℝ := (count (n+1):ℝ)/count n
  CauchySeq ratio

/-- Some fixed block length beats doubling by at least one in the integer multiplier, eventually. -/
def H2 : Prop :=
  let count (n : ℕ) := (gen n).ncard
  ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ, ∀ n, N ≤ n → (2^m+1)*count n ≤ count (n+m)

theorem necessary (h : type_of% @OMA.S_oeis_a245264.main) : H1 ∧ H2 :=
  block_growth_criterion.mp h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245264.main :=
  fun convergence growth => block_growth_criterion.mpr ⟨convergence,growth⟩

end OMA.R_oeis_a245264_R1
