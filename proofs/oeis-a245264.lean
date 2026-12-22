import OMAStatements.S_oeis_a245264
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction oeis-a245264.R1.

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

-- Adapted from proofs/oeis-a245264.R1.H1.lean.
namespace Child0

-- Credit: @damred

/-!
# Consecutive growth ratios for the Gaussian rational tree

The point here is convergence, not just existence of an nth-root growth
rate. We use the extended plane, with T(z) = z+1, R(z) = i z and S(z) = 1/z.
Group words are read from left to right in the right Cayley graph. Their
action on 0 is therefore evaluated from right to left. We use the shortest
lexicographic representative both for a group element (L) and a point (D).

1. Write a matrix with rows (a,b),(c,d). The projection pc is
   (a conj c + b conj d) / (|c|²+|d|²). On shortest paths avoiding T at
   affine matrices, its variation is bounded independently of path length.
   This uses Gaussian Euclidean reduction and a dyadic height estimate.
   Deleting a backwards affine T now controls both ends of an exposed T-run.
2. A long chain of long T-runs separated by S forces every competing
   geodesic to visit an exact vertex of the chain. A sum of clipped real
   projections charges at most one per T. At consecutive affine visits,
   if there is only one non-T between them, tracking infinity forces the
   exact split. This also gives uniqueness for the pure chain.
3. Put one extra T at the start of a long periodic chain. The resulting
   word M is unbordered and synchronizes L with D. Coding an M-avoiding
   L-word and an arbitrary D-word around a longer chain has bounded
   ambiguity: the middle word is forced between two exact splits, and
   a second use of the potential rules out an earlier copy in the prefix.
4. The avoiding words have a strict exponential growth gap by this coding.
   Renewal at occurrences of M gives convergence: two consecutive return
   lengths occur, so a square-difference estimate rules out oscillations.
   Finally, the added point at infinity does not affect spheres n >= 2.

The registry statement and reduction are PRs 73257 and 162218 respectively.
Desk notes 557079 and 2425551 highlight the distinction between the root
growth rate and the consecutive ratio. We need no rational growth series,
automatic structure, numerical fit or assumption from H2.
-/

/-! ## Projective matrices over the Gaussian integers. Equal actions differ by a unit scalar. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

abbrev Pt := Option ℂ

def project (u v : ℂ) : Pt := if v = 0 then none else some (u / v)

@[simp] lemma proj_one (z : ℂ) : project z 1 = some z := by simp [project]
@[simp] lemma proj_inf (z : ℂ) : project z 0 = none := by simp [project]

lemma proj_scale {k : ℂ} (hk : k ≠ 0) (u v : ℂ) :
    project (k*u) (k*v) = project u v := by
  simp [project,hk,mul_div_mul_left]

def Lat (z : ℂ) : Prop := ∃ a b : ℤ, z.re = a ∧ z.im = b

lemma lat0 : Lat 0 := ⟨0,0,by simp⟩
lemma lat1 : Lat 1 := ⟨1,0,by simp⟩
lemma latI : Lat I := ⟨0,1,by simp⟩

lemma Lat.add {x y : ℂ} (a : Lat x) (b : Lat y) : Lat (x+y) := by
  obtain ⟨m,n,u,v⟩ := a
  obtain ⟨r,s,w,z⟩ := b
  exact ⟨m+r,n+s,by simp [u,v,w,z]⟩

lemma Lat.neg {x : ℂ} (a : Lat x) : Lat (-x) := by
  obtain ⟨m,n,u,v⟩ := a
  exact ⟨-m,-n,by simp [u,v]⟩

lemma Lat.mul {x y : ℂ} (a : Lat x) (b : Lat y) : Lat (x*y) := by
  obtain ⟨m,n,u,v⟩ := a
  obtain ⟨r,s,w,z⟩ := b
  exact ⟨m*r-n*s,m*s+n*r,by simp [u,v,w,z]⟩

lemma Lat.conj' {x : ℂ} (a : Lat x) : Lat (conj x) := by
  obtain ⟨m,n,u,v⟩ := a
  exact ⟨m,-n,by simp [u,v]⟩

lemma Lat.square {x : ℂ} (h : Lat x) : ∃ m : ℤ, normSq x = m := by
  obtain ⟨m,n,u,v⟩ := h
  exact ⟨m*m+n*n,by simp [normSq_apply,u,v]⟩

lemma Lat.sq_ge {x : ℂ} (h : Lat x) (hx : x ≠ 0) : 1 ≤ normSq x := by
  obtain ⟨m,hm⟩ := h.square
  have p := normSq_pos.mpr hx
  rw [hm] at p ⊢
  have : 0 < m := by exact_mod_cast p
  exact_mod_cast (show (1:ℤ) ≤ m by omega)

lemma Lat.norm_ge {x : ℂ} (h : Lat x) (hx : x ≠ 0) : 1 ≤ ‖x‖ := by
  nlinarith [h.sq_ge hx, Complex.sq_norm x, norm_nonneg x]

structure Rep (g : Equiv.Perm Pt) where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  la : Lat a
  lb : Lat b
  lc : Lat c
  ld : Lat d
  det : normSq (a*d-b*c) = 1
  act : ∀ u v : ℂ, u ≠ 0 ∨ v ≠ 0 →
    g (project u v) = project (a*u+b*v) (c*u+d*v)

namespace Rep

variable {g h : Equiv.Perm Pt}

lemma dn (X : Rep g) : X.a*X.d-X.b*X.c ≠ 0 :=
  normSq_pos.mp (by rw [X.det]; norm_num)

lemma nz {a b c d u v : ℂ} (e : a*d-b*c ≠ 0) (p : u ≠ 0 ∨ v ≠ 0) :
    a*u+b*v ≠ 0 ∨ c*u+d*v ≠ 0 := by
  by_contra! h
  rcases p with p | p
  · apply mul_ne_zero e p
    linear_combination d*h.1 - b*h.2
  · apply mul_ne_zero e p
    linear_combination a*h.2 - c*h.1

def unit : Rep 1 where
  a := 1
  b := 0
  c := 0
  d := 1
  la := lat1
  lb := lat0
  lc := lat0
  ld := lat1
  det := by simp
  act := by intros; simp

def prod (X : Rep g) (Y : Rep h) : Rep (g*h) where
  a := X.a*Y.a + X.b*Y.c
  b := X.a*Y.b + X.b*Y.d
  c := X.c*Y.a + X.d*Y.c
  d := X.c*Y.b + X.d*Y.d
  la := (X.la.mul Y.la).add (X.lb.mul Y.lc)
  lb := (X.la.mul Y.lb).add (X.lb.mul Y.ld)
  lc := (X.lc.mul Y.la).add (X.ld.mul Y.lc)
  ld := (X.lc.mul Y.lb).add (X.ld.mul Y.ld)
  det := by
    convert show normSq ((X.a*X.d-X.b*X.c)*(Y.a*Y.d-Y.b*Y.c)) = 1 by
      rw [map_mul,X.det,Y.det,one_mul] using 2
    ring
  act := by
    intro u v p
    rw [Equiv.Perm.mul_apply,Y.act u v p,X.act _ _ (nz Y.dn p)]
    congr 1 <;> ring

def adj (X : Rep g) : Rep g⁻¹ where
  a := X.d
  b := -X.b
  c := -X.c
  d := X.a
  la := X.ld
  lb := X.lb.neg
  lc := X.lc.neg
  ld := X.la
  det := by simpa [mul_comm] using X.det
  act := by
    intro u v p
    have e : X.d*X.a-(-X.b)*(-X.c) ≠ 0 := by simpa [mul_comm] using X.dn
    apply g.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, X.act _ _ (nz e p)]
    symm
    convert proj_scale X.dn u v using 2 <;> ring


lemma diag (X : Rep g) (e : g = 1) : X.b = 0 ∧ X.c = 0 ∧ X.a = X.d := by
  subst g
  have h := X.act 1 0 (Or.inl one_ne_zero)
  have hc : X.c = 0 := by
    by_contra hc
    simp [project,hc] at h
  have hd : X.d ≠ 0 := by
    have := X.dn
    simp [hc] at this
    exact this.2
  have k := X.act 0 1 (Or.inr one_ne_zero)
  simp [project,hd] at k
  have hb : X.b = 0 := by simpa [hd] using k.symm
  have a := X.act 1 1 (Or.inl one_ne_zero)
  simp [project,hd,hb,hc] at a
  exact ⟨hb,hc,(div_eq_iff hd).mp a.symm |>.trans (one_mul _)⟩

lemma same (X Y : Rep g) :
    ∃ k : ℂ, normSq k = 1 ∧ X.a = k*Y.a ∧ X.b = k*Y.b ∧ X.c = k*Y.c ∧ X.d = k*Y.d := by
  let Z := X.prod Y.adj
  obtain ⟨u,v,w⟩ := Z.diag (mul_inv_cancel _)
  have m : normSq Z.a = 1 := by
    have h := Z.det
    rw [u,zero_mul,sub_zero,←w,map_mul] at h
    nlinarith [normSq_nonneg Z.a]
  refine ⟨Z.a/(Y.a*Y.d-Y.b*Y.c),by rw [normSq_div,m,Y.det,div_one],?_⟩
  dsimp [Z,prod,adj] at u v w ⊢
  repeat' apply And.intro
  · rw [div_mul_eq_mul_div, eq_div_iff Y.dn]
    linear_combination Y.c*u
  · rw [div_mul_eq_mul_div, eq_div_iff Y.dn]
    linear_combination Y.d*u
  · rw [div_mul_eq_mul_div, eq_div_iff Y.dn]
    linear_combination Y.a*v - Y.c*w
  · rw [div_mul_eq_mul_div, eq_div_iff Y.dn]
    linear_combination Y.b*v - Y.d*w

end Rep

def gaussians : Subgroup (Equiv.Perm Pt) where
  carrier := {g | Nonempty (Rep g)}
  one_mem' := ⟨Rep.unit⟩
  mul_mem' := fun ⟨x⟩ ⟨y⟩ => ⟨x.prod y⟩
  inv_mem' := fun ⟨x⟩ => ⟨x.adj⟩

abbrev G := ↥gaussians

def mat (g : G) : Rep g.val := Classical.choice g.property

def ev (g : G) (z : Pt) : Pt := g.val z

@[simp] lemma ev1 (z : Pt) : ev 1 z = z := rfl
lemma ev_mul (g h : G) (z : Pt) : ev (g*h) z = ev g (ev h z) := rfl
lemma ev_inj (g : G) : Function.Injective (ev g) := g.val.injective
lemma ev_ext {g h : G} (e : ∀ z : Pt, ev g z = ev h z) : g = h :=
  Subtype.ext (Equiv.ext e)


end
end GaussianRatio

/-! ## The three generators and their inverses on the extended plane. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

def tperm : Equiv.Perm Pt where
  toFun := Option.map (· + 1)
  invFun := Option.map (· - 1)
  left_inv := by rintro (_|z) <;> simp
  right_inv := by rintro (_|z) <;> simp

def rperm : Equiv.Perm Pt where
  toFun := Option.map (I * ·)
  invFun := Option.map ((-I) * ·)
  left_inv := by rintro (_|z) <;> simp [← mul_assoc]
  right_inv := by rintro (_|z) <;> simp [← mul_assoc]

def invpt : Pt → Pt
  | none => some 0
  | some z => project 1 z

lemma invpt_proj (u v : ℂ) (e : u ≠ 0 ∨ v ≠ 0) :
    invpt (project u v) = project v u := by
  by_cases h : v = 0
  · have hu := e.resolve_right (not_not.mpr h)
    simp [project,h,hu,invpt]
  · simp [project,h,invpt,one_div,inv_div]

lemma invpt_inv : Function.Involutive invpt := by
  rintro (_|z)
  · simp [invpt]
  · rw [← proj_one z,invpt_proj _ _ (Or.inr one_ne_zero),
        invpt_proj _ _ (Or.inl one_ne_zero)]

def sperm : Equiv.Perm Pt := ⟨invpt, invpt, invpt_inv, invpt_inv⟩

def tmat : Rep tperm where
  a := 1
  b := 1
  c := 0
  d := 1
  la := lat1
  lb := lat1
  lc := lat0
  ld := lat1
  det := by simp
  act := by
    intro u v _
    by_cases h : v = 0 <;> simp [tperm,project,h,add_div]

def rmat : Rep rperm where
  a := I
  b := 0
  c := 0
  d := 1
  la := latI
  lb := lat0
  lc := lat0
  ld := lat1
  det := by simp
  act := by
    intro u v _
    by_cases h : v = 0 <;> simp [rperm,project,h,mul_div_assoc]

def smat : Rep sperm where
  a := 0
  b := 1
  c := 1
  d := 0
  la := lat0
  lb := lat1
  lc := lat1
  ld := lat0
  det := by simp
  act := by
    intro u v p
    simp only [zero_mul,one_mul,zero_add,add_zero]
    exact invpt_proj u v p

def T : G := ⟨tperm, ⟨tmat⟩⟩
def R : G := ⟨rperm, ⟨rmat⟩⟩
def S : G := ⟨sperm, ⟨smat⟩⟩

@[simp] lemma T_inf : ev T none = none := rfl
@[simp] lemma R_inf : ev R none = none := rfl
@[simp] lemma S_inf : ev S none = some 0 := rfl
@[simp] lemma T_fin (z : ℂ) : ev T (some z) = some (z+1) := rfl
@[simp] lemma R_fin (z : ℂ) : ev R (some z) = some (I*z) := rfl
@[simp] lemma S_zero : ev S (some 0) = none := proj_inf _
lemma S_fin {z : ℂ} (hz : z ≠ 0) : ev S (some z) = some (z⁻¹) := by
  change project 1 z = _
  simp [project,hz]

lemma S_none {z : ℂ} (e : ev S (some z) = none) : z = 0 := by
  by_contra h
  rw [S_fin h] at e
  contradiction

lemma S_self : S*S = 1 := ev_ext invpt_inv

@[simp] lemma invS : S⁻¹ = S := inv_eq_of_mul_eq_one_right S_self

lemma invR : R⁻¹ = R*(R*R) := by
  apply inv_eq_of_mul_eq_one_right
  apply ev_ext
  rintro (_|z) <;> simp [ev_mul,←mul_assoc]

lemma invT : T⁻¹ = R*(R*(T*(R*R))) := by
  apply inv_eq_of_mul_eq_one_right
  apply ev_ext
  rintro (_|z) <;> simp [ev_mul,mul_add,←mul_assoc]

@[simp] lemma powT_inf (n : ℕ) : ev (T^n) none = none := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ev_mul,T_inf,ih]

lemma powT_fin (n : ℕ) (z : ℂ) : ev (T^n) (some z) = some (z+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',ev_mul,ih,T_fin]; simp [add_assoc]

@[simp] lemma powR_inf (n : ℕ) : ev (R^n) none = none := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ev_mul,R_inf,ih]

lemma powR_fin (n : ℕ) (z : ℂ) : ev (R^n) (some z) = some (I^n*z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',ev_mul,ih,R_fin,pow_succ',mul_assoc]

lemma ev_inv (g : G) (p : Pt) : ev g⁻¹ (ev g p) = p := by
  rw [←ev_mul,inv_mul_cancel,ev1]

lemma ev_inv_eq {g : G} {p q : Pt} : ev g⁻¹ p = q ↔ p = ev g q :=
  ⟨fun h => by rw [←h,←ev_mul,mul_inv_cancel,ev1], fun h => by rw [h,ev_inv]⟩

lemma ev_some (g : G) (X : Rep g.val) (z : ℂ) :
    ev g (some z) = project (X.a*z+X.b) (X.c*z+X.d) := by
  simpa [ev] using X.act z 1 (Or.inr one_ne_zero)

lemma ev_none (g : G) (X : Rep g.val) :
    ev g none = project X.a X.c := by
  simpa [ev] using X.act 1 0 (Or.inl one_ne_zero)

def Aff (g : G) : Prop := ev g none = none

lemma aff_iff (g : G) (X : Rep g.val) : Aff g ↔ X.c = 0 := by
  rw [Aff,ev_none g X,project]
  split <;> simp_all

lemma aff_rel (g h : G) : Aff (g⁻¹*h) ↔ ev h none = ev g none := by
  rw [Aff,ev_mul,ev_inv_eq]

lemma Aff.mul {g h : G} (hg : Aff g) (hh : Aff h) : Aff (g*h) :=
  (ev_mul g h none).trans ((congrArg (ev g) hh).trans hg)

lemma Aff.inv {g : G} (hg : Aff g) : Aff g⁻¹ := ev_inv_eq.mpr hg.symm

lemma Aff.pow {g : G} (hg : Aff g) (n : ℕ) : Aff (g^n) := by
  induction n with
  | zero => rw [pow_zero]; exact rfl
  | succ n ih => rw [pow_succ]; exact ih.mul hg


end
end GaussianRatio

/-! ## Projection identities, height, and the taxicab norm. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

def rho (g : G) : ℝ := normSq (mat g).c + normSq (mat g).d
def num (g : G) : ℂ := (mat g).a * conj (mat g).c + (mat g).b * conj (mat g).d
def pc (g : G) : ℂ := num g / (rho g : ℂ)
def f (g : G) : ℝ := (pc g).re

lemma rho_eq (g : G) (X : Rep g.val) : rho g = normSq X.c + normSq X.d := by
  obtain ⟨k,hk,_,_,hc,hd⟩ := (mat g).same X
  simp [rho,hc,hd,map_mul,hk]

lemma num_eq (g : G) (X : Rep g.val) : num g = X.a * conj X.c + X.b * conj X.d := by
  obtain ⟨k,hk,ha,hb,hc,hd⟩ := (mat g).same X
  have h : k*conj k = 1 := by simp [mul_conj,hk]
  simp only [num,ha,hb,hc,hd,map_mul]
  linear_combination (X.a*conj X.c + X.b*conj X.d)*h

lemma pc_eq (g : G) (X : Rep g.val) :
    pc g = (X.a*conj X.c+X.b*conj X.d)/((normSq X.c + normSq X.d : ℝ) : ℂ) := by
  rw [pc,num_eq g X,rho_eq g X]

lemma rho_ge (g : G) : 1 ≤ rho g := by
  let X := mat g
  rw [rho_eq g X]
  by_cases h : X.c = 0
  · have hn := X.dn
    simp [h] at hn
    simpa [h] using X.ld.sq_ge hn.2
  · linarith [X.lc.sq_ge h,normSq_nonneg X.d]

lemma rho_pos (g : G) : 0 < rho g := lt_of_lt_of_le zero_lt_one (rho_ge g)
lemma rho_ne (g : G) : (rho g : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rho_pos g).ne'

lemma pc_mul (g : G) : pc g * (rho g : ℂ) = num g := div_mul_cancel₀ _ (rho_ne g)

@[simp] lemma pc_one : pc 1 = 0 := by simp [pc_eq 1 Rep.unit,Rep.unit]
@[simp] lemma pc_S : pc S = 0 := by simp [pc_eq S smat,smat]
@[simp] lemma f_one : f 1 = 0 := by simp [f]
@[simp] lemma f_S : f S = 0 := by simp [f]

lemma pc_T (g : G) : pc (T*g) = pc g + 1 := by
  have e : rho (T*g) = rho g := by
    rw [rho_eq (T*g) (tmat.prod (mat g))]
    simp [tmat,Rep.prod,rho]
  have h : num (T*g) = num g + (rho g : ℂ) := by
    rw [num_eq (T*g) (tmat.prod (mat g))]
    simp [tmat,Rep.prod,num,rho,add_mul,mul_conj]
    ring
  rw [pc,h,e,add_div,div_self (rho_ne g)]
  rfl

lemma pc_powT (n : ℕ) (g : G) : pc (T^n*g) = pc g + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,pc_T,ih]; simp [add_assoc]

lemma pc_invpowT (n : ℕ) (g : G) : pc ((T^n)⁻¹*g) = pc g - n := by
  rw [eq_sub_iff_add_eq,←pc_powT,mul_inv_cancel_left]

lemma f_powT (n : ℕ) (g : G) : f (T^n*g) = f g + n := by simp [f,pc_powT]
lemma f_invpowT (n : ℕ) (g : G) : f ((T^n)⁻¹*g) = f g - n := by simp [f,pc_invpowT]

lemma pc_rR (g : G) : pc (g*R) = pc g := by
  rw [pc_eq (g*R) ((mat g).prod rmat)]
  simp [rmat,Rep.prod,pc,num,rho,map_mul,mul_assoc]
  ring_nf
  rw [I_sq]
  ring

lemma pc_rS (g : G) : pc (g*S) = pc g := by
  rw [pc_eq (g*S) ((mat g).prod smat)]
  simp [smat,Rep.prod,pc,num,rho,add_comm]

lemma rho_S (g : G) : rho (S*g) = normSq (mat g).a + normSq (mat g).b := by
  simp [rho_eq (S*g) (smat.prod (mat g)),smat,Rep.prod]

lemma num_S (g : G) : num (S*g) = conj (num g) := by
  rw [num_eq (S*g) (smat.prod (mat g))]
  simp [smat,Rep.prod,num,mul_comm]

lemma pc_S_mul (g : G) : pc (S*g) = conj (pc g) * (rho g : ℂ) / (rho (S*g) : ℂ) := by
  rw [pc,num_S,←pc_mul g,map_mul,conj_ofReal]

lemma f_S_mul (g : G) : f (S*g) = f g * rho g / rho (S*g) := by
  simp [f,pc_S_mul]

lemma gram_aux (a b c d : ℂ) :
    (normSq a+normSq b)*(normSq c+normSq d) =
      normSq (a*conj c+b*conj d) + normSq (a*d-b*c) := by
  apply ofReal_injective
  simp only [ofReal_mul,ofReal_add,←mul_conj,map_add,map_sub,map_mul,starRingEnd_self_apply]
  ring

lemma gram (g : G) : rho (S*g) * rho g = normSq (num g) + 1 := by
  rw [rho_S,rho_eq g (mat g),num_eq g (mat g),gram_aux,(mat g).det]

lemma pc_S_bound (g : G) : ‖pc (S*g)‖ * ‖pc g‖ ≤ 1 := by
  rw [pc,pc,num_S,Complex.norm_div,Complex.norm_div,norm_conj,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (rho_pos _).le,Real.norm_of_nonneg (rho_pos _).le,div_mul_div_comm,
    div_le_iff₀ (mul_pos (rho_pos _) (rho_pos _)),gram]
  nlinarith [Complex.sq_norm (num g)]

lemma pc_S_le {g : G} (h : 1 ≤ ‖pc g‖) : ‖pc (S*g)‖ ≤ 1 := by
  nlinarith [pc_S_bound g,norm_nonneg (pc (S*g))]

lemma pc_S_le' {g : G} (h : 1 ≤ |f g|) : ‖pc (S*g)‖ ≤ 1 :=
  pc_S_le (h.trans (abs_re_le_norm _))

def tax (z : ℂ) : ℝ := |z.re| + |z.im|

lemma tax_nonneg (z : ℂ) : 0 ≤ tax z := add_nonneg (abs_nonneg _) (abs_nonneg _)
lemma tax_re (z : ℂ) : |z.re| ≤ tax z := le_add_of_nonneg_right (abs_nonneg _)
lemma tax_im (z : ℂ) : |z.im| ≤ tax z := le_add_of_nonneg_left (abs_nonneg _)
lemma norm_tax (z : ℂ) : ‖z‖ ≤ tax z := norm_le_abs_re_add_abs_im _
lemma tax_norm (z : ℂ) : tax z ≤ 3/2 * ‖z‖ := by
  have h := Complex.sq_norm z
  rw [normSq_apply] at h
  have e : (tax z)^2 ≤ 2 * ‖z‖^2 := by
    rw [tax]
    nlinarith [sq_abs z.re,sq_abs z.im,sq_nonneg (|z.re|-|z.im|)]
  nlinarith [norm_nonneg z,sq_nonneg ‖z‖]

@[simp] lemma tax_zero : tax 0 = 0 := by simp [tax]
@[simp] lemma tax_neg (z : ℂ) : tax (-z) = tax z := by simp [tax]
lemma tax_sub (x y : ℂ) : tax (x-y) = tax (y-x) := by rw [←neg_sub y x,tax_neg]
lemma tax_add (x y : ℂ) : tax (x+y) ≤ tax x + tax y := by
  simp only [tax,add_re,add_im]
  linarith [abs_add_le x.re y.re,abs_add_le x.im y.im]
lemma tax_triangle (x y z : ℂ) : tax (x-z) ≤ tax (x-y) + tax (y-z) :=
  (by simpa using tax_add (x-y) (y-z))


end
end GaussianRatio

/-! ## Nearness to a finite endpoint and the normal form at an affine visit. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma Rep.det_norm {g : Equiv.Perm Pt} (X : Rep g) : ‖X.a*X.d-X.b*X.c‖ = 1 := by
  nlinarith [Complex.sq_norm (X.a*X.d-X.b*X.c),X.det,norm_nonneg (X.a*X.d-X.b*X.c)]

lemma pc_near {g : G} {z : ℂ} (h : ev g (some 0) = some z) : ‖pc g - z‖ ≤ 1 := by
  let X := mat g
  rw [ev_some g X,project] at h
  simp only [mul_zero,zero_add] at h
  split at h
  · contradiction
  next hd =>
    have hz := (div_eq_iff hd).mp (Option.some.inj h)
    have key : (pc g - z) * ((rho g : ℂ) * X.d) =
        (X.a*X.d-X.b*X.c)*conj X.c := by
      rw [←mul_assoc,sub_mul,pc_mul,num_eq g X,rho_eq g X,
        ofReal_add,←mul_conj,←mul_conj]
      linear_combination (X.c*conj X.c+X.d*conj X.d)*hz
    have eq := congrArg norm key
    rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (rho_pos _).le,X.det_norm,one_mul,norm_conj] at eq
    have p : ‖X.c‖ ≤ rho g := by
      rw [rho_eq g X]
      nlinarith [X.ld.sq_ge hd,Complex.sq_norm X.c]
    have m : rho g ≤ rho g*‖X.d‖ := le_mul_of_one_le_right (rho_pos g).le (X.ld.norm_ge hd)
    exact le_of_mul_le_mul_right (by rw [eq,one_mul]; exact p.trans m)
      ((rho_pos g).trans_le m)

lemma f_near {g : G} {z : ℂ} (h : ev g (some 0) = some z) : |f g - z.re| ≤ 1 := by
  rw [f,←sub_re]
  exact (abs_re_le_norm _).trans (pc_near h)

lemma f_same {g h : G} (e : ev g (some 0) = ev h (some 0))
    (p : ev h (some 0) ≠ none) : f h ≤ f g + 2 := by
  cases hx : ev h (some 0) with
  | none => exact (p hx).elim
  | some z => linarith [(abs_le.mp (f_near hx)).2,(abs_le.mp (f_near (e.trans hx))).1]

structure Ax (g : G) (u v : ℂ) : Prop where
  aff : Aff g
  unit : normSq u = 1
  lu : Lat u
  lv : Lat v
  value : ∀ z : ℂ, ev g (some z) = some (u*z+v)

lemma Aff.spec {g : G} (ag : Aff g) : ∃ u : ℂ, Ax g u (pc g) := by
  let X := mat g
  have hc := (aff_iff g X).mp ag
  have had : normSq X.a * normSq X.d = 1 := by simpa [hc,map_mul] using X.det
  have ha : X.a ≠ 0 := by intro e; simp [e] at had
  have hd : X.d ≠ 0 := by intro e; simp [e] at had
  have m := X.la.sq_ge ha
  have n := X.ld.sq_ge hd
  have h1 : normSq X.d = 1 := by nlinarith
  have h2 : normSq X.a = 1 := by nlinarith
  have k : conj X.d * X.d = 1 := by rw [mul_comm,mul_conj,h1,ofReal_one]
  have p : pc g = X.b * conj X.d := by simp [pc_eq g X,hc,h1]
  rw [p]
  refine ⟨X.a * conj X.d,ag,by simp [map_mul,h1,h2],X.la.mul X.ld.conj',
      X.lb.mul X.ld.conj',?_⟩
  intro z
  rw [ev_some g X,hc,zero_mul,zero_add,project,if_neg hd]
  congr 1
  rw [div_eq_iff hd]
  linear_combination -(X.a*z+X.b)*k

namespace Ax

variable {g h : G} {u v w z : ℂ}

lemma ext (ag : Ax g u v) (ah : Ax h u v) : g = h := by
  apply ev_ext
  rintro (_|p)
  · exact ag.aff.trans ah.aff.symm
  · rw [ag.value,ah.value]

lemma center (ag : Ax g u v) : pc g = v := by
  obtain ⟨w,q⟩ := ag.aff.spec
  simpa using Option.some.inj ((q.value 0).symm.trans (ag.value 0))

lemma mul (ag : Ax g u v) (ah : Ax h w z) : Ax (g*h) (u*w) (u*z+v) := by
  refine ⟨ag.aff.mul ah.aff,by simp [map_mul,ag.unit,ah.unit],ag.lu.mul ah.lu,
    (ag.lu.mul ah.lv).add ag.lv,?_⟩
  intro x
  rw [ev_mul,ah.value,ag.value,mul_add,mul_assoc,add_assoc]

lemma axT (n : ℕ) : Ax (T^n) 1 n := by
  refine ⟨powT_inf n,by simp,lat1,⟨n,0,by simp⟩,?_⟩
  intro x
  rw [powT_fin,one_mul]

lemma axR (n : ℕ) : Ax (R^n) (I^n) 0 := by
  refine ⟨powR_inf n,by simp [map_pow],?_,lat0,by simp [powR_fin]⟩
  induction n with
  | zero => rw [pow_zero]; exact lat1
  | succ n ih => rw [pow_succ]; exact ih.mul latI

lemma right_T (ag : Ax g u v) (n : ℕ) : Ax (g*T^n) u (u*n+v) := by
  simpa using ag.mul (axT n)

lemma right_R (ag : Ax g u v) (n : ℕ) : Ax (g*R^n) (u*I^n) v := by
  simpa using ag.mul (axR n)

lemma right_T1 (ag : Ax g u v) : Ax (g*T) u (u+v) := by simpa using ag.right_T 1

end Ax

lemma unit_options {u : ℂ} (h : Lat u) (p : normSq u = 1) :
    u = 1 ∨ u = I ∨ u = -1 ∨ u = -I := by
  obtain ⟨a,b,x,y⟩ := h
  rw [normSq_apply,x,y] at p
  have q : a*a+b*b = 1 := by exact_mod_cast p
  have u₁ : -1 ≤ a := by nlinarith [sq_nonneg b]
  have u₂ : a ≤ 1 := by nlinarith [sq_nonneg b]
  have v₁ : -1 ≤ b := by nlinarith [sq_nonneg a]
  have v₂ : b ≤ 1 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> norm_num at q
  all_goals norm_num [Complex.ext_iff,x,y]

lemma tax_unit {u : ℂ} (h : Lat u) (p : normSq u = 1) : tax u = 1 := by
  rcases unit_options h p with rfl|rfl|rfl|rfl <;> norm_num [tax]

lemma unit_rot {u v : ℂ} (hu : Lat u) (pu : normSq u = 1) (hv : Lat v) (pv : normSq v = 1) :
    ∃ n : ℕ, n ≤ 3 ∧ u*I^n = v := by
  have e : ∃ n : ℕ, n ≤ 3 ∧ I^n = conj u * v := by
    rcases unit_options (hu.conj'.mul hv) (by simp [map_mul,pu,pv]) with e|e|e|e
    · exact ⟨0,by decide,by rw [e,pow_zero]⟩
    · exact ⟨1,by decide,by rw [e,pow_one]⟩
    · exact ⟨2,by decide,by rw [e,I_sq]⟩
    · exact ⟨3,by decide,by rw [e,pow_succ,I_sq,neg_one_mul]⟩
  obtain ⟨n,h,k⟩ := e
  exact ⟨n,h,by rw [k,←mul_assoc,mul_conj,pu,ofReal_one,one_mul]⟩


end
end GaussianRatio

/-! ## One right T-step: the jump is small at height, and at most one half off the affine locus. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma rho_rT (g : G) : rho (g*T) = normSq (mat g).c + normSq ((mat g).c+(mat g).d) := by
  simp [rho_eq (g*T) ((mat g).prod tmat),tmat,Rep.prod]

lemma num_rT (g : G) : num (g*T) =
    (mat g).a*conj (mat g).c + ((mat g).a+(mat g).b)*conj ((mat g).c+(mat g).d) := by
  simp [num_eq (g*T) ((mat g).prod tmat),tmat,Rep.prod]

lemma pc_jump_eq (g : G) :
    ‖pc (g*T)-pc g‖ * (rho g * rho (g*T)) =
    ‖(mat g).d*((mat g).c+(mat g).d)-(mat g).c*(mat g).c‖ := by
  let X := mat g
  have h : (pc (g*T)-pc g) * ((rho g : ℂ) * (rho (g*T) : ℂ)) =
      (X.a*X.d-X.b*X.c) * conj (X.d*(X.c+X.d)-X.c*X.c) := by
    rw [sub_mul,mul_comm (rho g : ℂ),←mul_assoc,pc_mul,
      mul_comm (rho (g*T) : ℂ),←mul_assoc _ (rho g : ℂ),pc_mul,
      num_rT,num_eq g X,rho_rT,rho_eq g X]
    dsimp only [X]
    simp only [ofReal_add,←mul_conj,map_mul,map_add,map_sub]
    ring
  have e := congrArg norm h
  rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_mul,X.det_norm,norm_conj,one_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (rho_pos _).le,
      Real.norm_of_nonneg (rho_pos _).le] at e
  exact e

lemma pc_jump_sq (g : G) : ‖pc (g*T)-pc g‖ ^ 2 * (rho g * rho (g*T)) ≤ 1 := by
  apply le_of_mul_le_mul_right _ (mul_pos (rho_pos g) (rho_pos (g*T)))
  rw [mul_assoc,←pow_two,←mul_pow,pc_jump_eq,one_mul,rho_rT,rho_eq g (mat g)]
  let c := (mat g).c
  let d := (mat g).d
  have t := norm_sub_le (d*(c+d)) (c*c)
  simp only [Complex.norm_mul] at t
  have sq := pow_le_pow_left₀ (norm_nonneg _) t 2
  simp only [←Complex.sq_norm]
  exact sq.trans (by nlinarith [sq_nonneg (‖c‖*‖d‖ - ‖c‖*‖c+d‖)])

lemma rho_rT_le (g : G) : rho g ≤ 3 * rho (g*T) := by
  rw [rho_rT,rho_eq g (mat g)]
  let c := (mat g).c
  let d := (mat g).d
  have h : ‖d‖ ≤ ‖c+d‖+‖c‖ := by simpa using norm_sub_le (c+d) c
  simp only [←Complex.sq_norm]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖c‖-‖c+d‖),sq_nonneg ‖c+d‖]

lemma tax_jump (g : G) : tax (pc (g*T)-pc g) * rho g ≤ 3 := by
  have h := pc_jump_sq g
  have k := mul_le_mul_of_nonneg_left (rho_rT_le g)
    (mul_nonneg (sq_nonneg ‖pc (g*T)-pc g‖) (rho_pos g).le)
  have u : (‖pc (g*T)-pc g‖ * rho g)^2 ≤ 3 := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_right (tax_norm (pc (g*T)-pc g)) (rho_pos g).le]

lemma pc_jump_nonaff {g : G} (hg : ¬ Aff g) : ‖pc (g*T)-pc g‖ ≤ 1/2 := by
  let X := mat g
  let c := X.c
  let d := X.d
  have hn := X.lc.sq_ge (mt (aff_iff g X).mpr hg)
  have h := pc_jump_eq g
  rw [rho_rT,rho_eq g X] at h
  by_cases e : d = 0 ∨ c + d = 0
  · have hv : ‖pc (g*T)-pc g‖ * (2 * (normSq c)^2) = normSq c := by
      change ‖pc (g*T)-pc g‖ * ((normSq c+normSq d)*(normSq c+normSq (c+d))) =
        ‖d*(c+d)-c*c‖ at h
      rcases e with e|e
      · rw [e] at h
        rw [map_zero,add_zero,add_zero,zero_mul,zero_sub,norm_neg,Complex.norm_mul,
          ←pow_two,Complex.sq_norm] at h
        convert h using 1
        ring
      · have f : d = -c := eq_neg_of_add_eq_zero_right e
        rw [e,f,map_zero,add_zero,mul_zero,zero_sub,norm_neg,Complex.norm_mul,
          ←pow_two,Complex.sq_norm,normSq_neg] at h
        convert h using 1
        ring
    apply le_of_mul_le_mul_right _ (by have : 1 ≤ normSq c := hn; positivity : 0 < 2*(normSq c)^2)
    rw [hv]
    change 1 ≤ normSq c at hn
    nlinarith
  · push Not at e
    have p : 2 ≤ rho g := by rw [rho_eq g X]; linarith [X.ld.sq_ge e.1]
    have q : 2 ≤ rho (g*T) := by rw [rho_rT]; linarith [(X.lc.add X.ld).sq_ge e.2]
    have m : 4 ≤ rho g * rho (g*T) := by nlinarith
    nlinarith [pc_jump_sq g,mul_le_mul_of_nonneg_left m (sq_nonneg ‖pc (g*T)-pc g‖)]

lemma tax_rT (g : G) : tax (pc (g*T)-pc g) ≤ 1 := by
  by_cases h : Aff g
  · obtain ⟨u,hu⟩ := h.spec
    rw [hu.right_T1.center,add_sub_cancel_right,tax_unit hu.lu hu.unit]
  · linarith [tax_norm (pc (g*T)-pc g),pc_jump_nonaff h]

lemma f_rT (g : G) : |f (g*T)-f g| ≤ 1 := by
  rw [f,f,←sub_re]
  exact (tax_re _).trans (tax_rT g)

lemma f_rT_nonaff {g : G} (hg : ¬ Aff g) : |f (g*T)-f g| ≤ 1/2 := by
  rw [f,f,←sub_re]
  exact (abs_re_le_norm _).trans (pc_jump_nonaff hg)

lemma f_minus {g : G} (hg : Aff g) (h : f (g*T)<f g) : T*(g*T) = g := by
  obtain ⟨u,hx⟩ := hg.spec
  rw [f,f,hx.right_T1.center,add_re] at h
  rcases unit_options hx.lu hx.unit with e|e|e|e
  · simp [e] at h
    linarith
  · simp [e] at h
  · apply ev_ext
    rintro (_|z)
    · simp [ev_mul,show ev g none = none from hg]
    · rw [ev_mul,ev_mul,T_fin,hx.value,T_fin,hx.value,e]
      congr 1
      ring
  · simp [e] at h


end
end GaussianRatio

/-! ## Words, shortest paths, directed costs and first/last exceptional steps. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

abbrev Letter := Fin 3
abbrev Word := List Letter

def Avoid (M u : Word) : Prop := ∀ x y : Word, u ≠ x ++ M ++ y

def wcount (F : Word → Prop) (n : ℕ) : ℕ :=
  {u : Word | F u ∧ u.length = n}.ncard

def tr : Letter := 0
def rt : Letter := 1
def sw : Letter := 2

lemma letters (i : Letter) : i = tr ∨ i = rt ∨ i = sw := by
  revert i
  decide

def symb (i : Letter) : G := if i = tr then T else if i = rt then R else S

@[simp] lemma symb_tr : symb tr = T := rfl
@[simp] lemma symb_rt : symb rt = R := rfl
@[simp] lemma symb_sw : symb sw = S := rfl

def run : Word → G
  | [] => 1
  | i :: v => symb i * run v

@[simp] lemma run_nil : run [] = 1 := rfl
@[simp] lemma run_cons (i : Letter) (v : Word) : run (i::v) = symb i * run v := rfl
@[simp] lemma run_one (i : Letter) : run [i] = symb i := by simp
@[simp] lemma run_cat (u v : Word) : run (u ++ v) = run u * run v := by
  induction u with
  | nil => simp
  | cons i u ih => simp [ih,mul_assoc]

def rep (i : Letter) (n : ℕ) : Word := List.replicate n i

@[simp] lemma rep_len (i : Letter) (n : ℕ) : (rep i n).length = n := List.length_replicate
@[simp] lemma rep_zero (i : Letter) : rep i 0 = [] := rfl
lemma rep_succ (i : Letter) (n : ℕ) : rep i (n+1) = i :: rep i n := rfl
lemma rep_add (i : Letter) (n m : ℕ) : rep i (n+m) = rep i n ++ rep i m :=
  List.replicate_add n m i
@[simp] lemma run_rep (i : Letter) (n : ℕ) : run (rep i n) = symb i ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [rep_succ,run_cons,ih,pow_succ']

def Tight (w : Word) : Prop := ∀ v, run v = run w → w.length ≤ v.length

lemma Tight.left {u v : Word} (h : Tight (u ++ v)) : Tight u := by
  intro x e
  simpa using h (x ++ v) (by simp [e])

lemma Tight.right {u v : Word} (h : Tight (u ++ v)) : Tight v := by
  intro x e
  simpa using h (u ++ x) (by simp [e])

lemma Tight.tail {i : Letter} {v : Word} (h : Tight (i::v)) : Tight v :=
  Tight.right (u := [i]) h

def Reach (x y : G) (r : ℝ) : Prop := ∃ w : Word, x*run w = y ∧ (w.length : ℝ) ≤ r

namespace Reach

variable {x y z : G} {r s : ℝ}

lemma refl (x : G) : Reach x x 0 := ⟨[],by simp⟩

lemma mono (h : Reach x y r) (e : r ≤ s) : Reach x y s := by
  obtain ⟨v,a,b⟩ := h
  exact ⟨v,a,b.trans e⟩

lemma trans (h : Reach x y r) (k : Reach y z s) : Reach x z (r+s) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := k
  exact ⟨u++v,by simp [mul_assoc],by simpa using add_le_add hu hv⟩

lemma left (h : Reach x y r) (g : G) : Reach (g*x) (g*y) r := by
  obtain ⟨w,e,m⟩ := h
  exact ⟨w,by rw [mul_assoc,e],m⟩

lemma ten (x : G) (i : Letter) (n : ℕ) : Reach x (x*(symb i)^n) n :=
  ⟨rep i n,by simp⟩

lemma cost (x : G) (w : Word) : Reach x (x*run w) w.length :=
  ⟨w,rfl,le_rfl⟩

lemma single (x : G) (i : Letter) : Reach x (x*symb i) 1 := ⟨[i],by simp⟩

lemma back (x : G) (i : Letter) : Reach (x*symb i) x 5 := by
  rcases letters i with rfl|rfl|rfl
  · exact ⟨[rt,rt,tr,rt,rt],by simp [←invT,mul_assoc],by norm_num⟩
  · exact ⟨[rt,rt,rt],by simp [←invR,mul_assoc],by norm_num⟩
  · exact ⟨[sw],by simp [mul_assoc,S_self],by norm_num⟩

lemma reverse_word (x : G) (w : Word) : Reach (x*run w) x (5*w.length) := by
  induction w generalizing x with
  | nil => simpa using refl x
  | cons i w ih =>
    rw [run_cons,←mul_assoc]
    exact ((ih _).trans (back x i)).mono (by simp; linarith)

lemma reverse (h : Reach x y r) : Reach y x (5*r) := by
  obtain ⟨w,rfl,e⟩ := h
  exact (reverse_word x w).mono (by linarith)

lemma bound {w : Word} (h : Reach x (x*run w) r) (hw : Tight w) : (w.length:ℝ) ≤ r := by
  obtain ⟨v,e,m⟩ := h
  exact le_trans (Nat.cast_le.mpr (hw v (mul_left_cancel e))) m

end Reach

def Clear (F : G → Letter → Prop) (x : G) (w : Word) : Prop :=
  ∀ u i v, w = u ++ i :: v → F (x*run u) i

namespace Clear

variable {F : G → Letter → Prop} {x : G} {u v : Word} {i : Letter}

lemma nil : Clear F x [] := by intro w j v h; simp at h

lemma head (h : Clear F x (i::v)) : F x i := by simpa using h [] i v rfl

lemma left (h : Clear F x (u ++ v)) : Clear F x u := by
  intro w j z e
  exact h w j (z++v) (by simp [e])

lemma right (h : Clear F x (u ++ v)) : Clear F (x*run u) v := by
  intro w j z e
  simpa [mul_assoc] using h (u++w) j z (by simp [e])

lemma tail (h : Clear F x (i::v)) : Clear F (x*symb i) v := by
  simpa using right (u := [i]) h

lemma cons (hi : F x i) (hv : Clear F (x*symb i) v) : Clear F x (i::v) := by
  rintro (_|⟨j,u⟩) k z h
  · simp at h
    obtain ⟨rfl,rfl⟩ := h
    simpa using hi
  · simp at h
    obtain ⟨rfl,h⟩ := h
    simpa [mul_assoc] using hv u k z h

lemma snoc (hu : Clear F x u) (hi : F (x*run u) i) : Clear F x (u++[i]) := by
  induction u generalizing x with
  | nil => exact cons (by simpa using hi) nil
  | cons k u ih =>
    exact cons hu.head (ih hu.tail (by simpa [mul_assoc] using hi))

end Clear

lemma clear_or_first (F : G → Letter → Prop) (x : G) (w : Word) :
    Clear F x w ∨ ∃ u i v, w = u ++ i::v ∧ Clear F x u ∧ ¬ F (x*run u) i := by
  induction w generalizing x with
  | nil => exact Or.inl Clear.nil
  | cons i w ih =>
    by_cases h : F x i
    · rcases ih (x*symb i) with p|⟨u,j,v,e,k,m⟩
      · exact Or.inl (Clear.cons h p)
      · exact Or.inr ⟨i::u,j,v,by simp [e],Clear.cons h k,by simpa [mul_assoc] using m⟩
    · exact Or.inr ⟨[],i,w,rfl,Clear.nil,by simpa⟩

lemma clear_or_last (F : G → Letter → Prop) (x : G) (w : Word) :
    Clear F x w ∨ ∃ u i v, w = u ++ i::v ∧ ¬ F (x*run u) i ∧ Clear F (x*run u*symb i) v := by
  induction w generalizing x with
  | nil => exact Or.inl Clear.nil
  | cons i w ih =>
    rcases ih (x*symb i) with p | ⟨u,j,v,e,k,m⟩
    · by_cases h : F x i
      · exact Or.inl (Clear.cons h p)
      · exact Or.inr ⟨[],i,w,rfl,by simpa,by simpa using p⟩
    · exact Or.inr ⟨i::u,j,v,by simp [e],by simpa [mul_assoc] using k,
        by simpa [mul_assoc] using m⟩

lemma clear_or_mid (F : G → Letter → Prop) (x : G) (w : Word) :
    Clear F x w ∨ ∃ u m i v, w = u ++ (m ++ i::v) ∧ Clear F x u ∧
      (∃ j, ¬ F (x*run u) j) ∧ ¬ F (x*run u*run m) i ∧
      Clear F (x*run u*run m*symb i) v := by
  rcases clear_or_first F x w with h|⟨u,j,y,e,k,p⟩
  · exact Or.inl h
  rcases clear_or_last F (x*run u) (j::y) with h|⟨m,i,v,a,b,c⟩
  · exact (p h.head).elim
  exact Or.inr ⟨u,m,i,v,by rw [e,a],k,⟨j,p⟩,b,c⟩


end
end GaussianRatio

/-! ## Shortlex representatives of transformations and points. A common split suffices to synchronize. -/

namespace GaussianRatio

noncomputable section

def point (w : Word) : Pt := ev (run w) (some 0)

lemma point_cat (u v : Word) : point (u ++ v) = ev (run u) (point v) := by
  rw [point,run_cat,ev_mul,point]

namespace Canon

abbrev precedes : Word → Word → Prop := List.Shortlex (· < ·)

lemma wf : WellFounded precedes :=
  List.Shortlex.wf (wellFounded_lt (α := Letter))

lemma tail {x y : Word} (h : List.Lex (· < ·) x y)
    (e : x.length = y.length) (z : Word) :
    List.Lex (· < ·) (x ++ z) (y ++ z) := by
  induction h with
  | nil => simp at e
  | cons _ ih => exact List.Lex.cons (ih (Nat.succ.inj e))
  | rel h => exact List.Lex.rel h

lemma right {x y : Word} (h : precedes x y) (z : Word) :
    precedes (x ++ z) (y ++ z) := by
  rcases List.shortlex_def.mp h with h | ⟨e,h⟩
  · exact List.Shortlex.of_length_lt (by simpa using h)
  · exact List.Shortlex.of_lex (by simpa using e) (tail h e z)

def least {α : Type} (f : Word → α) (w : Word) : Prop :=
  ∀ v, f v = f w → ¬ precedes v w

lemma unique {α : Type} {f : Word → α} {u v : Word}
    (p : least f u) (q : least f v) (e : f u = f v) : u = v :=
  Std.Trichotomous.trichotomous (r := precedes) u v (q u e) (p v e.symm)

lemma shortest {α : Type} {f : Word → α} {w : Word}
    (h : least f w) (v : Word) (e : f v = f w) : w.length ≤ v.length :=
  le_of_not_gt fun hlt => h v e (List.Shortlex.of_length_lt hlt)

end Canon

def L : Word → Prop := Canon.least run

def D : Word → Prop := Canon.least point

lemma d0 : D [] := fun _ _ => List.not_shortlex_nil_right

lemma d_l (u : Word) : D u → L u := by
  intro h v hv
  exact h v (by rw [point,point,hv])

lemma d_suf (u v : Word) : D (u ++ v) → D v := by
  intro h w e hw
  exact h (u ++ w) (by rw [point_cat,point_cat,e]) (List.Shortlex.append_left hw u)

lemma l_sub (u v w : Word) : L (u ++ v ++ w) → L v := by
  intro h x e hx
  exact h (u ++ x ++ w) (by simp only [run_cat,e])
    (Canon.right (List.Shortlex.append_left hx u) w)

lemma l_tight {u : Word} : L u → Tight u := fun h => Canon.shortest h

lemma l_uniq {u v : Word} : L u → L v → run u = run v → u = v :=
  fun p q e => Canon.unique p q e

lemma d_uniq {u v : Word} : D u → D v → point u = point v → u = v :=
  fun p q e => Canon.unique p q e

lemma l_of_unique {w : Word}
    (h : ∀ v, run v = run w → v.length ≤ w.length → v = w) : L w := by
  intro v e hv
  have hvl : v.length ≤ w.length := by
    rcases List.shortlex_def.mp hv with h | ⟨he,_⟩
    · exact h.le
    · exact he.le
  obtain rfl := h v e hvl
  exact irrefl _ hv

lemma d_min {w : Word} (h : D w) (v : Word)
    (e : point v = point w) : w.length ≤ v.length :=
  Canon.shortest h v e

lemma d_exists (w : Word) : ∃ v, D v ∧ point v = point w := by
  classical
  let S := {u : Word | point u = point w}
  have h : S.Nonempty := ⟨w,rfl⟩
  let v := Canon.wf.min S h
  have hv : point v = point w := Canon.wf.min_mem S h
  exact ⟨v,fun x e => Canon.wf.not_lt_min S (show x ∈ S from e.trans hv),hv⟩

lemma sync_of_split (M u w : Word) (hl : L (u ++ M)) (hd : D (M ++ w))
    (hs : ∀ v, D v → point v = point (u ++ M ++ w) →
      ∃ a b l r, v = a ++ b ∧ M = l ++ r ∧ run a = run (u ++ l) ∧
        point b = point (r ++ w)) : D (u ++ M ++ w) := by
  obtain ⟨v,hv,e⟩ := d_exists (u ++ M ++ w)
  obtain ⟨a,b,l,r,rfl,rfl,h₁,h₂⟩ := hs v hv e
  have ha := l_sub [] a b (by simpa only [List.nil_append] using d_l _ hv)
  have hu := l_sub [] (u ++ l) r (by simpa [List.append_assoc] using hl)
  have hr := d_suf l (r ++ w) (by rwa [← List.append_assoc])
  obtain rfl := l_uniq ha hu h₁
  obtain rfl := d_uniq (d_suf _ _ hv) hr h₂
  simpa [List.append_assoc] using hv

end

end GaussianRatio

/-! ## Euclidean descent using a swap and a suitable quarter-turn. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma best_rot (z : ℂ) : ∃ n : ℕ, n ≤ 3 ∧ (I^n*z).re ≤ -(2/3)*‖z‖ := by
  by_cases a : z.re ≤ -(2/3)*‖z‖
  · exact ⟨0,by decide,by simpa using a⟩
  by_cases b : -z.im ≤ -(2/3)*‖z‖
  · exact ⟨1,by decide,by simpa using b⟩
  by_cases c : -z.re ≤ -(2/3)*‖z‖
  · exact ⟨2,by decide,by simpa [I_sq] using c⟩
  refine ⟨3,by decide,?_⟩
  rw [pow_succ,I_sq,neg_one_mul,neg_mul,neg_re,I_mul_re,neg_neg]
  by_contra d
  have e := Complex.sq_norm z
  rw [normSq_apply] at e
  nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge a)) (sub_pos.mpr (lt_of_not_ge c)),
    mul_pos (sub_pos.mpr (lt_of_not_ge b)) (sub_pos.mpr (lt_of_not_ge d))]

lemma shrink (c d : ℂ) (h : 1 ≤ ‖c‖) (k : ‖c‖ ≤ ‖d‖) :
    ∃ n : ℕ, n ≤ 3 ∧ ‖c*I^n + d‖ + 1/6 ≤ ‖d‖ := by
  obtain ⟨n,hn,hz⟩ := best_rot (c*conj d)
  rw [←mul_assoc,mul_comm (I^n),Complex.norm_mul,norm_conj] at hz
  have e := normSq_add (c*I^n) d
  rw [map_mul,map_pow,normSq_I,one_pow,mul_one] at e
  simp only [←Complex.sq_norm] at e
  refine ⟨n,hn,?_⟩
  have m : ‖c*I^n+d‖ ^ 2 ≤ ‖d‖ ^ 2 - ‖d‖/3 := by
    nlinarith [mul_le_mul_of_nonneg_left k (norm_nonneg c),
      le_mul_of_one_le_left (norm_nonneg d) h]
  nlinarith [norm_nonneg (c*I^n+d)]

def score (g : G) : ℝ := ‖(mat g).c‖ + ‖(mat g).d‖

lemma score_eq (g : G) (X : Rep g.val) : score g = ‖X.c‖ + ‖X.d‖ := by
  obtain ⟨k,hk,_,_,hc,hd⟩ := (mat g).same X
  have m : ‖k‖ = 1 := by nlinarith [Complex.sq_norm k,norm_nonneg k]
  simp [score,hc,hd,Complex.norm_mul,m]

lemma score_S (g : G) : score (g*S) = score g := by
  rw [score_eq (g*S) ((mat g).prod smat)]
  simp [smat,Rep.prod,score,add_comm]

lemma rot_c (g : G) (n : ℕ) :
    ∃ X : Rep (g*R^n).val, X.c = (mat g).c*I^n ∧ X.d = (mat g).d := by
  induction n with
  | zero => rw [pow_zero,mul_one]; exact ⟨mat g,by simp⟩
  | succ n ih =>
    rw [pow_succ,←mul_assoc]
    obtain ⟨X,h,k⟩ := ih
    exact ⟨X.prod rmat,by simp [Rep.prod,rmat,pow_succ,h,k,mul_assoc]⟩

lemma reduce_ordered {g : G} (h : ¬ Aff g) (k : ‖(mat g).c‖ ≤ ‖(mat g).d‖) :
    ∃ y, Reach g y 4 ∧ score y + 1/6 ≤ score g := by
  obtain ⟨n,hn,hz⟩ := shrink (mat g).c (mat g).d
    ((mat g).lc.norm_ge (mt (aff_iff g (mat g)).mpr h)) k
  obtain ⟨X,u,v⟩ := rot_c g n
  refine ⟨g*R^n*T,((Reach.ten g rt n).trans (Reach.single _ tr)).mono ?_,?_⟩
  · have : (n:ℝ) ≤ 3 := by exact_mod_cast hn
    linarith
  · rw [score_eq _ (X.prod tmat)]
    simp only [Rep.prod,tmat,u,v,mul_one,mul_zero,add_zero]
    have z : ‖(mat g).c*I^n‖ = ‖(mat g).c‖ := by
      rw [Complex.norm_mul,Complex.norm_pow,norm_I,one_pow,mul_one]
    rw [z,score]
    linarith

lemma score_swap (g : G) (X : Rep g.val) :
    ‖(mat g).c‖ = ‖X.c‖ ∧ ‖(mat g).d‖ = ‖X.d‖ := by
  obtain ⟨k,hk,_,_,hc,hd⟩ := (mat g).same X
  have m : ‖k‖ = 1 := by nlinarith [Complex.sq_norm k,norm_nonneg k]
  simp [hc,hd,Complex.norm_mul,m]

lemma reduce_step (g : G) :
    (∃ y, Reach g y 1 ∧ Aff y) ∨ ∃ y, Reach g y 5 ∧ score y + 1/6 ≤ score g := by
  by_cases h : Aff g
  · exact Or.inl ⟨g,(Reach.refl _).mono zero_le_one,h⟩
  rcases le_total ‖(mat g).c‖ ‖(mat g).d‖ with k|k
  · obtain ⟨y,t,p⟩ := reduce_ordered h k
    exact Or.inr ⟨y,t.mono (by norm_num),p⟩
  by_cases m : Aff (g*S)
  · exact Or.inl ⟨g*S,Reach.single g sw,m⟩
  have e : ‖(mat (g*S)).c‖ ≤ ‖(mat (g*S)).d‖ := by
    obtain ⟨u,v⟩ := score_swap (g*S) ((mat g).prod smat)
    rw [u,v]
    simpa [Rep.prod,smat] using k
  obtain ⟨y,t,p⟩ := reduce_ordered m e
  rw [score_S] at p
  have r : Reach g (g*S) 1 := Reach.single g sw
  exact Or.inr ⟨y,(r.trans t).mono (by norm_num),p⟩

lemma reduce_aux (n : ℕ) (g : G) (e : 6*score g ≤ n) :
    ∃ y, Reach g y (5*(n:ℝ)+1) ∧ Aff y := by
  rcases reduce_step g with ⟨y,t,p⟩|⟨y,t,p⟩
  · exact ⟨y,t.mono (by linarith [Nat.cast_nonneg (α:=ℝ) n]),p⟩
  cases n with
  | zero =>
    have : 0 ≤ score y := add_nonneg (norm_nonneg _) (norm_nonneg _)
    simp at e
    linarith
  | succ n =>
    obtain ⟨z,m,u⟩ := reduce_aux n y (by push_cast at e; linarith)
    exact ⟨z,(t.trans m).mono (by push_cast; linarith),u⟩

lemma reduce_height {g : G} {r : ℕ} (h : 1 ≤ r) (k : rho g ≤ (r:ℝ)^2) :
    ∃ y, Reach g y (61*r) ∧ Aff y := by
  have a : score g ≤ 2*r := by
    rw [score]
    rw [rho,←Complex.sq_norm,←Complex.sq_norm] at k
    nlinarith [sq_nonneg (‖(mat g).c‖ - ‖(mat g).d‖),Nat.cast_nonneg (α := ℝ) r]
  have m : (1:ℝ) ≤ r := by exact_mod_cast h
  obtain ⟨y,t,p⟩ := reduce_aux (12*r) g (by push_cast; linarith)
  exact ⟨y,t.mono (by push_cast; linarith),p⟩


end
end GaussianRatio

/-! ## Short paths between low vertices and the loss of displacement on nonaffine steps. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma axis_decomp (a : ℤ) : ∃ (u : ℂ) (n : ℕ), Lat u ∧ normSq u = 1 ∧
    u*n = a ∧ (n:ℝ) = |(a:ℝ)| := by
  cases a with
  | ofNat n => exact ⟨1,n,lat1,by simp⟩
  | negSucc n => exact ⟨-1,n+1,lat1.neg,by simp [Int.negSucc_eq]; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) n])]; ring⟩

lemma ax_orient {x : G} {u v z : ℂ} (h : Ax x u z) (hv : Lat v) (p : normSq v = 1) :
    ∃ y, Reach x y 3 ∧ Ax y v z := by
  obtain ⟨n,e,rfl⟩ := unit_rot h.lu h.unit hv p
  exact ⟨x*R^n,(Reach.ten x rt n).mono (by exact_mod_cast e),h.right_R n⟩

lemma ax_move {x : G} {u v z : ℂ} (h : Ax x u z) (hv : Lat v) (p : normSq v = 1) (n : ℕ) :
    ∃ y, Reach x y (3+n) ∧ Ax y v (v*n+z) := by
  obtain ⟨y,t,a⟩ := ax_orient h hv p
  exact ⟨y*T^n,t.trans (Reach.ten _ tr n),a.right_T n⟩

lemma aff_dist {x y : G} (a : Aff x) (b : Aff y) :
    Reach x y (tax (pc y - pc x) + 9) := by
  obtain ⟨u,h⟩ := a.spec
  obtain ⟨v,k⟩ := b.spec
  have l : Lat (pc y - pc x) := by simpa [sub_eq_add_neg] using k.lv.add h.lv.neg
  obtain ⟨m,n,hm,hn⟩ := l
  obtain ⟨r,i,p,q,e,d⟩ := axis_decomp m
  obtain ⟨s,j,f,g,t,w⟩ := axis_decomp n
  obtain ⟨x₁,t₁,h₁⟩ := ax_move h p q i
  obtain ⟨x₂,t₂,h₂⟩ := ax_move h₁ (latI.mul f) (by simp [map_mul,g]) j
  have eq : I*s*j+(r*i+pc x) = pc y := by
    rw [mul_assoc,t,e,←add_assoc,←eq_sub_iff_add_eq]
    apply Complex.ext <;> simp [hm,hn]
  rw [eq] at h₂
  obtain ⟨x₃,t₃,h₃⟩ := ax_orient h₂ k.lu k.unit
  rw [h₃.ext k] at t₃
  refine ((t₁.trans t₂).trans t₃).mono ?_
  rw [tax,hm,hn,←d,←w]
  linarith

lemma tax_step (x : G) (i : Letter) : tax (pc (x*symb i)-pc x) ≤ 1 := by
  rcases letters i with rfl|rfl|rfl
  · exact tax_rT x
  · simp [pc_rR]
  · simp [pc_rS]

lemma f_step (x : G) (i : Letter) : |f (x*symb i)-f x| ≤ 1 := by
  rw [f,f,←sub_re]
  exact (tax_re _).trans (tax_step x i)

lemma tax_walk (x : G) (w : Word) : tax (pc (x*run w)-pc x) ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    rw [run_cons,←mul_assoc,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (tax_triangle _ (pc (x*symb i)) _).trans (add_le_add (ih _) (tax_step _ _))

lemma Reach.tax_le {x y : G} {r : ℝ} (h : Reach x y r) : tax (pc y-pc x) ≤ r := by
  obtain ⟨w,rfl,e⟩ := h
  exact (tax_walk _ _).trans e

lemma short_dist {x y : G} {r : ℕ} (h : 1 ≤ r) (p : rho x ≤ (r:ℝ)^2)
    (q : rho y ≤ (r:ℝ)^2) : Reach x y (tax (pc y-pc x) + 500*r) := by
  obtain ⟨a,t,u⟩ := reduce_height h p
  obtain ⟨b,k,v⟩ := reduce_height h q
  refine ((t.trans (aff_dist u v)).trans k.reverse).mono ?_
  have m := t.tax_le
  rw [tax_sub] at m
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast h
  linarith [k.tax_le,tax_triangle (pc b) (pc y) (pc a),tax_triangle (pc y) (pc x) (pc a)]

def Dry (g : G) (i : Letter) : Prop := i = tr → ¬ Aff g

def NoBack (g : G) (i : Letter) : Prop := i = tr → Aff g → f g ≤ f (g*T)

lemma dry_walk {x : G} {w : Word} (h : Clear Dry x w) :
    tax (pc (x*run w)-pc x) ≤ 3/4 * w.length := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    rw [run_cons,←mul_assoc,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    refine (tax_triangle _ (pc (x*symb i)) _).trans (add_le_add (ih h.tail) ?_)
    rcases letters i with rfl|rfl|rfl
    · rw [symb_tr]
      linarith [tax_norm (pc (x*T)-pc x),pc_jump_nonaff (h.head rfl)]
    · norm_num [pc_rR]
    · norm_num [pc_rS]

lemma near_aff_walk {x : G} {w : Word} (h : Clear NoBack x w) :
    tax (pc (x*run w)-pc x) + (f x - f (x*run w))/4 ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    rw [run_cons,←mul_assoc,List.length_cons,Nat.cast_add,Nat.cast_one]
    have m : tax (pc (x*symb i)-pc x) + (f x - f (x*symb i))/4 ≤ 1 := by
      rcases letters i with rfl|rfl|rfl
      · rw [symb_tr]
        by_cases hx : Aff x
        · linarith [tax_rT x,h.head rfl hx]
        · linarith [tax_norm (pc (x*T)-pc x),pc_jump_nonaff hx,(abs_le.mp (f_rT x)).1]
      · simp [f,pc_rR]
      · simp [f,pc_rS]
    linarith [ih h.tail,tax_triangle (pc (x*symb i*run w)) (pc (x*symb i)) (pc x)]

lemma aff_drop {x : G} {w : Word} (e : Tight w) (h : Clear NoBack x w)
    (a : Aff x) (b : Aff (x*run w)) : f x ≤ f (x*run w) + 36 := by
  linarith [near_aff_walk h,(aff_dist a b).bound e]

lemma dry_len {x : G} {w : Word} {r : ℕ} (e : Tight w) (h : Clear Dry x w)
    (p : 1 ≤ r) (a : rho x ≤ (r:ℝ)^2) (b : rho (x*run w) ≤ (r:ℝ)^2) :
    (w.length:ℝ) ≤ 2000*r := by
  linarith [dry_walk h,(short_dist p a b).bound e]


end
end GaussianRatio

/-! ## Dyadic variation bound and deletion of a backwards affine translation. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

def bill (r : ℝ) (x : G) (i : Letter) : ℝ :=
  min (tax (pc (x*symb i)-pc x)) (3 / r^2)

def meter (r : ℝ) : G → Word → ℝ
  | _, [] => 0
  | x, i::w => bill r x i + meter r (x*symb i) w

lemma meter_cat (r : ℝ) (x : G) (u v : Word) :
    meter r x (u++v) = meter r x u + meter r (x*run u) v := by
  induction u generalizing x with
  | nil => simp [meter]
  | cons i u ih => simp [meter,ih,mul_assoc,add_assoc]

lemma bill_nn (r : ℝ) (x : G) (i : Letter) : 0 ≤ bill r x i :=
  le_min (tax_nonneg _) (by positivity)

lemma meter_nn (r : ℝ) (x : G) (w : Word) : 0 ≤ meter r x w := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons i w ih => rw [meter]; exact add_nonneg (bill_nn _ _ _) (ih _)

lemma meter_le (r : ℝ) (x : G) (w : Word) :
    meter r x w ≤ (w.length : ℝ) * (3/r^2) := by
  induction w generalizing x with
  | nil => simp [meter]
  | cons i w ih =>
    rw [meter,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (ih _) (min_le_right _ _)

lemma meter_one (x : G) (w : Word) : tax (pc (x*run w)-pc x) ≤ meter 1 x w := by
  induction w generalizing x with
  | nil => simp [meter]
  | cons i w ih =>
    rw [meter,run_cons,←mul_assoc,add_comm,bill,min_eq_left (by linarith [tax_step x i])]
    exact (tax_triangle _ _ _).trans (add_le_add_left (ih _) _)

def High (r : ℝ) (g : G) (_i : Letter) : Prop := (2*r)^2 < rho g

lemma meter_far {x : G} {w : Word} {r : ℝ} (p : 0 < r) (h : Clear (High r) x w) :
    meter r x w ≤ meter (2*r) x w := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons i w ih =>
    rw [meter,meter]
    apply add_le_add _ (ih h.tail)
    refine le_min (min_le_left _ _) ((min_le_left _ _).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (show (2*r)^2 ≤ rho x from h.head.le) (tax_nonneg _)).trans ?_
    rcases letters i with rfl|rfl|rfl
    · exact tax_jump x
    · norm_num [pc_rR]
    · norm_num [pc_rS]

lemma meter_dyadic {x : G} {w : Word} (e : Tight w) (h : Clear Dry x w)
    (r : ℕ) (p : 1 ≤ r) :
    meter r x w ≤ meter (2*r) x w + 12003/r := by
  have hr : (1:ℝ) ≤ r := by exact_mod_cast p
  have pr : (0:ℝ) < r := by linarith
  rcases clear_or_mid (High r) x w with a|⟨u,m,i,v,rfl,a,⟨j,c⟩,d,b⟩
  · exact (meter_far pr a).trans (le_add_of_nonneg_right (by positivity))
  have c' : rho (x*run u) ≤ ((↑(2*r : ℕ) : ℝ))^2 := by
    push_cast
    exact not_lt.mp c
  have d' : rho (x*run u*run m) ≤ ((↑(2*r : ℕ) : ℝ))^2 := by
    push_cast
    exact not_lt.mp d
  have ml := dry_len e.right.left h.right.left (by omega) c' d'
  push_cast at ml
  rw [meter_cat,meter_cat _ _ m,meter,meter_cat (2*r),meter_cat _ _ m,meter]
  have low := meter_le r (x*run u) m
  have low' : bill r (x*run u*run m) i ≤ 3/(r:ℝ)^2 := min_le_right _ _
  have low'' : ((m.length:ℝ)+1) * (3/(r:ℝ)^2) ≤ 12003/r := by
    field_simp
    linarith
  linarith [meter_far pr a,meter_far pr b,meter_nn (2*r) (x*run u) m,
    bill_nn (2*r) (x*run u*run m) i]

lemma meter_bound {x : G} {w : Word} (e : Tight w) (h : Clear Dry x w)
    (p r : ℕ) (hr : 1 ≤ r) (hw : w.length ≤ r+p) :
    meter r x w ≤ 25000/r := by
  have pr : (0:ℝ) < r := by exact_mod_cast (show 0<r by omega)
  induction p generalizing r with
  | zero =>
    have u : (w.length:ℝ) ≤ r := by exact_mod_cast (show w.length ≤ r by omega)
    refine (meter_le _ _ _).trans ?_
    field_simp
    linarith
  | succ p ih =>
    have m := ih (2*r) (by omega) (by omega) (by positivity)
    push_cast at m
    refine (meter_dyadic e h r hr).trans ?_
    refine (add_le_add_left m _).trans ?_
    field_simp
    linarith

lemma dry_bound {x : G} {w : Word} (e : Tight w) (h : Clear Dry x w) :
    tax (pc (x*run w)-pc x) ≤ 25000 := by
  exact (meter_one _ _).trans (by simpa using meter_bound e h w.length 1 le_rfl (by omega))

lemma dry_req {x : G} {w : Word} (e : Tight w) (h : Clear Dry x w) :
    |f (x*run w)-f x| ≤ 25000 := by
  rw [f,f,←sub_re]
  exact (tax_re _).trans (dry_bound e h)

lemma wet {x : G} {i : Letter} (h : ¬ Dry x i) : Aff x := by
  by_contra p
  exact h (fun _ => p)

lemma no_back {x : G} {w : Word} (e : Tight w) (h : Clear NoBack x w) :
    f x ≤ f (x*run w) + 50037 := by
  rcases clear_or_mid Dry x w with r|⟨u,m,i,v,rfl,a,⟨j,c⟩,d,b⟩
  · linarith [(abs_le.mp (dry_req e r)).1]
  have z := aff_drop e.right.left h.right.left (wet c) (wet d)
  rw [run_cat,run_cat,run_cons,←mul_assoc,←mul_assoc,←mul_assoc]
  linarith [(abs_le.mp (dry_req e.left a)).1,
    (abs_le.mp (f_step (x*run u*run m) i)).1,(abs_le.mp (dry_req e.right.right.tail b)).1]

lemma del_bound (x : G) (w : Word) (e : Tight w)
    (p : ∀ v : Word, x*run v = T*(x*run w) → w.length+1 ≤ v.length) :
    f x ≤ f (x*run w) + 50037 := by
  apply no_back e
  rintro u i v rfl rfl h
  by_contra! k
  have d := f_minus h k
  have hs := p (u++v) (by
    rw [run_cat,run_cat,run_cons,symb_tr,←mul_assoc x,←mul_assoc x,
      ←mul_assoc (x*run u),←mul_assoc T,d])
  simp at hs

lemma forward_bound {w : Word} (h : Tight (tr::w)) :
    -50037 ≤ f (run w) := by
  have e := del_bound 1 w h.tail (fun v p =>
    by simpa using h v (by simpa using p))
  rw [one_mul,f_one] at e
  linarith

lemma rear_bound {w : Word} (h : Tight (w++[tr])) :
    f (run w)⁻¹ ≤ 50037 := by
  have e := del_bound (run w)⁻¹ w h.left (fun v p => by
    rw [inv_mul_cancel,mul_one,inv_mul_eq_iff_eq_mul] at p
    simpa using h v (by simpa using p))
  simpa using e


end
end GaussianRatio

/-! ## Chains of long translations followed by inversion, and changes of projection chart. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

def wt : Word → ℕ
  | [] => 0
  | i::v => (if i = tr then 1 else 0) + wt v

def fee : Word → ℕ
  | [] => 0
  | i::v => (if i = tr then 0 else 1) + fee v

@[simp] lemma wt_nil : wt [] = 0 := rfl
@[simp] lemma fee_nil : fee [] = 0 := rfl
@[simp] lemma wt_cat (a b : Word) : wt (a++b) = wt a + wt b := by
  induction a with
  | nil => simp
  | cons i a ih => simp [wt,ih,add_assoc]
@[simp] lemma fee_cat (a b : Word) : fee (a++b) = fee a + fee b := by
  induction a with
  | nil => simp
  | cons i a ih => simp [fee,ih,add_assoc]

lemma wt_fee (w : Word) : wt w + fee w = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases h : i = tr <;> simp [wt,fee,h] <;> omega

@[simp] lemma wt_rep (n : ℕ) : wt (rep tr n) = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [rep_succ,wt,ih,add_comm]

@[simp] lemma fee_rep (n : ℕ) : fee (rep tr n) = 0 := by
  have h := wt_fee (rep tr n)
  simpa using h

lemma rep_of_fee {w : Word} (h : fee w = 0) : w = rep tr w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases hi : i = tr
    · subst i
      simp [fee] at h
      rw [List.length_cons,rep_succ,←ih h]
    · simp [fee,hi] at h

lemma aff_of_fee {w : Word} (h : fee w = 0) : Aff (run w) := by
  rw [rep_of_fee h,run_rep,symb_tr]
  exact powT_inf _

lemma fee_one {w : Word} (h : fee w = 1) (k : ¬ Aff (run w)) :
    ∃ n m : ℕ, w = rep tr n ++ sw :: rep tr m := by
  induction w with
  | nil => simp at h
  | cons i w ih =>
    rcases letters i with rfl|rfl|rfl
    · simp [fee] at h
      have p : ¬ Aff (run w) := fun e => k (Aff.mul (g:=T) T_inf e)
      obtain ⟨n,m,u⟩ := ih h p
      exact ⟨n+1,m,by simp [rep_succ,u]⟩
    · simp [fee,show rt ≠ tr by decide] at h
      exact (k (Aff.mul (g:=R) R_inf (aff_of_fee h))).elim
    · simp [fee,show sw ≠ tr by decide] at h
      exact ⟨0,w.length,by rw [rep_zero,List.nil_append,←rep_of_fee h]⟩

abbrev Tile := {n : ℕ // 200200 ≤ n}
abbrev Chain := List Tile

lemma tile_ge (k : Tile) : (200200:ℝ) ≤ k.val := by exact_mod_cast k.property

def piece (k : Tile) : Word := rep tr k.val ++ [sw]

def line : Chain → Word
  | [] => []
  | k::c => piece k ++ line c

@[simp] lemma line_nil : line [] = [] := rfl
lemma line_cons (k : Tile) (c : Chain) : line (k::c) = piece k ++ line c := rfl
@[simp] lemma line_one (k : Tile) : line [k] = piece k := by simp [line_cons]
@[simp] lemma line_cat (a b : Chain) : line (a++b) = line a ++ line b := by
  induction a with
  | nil => simp
  | cons k a ih => simp [line_cons,ih]

@[simp] lemma run_piece (k : Tile) : run (piece k) = T^k.val*S := by simp [piece]
@[simp] lemma wt_piece (k : Tile) : wt (piece k) = k.val := by
  rw [piece,wt_cat,wt_rep]
  simp [wt,show sw ≠ tr by decide]
@[simp] lemma fee_piece (k : Tile) : fee (piece k) = 1 := by
  rw [piece,fee_cat,fee_rep]
  simp [fee,show sw ≠ tr by decide]

@[simp] lemma fee_line (c : Chain) : fee (line c) = c.length := by
  induction c with
  | nil => rfl
  | cons k c ih => simp [line_cons,ih,add_comm]

lemma f_S_nonneg (x : G) : 0 ≤ f (S*x) ↔ 0 ≤ f x := by
  rw [f_S_mul,le_div_iff₀ (rho_pos _),zero_mul]
  exact (mul_nonneg_iff_of_pos_right (rho_pos _))

lemma f_S_nonpos (x : G) : f (S*x) ≤ 0 ↔ f x ≤ 0 := by
  rw [f_S_mul,div_le_iff₀ (rho_pos _),zero_mul]
  constructor
  · intro p
    exact le_of_mul_le_mul_right (by simpa using p) (rho_pos x)
  · exact fun p => mul_nonpos_of_nonpos_of_nonneg p (rho_pos x).le

def next (k : Tile) (x : G) : G := (run (piece k))⁻¹ * x

def trail (c : Chain) (x : G) : G := (run (line c))⁻¹ * x

def edge (c : Chain) (x : G) : G := S * trail c x

@[simp] lemma trail_nil (x : G) : trail [] x = x := by simp [trail]
lemma trail_cons (k : Tile) (c : Chain) (x : G) :
    trail (k::c) x = trail c (next k x) := by
  simp [trail,line_cons,next,mul_assoc]
lemma trail_cat (a b : Chain) (x : G) :
    trail (a++b) x = trail b (trail a x) := by
  simp [trail,mul_assoc]
lemma edge_cons (k : Tile) (c : Chain) (x : G) :
    edge (k::c) x = edge c (next k x) := by rw [edge,trail_cons,edge]
lemma edge_cat (a b : Chain) (x : G) :
    edge (a++b) x = edge b (trail a x) := by rw [edge,trail_cat,edge]

lemma next_eq (k : Tile) (x : G) : next k x = S * ((T^k.val)⁻¹*x) := by
  rw [next,run_piece,mul_inv_rev,invS,mul_assoc]

lemma edge_snoc (c : Chain) (k : Tile) (x : G) :
    edge (c++[k]) x = (T^k.val)⁻¹ * trail c x := by
  rw [edge_cat,edge_cons,next_eq,edge,trail_nil,←mul_assoc,S_self,one_mul]

lemma edge_mul (c : Chain) (x y : G) : edge c (x*y) = edge c x * y := by
  simp [edge,trail,mul_assoc]

lemma trail_mul (c : Chain) (x y : G) : trail c (x*y) = trail c x * y := by
  simp [trail,mul_assoc]

lemma next_mul (k : Tile) (x y : G) : next k (x*y) = next k x * y := by
  simp [next,mul_assoc]

lemma next_nonpos (k : Tile) (x : G) : f (next k x) ≤ 0 ↔ f x ≤ k.val := by
  rw [next_eq,f_S_nonpos,f_invpowT,sub_nonpos]
lemma next_nonneg (k : Tile) (x : G) : 0 ≤ f (next k x) ↔ (k.val:ℝ) ≤ f x := by
  rw [next_eq,f_S_nonneg,f_invpowT,sub_nonneg]
lemma next_pos (k : Tile) (x : G) : 0 < f (next k x) ↔ (k.val:ℝ) < f x :=
  lt_iff_lt_of_le_iff_le (next_nonpos k x)
lemma next_neg (k : Tile) (x : G) : f (next k x) < 0 ↔ f x < k.val :=
  lt_iff_lt_of_le_iff_le (next_nonneg k x)

lemma next_near {k : Tile} {x : G} (h : f x ≤ (k.val:ℝ) - 1) : ‖pc (next k x)‖ ≤ 1 := by
  rw [next_eq]
  apply pc_S_le'
  rw [f_invpowT]
  exact le_trans (by linarith) (neg_le_abs _)

lemma leftmost {k : Tile} {c : Chain} {x : G} (h : -50039 ≤ f (edge (k::c) x)) :
    (k.val:ℝ)-50039 ≤ f x := by
  induction c generalizing k x with
  | nil =>
    rw [show [k] = [] ++ [k] by rfl,edge_snoc,trail_nil,f_invpowT] at h
    linarith
  | cons l c ih =>
    rw [edge_cons] at h
    have p := ih (k:=l) h
    have r := (next_nonneg k x).mp (by linarith [tile_ge l])
    linarith

lemma edge_inherit {a b : Chain} {x : G} (h : -50039 ≤ f (edge (a++b) x)) :
    -50039 ≤ f (edge a x) := by
  cases b with
  | nil => simpa using h
  | cons k c =>
    rw [edge_cat] at h
    have p := leftmost h
    have r := (f_S_nonneg (trail a x)).mpr (by linarith [tile_ge k])
    exact le_trans (by norm_num) r

lemma start_inherit (a : Chain) {x : G} (h : f x ≤ 50039) : f (trail a x) ≤ 50039 := by
  induction a generalizing x with
  | nil => simpa
  | cons k c ih =>
    rw [trail_cons]
    have r := (next_nonpos k x).mpr (by linarith [tile_ge k])
    exact ih (by linarith)


end
end GaussianRatio

/-! ## A clipped projection potential. Two charts can contribute at a crossing, at most one half each. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

def ramp (k : Tile) (x : ℝ) := min (k.val:ℝ) (max 0 x)

lemma ramp_nonneg (k : Tile) (x : ℝ) : 0 ≤ ramp k x :=
  le_min (Nat.cast_nonneg _) (le_max_left _ _)
lemma ramp_le (k : Tile) (x : ℝ) : ramp k x ≤ k.val := min_le_left _ _
lemma ramp_zero {k : Tile} {x : ℝ} (h : x ≤ 0) : ramp k x = 0 := by
  rw [ramp,max_eq_left h,min_eq_right (Nat.cast_nonneg _)]
lemma ramp_full {k : Tile} {x : ℝ} (h : (k.val:ℝ) ≤ x) : ramp k x = k.val :=
  min_eq_left (h.trans (le_max_right _ _))

lemma ramp_add {k : Tile} {x y a : ℝ} (p : 0 ≤ a) (h : y ≤ x+a) :
    ramp k y ≤ ramp k x + a := by
  rcases le_total (k.val:ℝ) x with q|q
  · rw [ramp_full q]
    exact (ramp_le _ _).trans (le_add_of_nonneg_right p)
  refine (min_le_right _ _).trans (max_le (add_nonneg (ramp_nonneg _ _) p) ?_)
  exact h.trans (by gcongr; exact le_min q (le_max_right _ _))

lemma wall_nonaff (x : G) (n : ℕ) (h : f x < n) (k : (n:ℝ) < f (x*T)) :
    ¬ Aff x := by
  intro hg
  obtain ⟨u,hx⟩ := hg.spec
  obtain ⟨m,_,e,_⟩ := hx.lv
  have r := (abs_le.mp (f_rT x)).2
  have a : f x = m := e
  have y : m < (n:ℤ) := by exact_mod_cast (show (m:ℝ) < n by linarith)
  have z : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ (n:ℤ) by omega)
  linarith

def pot : Chain → G → ℝ
  | [], _ => 0
  | k::c, x => ramp k (f x) + pot c (next k x)

lemma pot_nonneg (c : Chain) (x : G) : 0 ≤ pot c x := by
  induction c generalizing x with
  | nil => exact le_rfl
  | cons k c ih => rw [pot]; exact add_nonneg (ramp_nonneg _ _) (ih _)

lemma pot_zero (c : Chain) {x : G} (h : f x ≤ 0) : pot c x = 0 := by
  induction c generalizing x with
  | nil => rfl
  | cons k c ih =>
    rw [pot,ramp_zero h,zero_add]
    exact ih ((next_nonpos k x).mpr (h.trans (Nat.cast_nonneg _)))

lemma pot_head (c : Chain) {x : G} {a : ℝ} (ha : 0 ≤ a) (b : a ≤ 200200)
    (h : f x ≤ a) : pot c x ≤ a := by
  cases c with
  | nil => exact ha
  | cons k c =>
    rw [pot,pot_zero c ((next_nonpos k x).mpr (h.trans (b.trans (tile_ge k)))),add_zero]
    exact (min_le_right _ _).trans (max_le ha h)

lemma pot_full (c : Chain) {x : G} (h : 0 ≤ f (edge c x)) :
    pot c x = wt (line c) := by
  induction c generalizing x with
  | nil => simp [pot]
  | cons k c ih =>
    rw [edge_cons] at h
    have a : 0 ≤ f (next k x) := by
      cases c with
      | nil => simpa [edge,f_S_nonneg] using h
      | cons l c => linarith [leftmost (k:=l) (c:=c) (x:=next k x) (by linarith),tile_ge l]
    rw [pot,ramp_full ((next_nonneg k x).mp a),ih h,line_cons,wt_cat,wt_piece,Nat.cast_add]

lemma pot_end (c : Chain) {x : G} (h : -50039 ≤ f (edge c x)) :
    (wt (line c) : ℝ) - 50039 ≤ pot c x := by
  induction c generalizing x with
  | nil => norm_num [pot]
  | cons k c ih =>
    have a := leftmost h
    rw [edge_cons] at h
    rw [pot,line_cons,wt_cat,wt_piece,Nat.cast_add]
    cases c with
    | nil =>
      simp only [line_nil,wt_nil,Nat.cast_zero,add_zero,pot]
      exact le_min (by linarith) (a.trans (le_max_right _ _))
    | cons l c =>
      have t := leftmost h
      have p := (next_nonneg k x).mp (by linarith [tile_ge l])
      rw [ramp_full p]
      linarith [ih h]

lemma pot_small (c : Chain) {x : G} (h : f x ≤ 0) :
    pot c (x*T) ≤ 1 := pot_head c (by norm_num) (by norm_num)
      (by linarith [(abs_le.mp (f_rT x)).2])

lemma pot_stepT (c : Chain) (x : G) : pot c (x*T) ≤ pot c x + 1 := by
  induction c generalizing x with
  | nil => norm_num [pot]
  | cons k c ih =>
    rw [pot,pot,next_mul]
    by_cases a : (k.val:ℝ) ≤ f x
    · rw [ramp_full a]
      linarith [ih (next k x),ramp_le k (f (x*T))]
    by_cases b : f (x*T) ≤ k.val
    · have p := pot_zero c ((next_nonpos k (x*T)).mpr b)
      rw [next_mul] at p
      rw [p,add_zero]
      linarith [ramp_add (k:=k) (x:=f x) (y:=f (x*T)) (a:=1) zero_le_one
        (by linarith [(abs_le.mp (f_rT x)).2]),pot_nonneg c (next k x)]
    have hx := wall_nonaff x k.val (lt_of_not_ge a) (lt_of_not_ge b)
    have hy := wall_nonaff (next k x) 0
      (by rw [Nat.cast_zero,next_neg]; exact lt_of_not_ge a)
      (by rw [Nat.cast_zero,←next_mul,next_pos]; exact lt_of_not_ge b)
    have p : pot c (next k x*T) ≤ 1/2 := by
      apply pot_head c (by norm_num) (by norm_num)
      linarith [(next_neg k x).mpr (lt_of_not_ge a),(abs_le.mp (f_rT_nonaff hy)).2]
    have q : ramp k (f (x*T)) ≤ ramp k (f x) + 1/2 :=
      ramp_add (by norm_num) (by linarith [(abs_le.mp (f_rT_nonaff hx)).2])
    linarith [pot_nonneg c (next k x)]

lemma pot_step (c : Chain) (x : G) (i : Letter) :
    pot c (x*symb i) ≤ pot c x + (if i = tr then 1 else 0) := by
  by_cases h : i = tr
  · subst i
    simpa using pot_stepT c x
  have m (y : G) : f (y*symb i) = f y := by
    rcases letters i with p|rfl|rfl
    · contradiction
    · simp [f,pc_rR]
    · simp [f,pc_rS]
  simp only [if_neg h,add_zero]
  induction c generalizing x with
  | nil => exact le_rfl
  | cons k c ih =>
    rw [pot,pot,m,next_mul]
    exact add_le_add_right (ih _) _

lemma pot_walk (c : Chain) (x : G) (w : Word) :
    pot c (x*run w) ≤ pot c x + wt w := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    rw [run_cons,←mul_assoc,wt,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    exact (ih _).trans (by rw [←add_assoc]; exact add_le_add_left (pot_step c x i) _)


end
end GaussianRatio

/-! ## Reaching an affine visit, and rigidity between neighboring affine visits. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma f_tax (x : G) : |f x| ≤ tax (pc x) := tax_re _

lemma get_visit {x : G} {w : Word} (h : Tight w)
    (p : ‖pc x‖ ≤ 1) (q : 50000 ≤ f (x*run w)) :
    ∃ u v, w = u++v ∧ Aff (x*run u) ∧ tax (pc (x*run u)) ≤ 25002 := by
  have a : tax (pc x) ≤ 2 := by linarith [tax_norm (pc x)]
  rcases clear_or_first Dry x w with e|⟨u,i,v,rfl,m,k⟩
  · linarith [(abs_le.mp (f_tax x)).2,(abs_le.mp (dry_req h e)).2]
  refine ⟨u,i::v,rfl,wet k,?_⟩
  have b := dry_bound h.left m
  have t := tax_add (pc (x*run u)-pc x) (pc x)
  rw [sub_add_cancel] at t
  linarith

lemma get_last {x : G} {w : Word} (h : Tight w)
    (p : f x ≤ -50000) (q : ‖pc (x*run w)‖ ≤ 1) :
    ∃ u v, w = u++v ∧ Aff (x*run u) ∧ tax (pc (x*run u)) ≤ 25003 := by
  rcases clear_or_last Dry x w with e|⟨u,i,v,rfl,k,m⟩
  · linarith [(abs_le.mp (abs_re_le_norm (pc (x*run w)))).1,
      (abs_le.mp (dry_req h e)).2,show f (x*run w) = (pc (x*run w)).re from rfl]
  refine ⟨u,i::v,rfl,wet k,?_⟩
  rw [run_cat,run_cons,←mul_assoc,←mul_assoc] at q
  have b := dry_bound h.right.tail m
  let z := x*run u
  have a : tax (pc (z*symb i*run v)) ≤ 2 := by
    linarith [tax_norm (pc (z*symb i*run v))]
  have t := tax_add (pc z - pc (z*symb i*run v)) (pc (z*symb i*run v))
  rw [sub_add_cancel,tax_sub] at t
  linarith [tax_step z i,tax_triangle (pc (z*symb i*run v)) (pc (z*symb i)) (pc z)]

lemma peel {α : Type} {c : List α} (e : c ≠ []) : ∃ a k, c = a ++ [k] := by
  induction c using List.reverseRecOn with
  | nil => contradiction
  | append_singleton a k => exact ⟨a,k,rfl⟩

lemma edge_start {x : G} {c : Chain} (e : c ≠ []) (p : f x ≤ 50039) :
    f (edge c x) ≤ -50000 := by
  obtain ⟨a,k,rfl⟩ := peel e
  rw [edge_snoc,f_invpowT]
  linarith [start_inherit a p,tile_ge k]

lemma edge_end {x : G} {c : Chain} (e : c ≠ []) (p : -50039 ≤ f (edge c x)) :
    50000 ≤ f x := by
  cases c with
  | nil => contradiction
  | cons k c => linarith [leftmost p,tile_ge k]

lemma edge_shift (c : Chain) (x : G) : edge c x = (run (line c)*S)⁻¹ * x := by
  rw [edge,trail,mul_inv_rev,invS,mul_assoc]

lemma near_next {k : Tile} {x : G} (p : f x ≤ 50039) : ‖pc (next k x)‖ ≤ 1 :=
  next_near (by linarith [tile_ge k])

lemma near_prior {k : Tile} {c : Chain} {x : G} (p : -50039 ≤ f (edge (c++[k]) x)) :
    ‖pc (edge c x)‖ ≤ 1 := by
  rw [edge_snoc,f_invpowT] at p
  rw [edge]
  apply pc_S_le'
  exact le_trans (by linarith [tile_ge k]) (le_abs_self _)

lemma reach_next {x : G} {w : Word} {k : Tile} (e : Aff (next k (x*run w))) :
    ev (x*run w) none = some (k.val : ℂ) := by
  rw [next,aff_rel,run_piece,ev_mul _ S,S_inf,powT_fin,zero_add] at e
  exact e

lemma nonfee {x : G} {w : Word} {k : Tile} (ax : Aff x) (e : Aff (next k (x*run w))) :
    1 ≤ fee w := by
  have hn : ¬ Aff (run w) := fun h =>
    (show (some (k.val:ℂ) : Pt) ≠ none by simp) ((reach_next e).symm.trans (ax.mul h))
  exact Nat.one_le_iff_ne_zero.mpr (fun p => hn (aff_of_fee p))

lemma upward {x : G} {w : Word} {k : Tile} (ax : Aff x) (p : f x ≤ 50039)
    (e : Aff (next k (x*run w))) (h : fee w ≤ 1) :
    ∃ n m : ℕ, w = rep tr n ++ sw :: rep tr m ∧ x*T^n = T^k.val := by
  have hn : ¬ Aff (run w) := fun a =>
    (show (some (k.val:ℂ) : Pt) ≠ none by simp) ((reach_next e).symm.trans (ax.mul a))
  obtain ⟨n,m,rfl⟩ := fee_one (le_antisymm h (nonfee ax e)) hn
  obtain ⟨u,hx⟩ := ax.spec
  have eq := reach_next e
  rw [run_cat,run_rep,run_cons,run_rep,symb_tr,symb_sw,ev_mul,ev_mul,ev_mul,
    powT_inf,S_inf,powT_fin,zero_add,hx.value] at eq
  have z := Option.some.inj eq
  have r := congrArg Complex.re z
  simp only [add_re,mul_re,natCast_re,natCast_im,mul_zero,sub_zero] at r
  change (pc x).re ≤ 50039 at p
  have nu : 0 < u.re := by
    by_contra! a
    linarith [mul_nonpos_of_nonpos_of_nonneg a (Nat.cast_nonneg (α:=ℝ) n),tile_ge k]
  have hu : u = 1 := by
    rcases unit_options hx.lu hx.unit with a|a|a|a
    · exact a
    all_goals norm_num [a] at nu
  have a := hx.right_T n
  rw [z,hu] at a
  exact ⟨n,m,rfl,a.ext (Ax.axT _)⟩

lemma powT_inj {n m : ℕ} (e : T^n = T^m) : n = m := by
  have k : ev (T^n) (some 0) = ev (T^m) (some 0) := by rw [e]
  simpa [powT_fin] using k


end
end GaussianRatio

/-! ## A path with no exact split pays two non-translations per transition. A long crossing cannot afford this. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

def Hit (c : Chain) (x : G) (w : Word) : Prop :=
  ∃ (a : Chain) (k : Tile) (b : Chain) (u v : Word),
    c = a ++ k::b ∧ w = u++v ∧ x*run u = run (line a)*T^k.val

lemma hit_pre {c : Chain} {x : G} {u v : Word} (h : Hit c (x*run u) v) :
    Hit c x (u++v) := by
  obtain ⟨a,k,b,m,n,rfl,rfl,e⟩ := h
  exact ⟨a,k,b,u++m,n,rfl,List.append_assoc _ _ _ |>.symm,by rw [run_cat,←mul_assoc,e]⟩

lemma hit_post {c : Chain} {x : G} {u v : Word} (h : Hit c x u) :
    Hit c x (u++v) := by
  obtain ⟨a,k,b,m,n,rfl,rfl,e⟩ := h
  exact ⟨a,k,b,m,n++v,rfl,List.append_assoc _ _ _,e⟩

lemma hit_first {c : Chain} {k : Tile} {x : G} {u : Word} (v : Word)
    (e : x*run u = T^k.val) : Hit (k::c) x (u++v) :=
  ⟨[],k,c,u,v,rfl,rfl,by simpa⟩

lemma hit_cat {a b : Chain} {x : G} {w : Word} (h : Hit b (trail a x) w) :
    Hit (a++b) x w := by
  obtain ⟨d,k,c,u,v,rfl,rfl,e⟩ := h
  rw [trail,mul_assoc,inv_mul_eq_iff_eq_mul] at e
  exact ⟨a++d,k,c,u,v,(List.append_assoc _ _ _).symm,rfl,
    by rw [line_cat,run_cat,mul_assoc,e]⟩

lemma hit_extend {a : Chain} (b : Chain) {x : G} {w : Word} (h : Hit a x w) :
    Hit (a++b) x w := by
  obtain ⟨d,k,c,u,v,rfl,rfl,e⟩ := h
  exact ⟨d,k,c++b,u,v,by simp,rfl,e⟩

lemma miss_cost {x : G} {w : Word} {k : Tile} {c : Chain} (h : Tight w) (a : Aff x)
    (p : f x ≤ 50039) (q : -50039 ≤ f (edge (k::c) (x*run w)))
    (n : ¬ Hit (k::c) x w) : 2*c.length ≤ fee w := by
  induction c generalizing k x w with
  | nil => simp
  | cons l c ih =>
    rw [edge_cons,next_mul] at q
    have y := edge_end (List.cons_ne_nil l c) q
    obtain ⟨u,v,rfl,ax,m⟩ := get_visit h (near_next p) y
    rw [run_cat,←mul_assoc] at q
    have k1 : 2 ≤ fee u := by
      by_contra! t
      obtain ⟨r,s,e,d⟩ := upward (k:=k) (w:=u) a p (by rw [next_mul]; exact ax) (by omega)
      apply n
      rw [e,List.append_assoc]
      apply hit_first
      simpa using d
    have k2 : 2*c.length ≤ fee v := by
      apply ih h.right ax (by linarith [(abs_le.mp (f_tax (next k x*run u))).2]) q
      intro z
      apply n
      apply hit_pre
      apply hit_cat (a:=[k]) (b:=l::c)
      simpa [trail,next,mul_assoc] using z
    rw [fee_cat,List.length_cons]
    omega

lemma toll_bound {c : Chain} {x : G} {w : Word}
    (h : Tight w) (a : Aff x) (p : tax (pc x) ≤ 25002)
    (b : Aff (edge c (x*run w))) (q : tax (pc (edge c (x*run w))) ≤ 25003) :
    fee w ≤ c.length + 125070 := by
  let y := x*run w
  have a1 : Aff 1 := rfl
  have r1 : Reach x 1 25011 := by
    refine (aff_dist a a1).mono ?_
    rw [pc_one,zero_sub,tax_neg]
    linarith
  have r2 : Reach 1 (run (line c)) (line c).length := by
    simpa using Reach.cost 1 (line c)
  have r3 : Reach (run (line c)) (run (line c)*S) 1 := Reach.single _ sw
  have r4 : Reach (run (line c)*S) y 25012 := by
    have k := (aff_dist a1 b).left (run (line c)*S)
    rw [edge_shift,mul_one,mul_inv_cancel_left,pc_one,sub_zero] at k
    rw [edge_shift] at q
    exact k.mono (by linarith)
  have d : (w.length:ℝ) ≤ (line c).length + (50024:ℝ) := by
    have z := (((r1.trans r2).trans r3).trans r4).bound h
    linarith
  have wp : (wt (line c) : ℝ) ≤ wt w + (75041:ℝ) := by
    have hp := pot_head c (x:=x) (a:=25002) (by norm_num) (by norm_num)
      (by linarith [(abs_le.mp (f_tax x)).2])
    have hq := pot_end c (x:=x*run w)
      (by linarith [(abs_le.mp (f_tax (edge c (x*run w)))).1])
    linarith [pot_walk c x w]
  have r : w.length ≤ (line c).length + 50024 := by exact_mod_cast d
  have s : wt (line c) ≤ wt w + 75041 := by exact_mod_cast wp
  have u := wt_fee (line c)
  rw [fee_line] at u
  have t := wt_fee w
  omega

lemma hit_core {x : G} {w : Word} {c : Chain} (h : Tight w) (l : 150000 ≤ c.length)
    (p : ‖pc x‖ ≤ 1) (q : ‖pc (edge c (x*run w))‖ ≤ 1) :
    Hit c x w := by
  have ne : c ≠ [] := by intro e; simp [e] at l
  have m : -50039 ≤ f (edge c (x*run w)) := by
    rw [f]
    linarith [(abs_le.mp (abs_re_le_norm (pc (edge c (x*run w))))).1]
  obtain ⟨u,v,rfl,ax,a⟩ := get_visit h p (edge_end ne m)
  have e := edge_start (x:=x*run u) ne (by linarith [(abs_le.mp (f_tax (x*run u))).2])
  rw [run_cat,←mul_assoc,edge_mul] at q
  obtain ⟨s,t,rfl,bx,b⟩ := get_last h.right e q
  rw [←edge_mul] at bx b
  have k := toll_bound h.right.left ax a bx b
  apply hit_pre
  apply hit_post
  by_contra n
  cases c with
  | nil => contradiction
  | cons r c =>
    have j := miss_cost h.right.left ax (by linarith [(abs_le.mp (f_tax (x*run u))).2])
      (k:=r) (c:=c)
      (by linarith [(abs_le.mp (f_tax (edge (r::c) (x*run u*run s)))).1]) n
    rw [List.length_cons] at l k
    omega

lemma hit_long {x : G} {w : Word} {c : Chain} (h : Tight w) (l : 150002 ≤ c.length)
    (p : f x ≤ 50039) (q : -50039 ≤ f (edge c (x*run w))) :
    Hit c x w := by
  cases c with
  | nil => simp at l
  | cons k c =>
    obtain ⟨a,j,rfl⟩ := peel (c:=c) (by intro z; simp [z] at l)
    rw [edge_cons,next_mul] at q
    have r := near_prior q
    simp only [List.length_cons,List.length_append,List.length_nil] at l
    have m := hit_core (x:=next k x) (c:=a) h (by omega) (near_next p) r
    apply hit_cat (a:=[k]) (b:=a++[j])
    simpa [trail,next] using hit_extend [j] m


end
end GaussianRatio

/-! ## Pure chains are the unique shortest words for their transformations. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma l_exists (w : Word) : ∃ v, L v ∧ run v = run w := by
  classical
  let A := {u : Word | run u = run w}
  have h : A.Nonempty := ⟨w,rfl⟩
  let v := Canon.wf.min A h
  have hv : run v = run w := Canon.wf.min_mem A h
  exact ⟨v,fun x e => Canon.wf.not_lt_min A (show x ∈ A from e.trans hv),hv⟩

lemma seek_next {x : G} {w : Word} {k : Tile} {c : Chain}
    (h : Tight w) (p : f x ≤ 50039) (e : x*run w = run (line (k::c))) :
    ∃ u v, w = u++v ∧ Aff (next k (x*run u)) ∧ f (next k (x*run u)) ≤ 50039 := by
  have z : next k (x*run w) = run (line c) := by
    rw [e,line_cons,run_cat,next,inv_mul_cancel_left]
  by_cases ne : c = []
  · simp [ne] at z
    refine ⟨w,[],(List.append_nil _).symm,?_,?_⟩
    · rw [z]; exact rfl
    · rw [z,f_one]; norm_num
  have m : 50000 ≤ f (next k x*run w) := by
    rw [←next_mul,z]
    apply edge_end ne
    simp [edge,trail]
  obtain ⟨u,v,rfl,a,t⟩ := get_visit h (near_next p) m
  rw [←next_mul] at a t
  exact ⟨u,v,rfl,a,by linarith [(abs_le.mp (f_tax (next k (x*run u)))).2]⟩

lemma chain_fee {x : G} {w : Word} {c : Chain} (h : Tight w)
    (p : f x ≤ 50039) (a : Aff x) (e : x*run w = run (line c)) :
    c.length ≤ fee w := by
  induction c generalizing x w with
  | nil => simp
  | cons k c ih =>
    obtain ⟨u,v,rfl,b,q⟩ := seek_next h p e
    have m := nonfee a b
    have t : next k (x*run u)*run v = run (line c) := by
      rw [←next_mul,mul_assoc,←run_cat,e,line_cons,run_cat,next,inv_mul_cancel_left]
    have r := ih h.right q b t
    rw [fee_cat,List.length_cons]
    omega

lemma chain_rigid {w : Word} {c : Chain} (h : Tight w)
    (e : run w = run (line c)) (t : fee w ≤ c.length) : w = line c := by
  induction c generalizing w with
  | nil =>
    have z : fee w = 0 := by simpa using t
    have k : T^w.length = T^0 := by
      rw [rep_of_fee z,run_rep,symb_tr] at e
      simpa using e
    have m := powT_inj k
    simpa using List.eq_nil_of_length_eq_zero m
  | cons k c ih =>
    obtain ⟨u,v,rfl,b,q⟩ := seek_next (x:=1) (k:=k) (c:=c) h (by simp) (by simpa using (show run w = run (line (k::c)) from e))
    have f1 : next k (1*run u)*run v = run (line c) := by
      rw [←next_mul,one_mul,←run_cat,e,line_cons,run_cat,next,inv_mul_cancel_left]
    have r := chain_fee h.right q b f1
    rw [fee_cat,List.length_cons] at t
    obtain ⟨n,m,rfl,eq⟩ := upward (x:=1) (by exact rfl) (by simp) b (by omega)
    rw [one_mul] at eq
    obtain rfl := powT_inj eq
    have z : rep tr k.val ++ sw :: rep tr m ++ v = piece k ++ (rep tr m ++ v) := by
      simp [piece]
    rw [z] at h e ⊢
    rw [line_cons,run_cat (piece k),run_cat (piece k)] at e
    have f2 := mul_left_cancel e
    have b' : fee (rep tr m ++ v) ≤ c.length := by
      rw [fee_cat,fee_rep]
      rw [fee_cat,fee_rep,fee,fee_rep,if_neg (show sw ≠ tr by decide)] at t
      omega
    rw [ih h.right f2 b',line_cons]

lemma chain_le {w : Word} {c : Chain} (h : Tight w)
    (e : run w = run (line c)) : w = line c := by
  have p := pot_walk c 1 w
  rw [one_mul,e,pot_zero c (x:=1) (by simp),zero_add,
    pot_full c (by simp [edge,trail])] at p
  have s : wt (line c) ≤ wt w := by exact_mod_cast p
  have t := h (line c) e.symm
  have y := wt_fee (line c)
  rw [fee_line] at y
  exact chain_rigid h e (by have := wt_fee w; omega)

lemma chain_L (c : Chain) : L (line c) := by
  obtain ⟨w,h,e⟩ := l_exists (line c)
  rwa [←chain_le (l_tight h) e]

lemma chain_unique {w : Word} {c : Chain} (e : run w = run (line c))
    (l : w.length ≤ (line c).length) : w = line c :=
  chain_le (fun v p => l.trans (l_tight (chain_L _) v (p.trans e))) e


end
end GaussianRatio

/-! ## Two flanking splits force the entire intervening chain to appear literally. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma middle_unique {c : Chain} {w u v z : Word}
    (e : line c = u ++ w ++ v) (h : Tight z) (m : run z = run w) : z = w := by
  have d : u++z++v = line c := by
    apply chain_unique
    · rw [e,run_cat,run_cat,run_cat,run_cat,m]
    · rw [e]
      simp only [List.length_append]
      have a := h w m.symm
      omega
  rw [e] at d
  exact List.append_cancel_left (List.append_cancel_right d)

lemma hit_cut {x : G} {c : Chain} {w : Word} (h : Hit c x w) :
    ∃ a b u v : Word, line c = a++b ∧ w = u++v ∧
      x*run u = run a ∧ f (trail c (x*run u)) ≤ 50039 := by
  obtain ⟨d,k,e,u,v,rfl,rfl,z⟩ := h
  refine ⟨line d++rep tr k.val,sw::line e,u,v,?_,rfl,?_,?_⟩
  · simp [line_cons,piece]
  · simp [z]
  · have o : trail d (run (line d)*T^k.val) = T^k.val := by rw [trail,inv_mul_cancel_left]
    rw [z,trail_cat,o,trail_cons,next_eq,
      inv_mul_cancel,mul_one]
    exact start_inherit e (by simp)

lemma flank {x : G} {w : Word} {a b c : Chain}
    (h : Tight w) (l : 150002 ≤ a.length) (r : 150002 ≤ c.length)
    (p : f x ≤ 50039) (q : -50039 ≤ f (edge (a++b++c) (x*run w))) :
    ∃ u χ ξ z v : Word, line a = χ++ξ ∧ x*run u = run χ ∧
      w = u++ξ++line b++z++v := by
  have q1 := edge_inherit (edge_inherit q)
  obtain ⟨χ,ξ,u,y,e,rfl,d,s⟩ := hit_cut (hit_long h l p q1)
  have p' : f (trail (a++b) (x*run u)) ≤ 50039 := by
    rw [trail_cat]
    exact start_inherit b s
  rw [run_cat,←mul_assoc,edge_cat,trail_mul] at q
  obtain ⟨z,t,m,v,f1,rfl,k,_⟩ := hit_cut (hit_long h.right r p' q)
  have k' : run m = run (ξ++line b++z) := by
    rw [←trail_mul,trail,inv_mul_eq_iff_eq_mul,line_cat,run_cat,e,run_cat,d] at k
    have t : run χ * run m = run χ * run (ξ++line b++z) := by
      simpa [mul_assoc] using k
    exact mul_left_cancel t
  have mv : m = ξ++line b++z := by
    refine middle_unique (c:=a++b++c) (u:=χ) (v:=t) ?_ h.right.left k'
    simp [e,f1]
  exact ⟨u,χ,ξ,z,v,e,d,by simp [mv]⟩


end
end GaussianRatio

/-! ## The synchronizing property for point words, including the finite endpoint condition. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma line_starts {c : Chain} (e : c ≠ []) : ∃ v, line c = tr::v := by
  cases c with
  | nil => contradiction
  | cons k c =>
    obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero (show k.val ≠ 0 by have := k.property; omega)
    exact ⟨(rep tr j ++ [sw]) ++ line c,by simp [line_cons,piece,h,rep_succ]⟩

lemma line_ends {c : Chain} (e : c ≠ []) : ∃ v, line c = v ++ [tr,sw] := by
  obtain ⟨a,k,rfl⟩ := peel e
  obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero (show k.val ≠ 0 by have := k.property; omega)
  refine ⟨line a ++ rep tr j,?_⟩
  rw [line_cat,line_one,piece,h,←Nat.add_one,rep_add]
  simp [rep_succ]

lemma l_left {u v : Word} (h : L (u++v)) : L u :=
  l_sub [] u v (by simpa using h)
lemma l_right {u v : Word} (h : L (u++v)) : L v :=
  l_sub u v [] (by simpa using h)

lemma initial_L {u : Word} {c : Chain} (e : c ≠ []) (h : L (u++line c)) :
    f (run u)⁻¹ ≤ 50039 := by
  obtain ⟨v,hv⟩ := line_starts e
  rw [hv] at h
  have p : L ((u++[tr])++v) := by simpa using h
  have q := rear_bound (l_tight (l_left p))
  linarith

lemma terminal_L {w : Word} {c : Chain} (e : c ≠ []) (h : L (line c++w)) :
    -50037 ≤ f (S*run w) := by
  obtain ⟨v,hv⟩ := line_ends e
  rw [hv,List.append_assoc] at h
  have p : Tight (tr::sw::w) := l_tight (l_right h)
  simpa using forward_bound p

lemma terminal_D {w : Word} {c : Chain} (e : c ≠ []) (h : D (line c++w)) :
    ev (S*run w) (some 0) ≠ none := by
  obtain ⟨v,hv⟩ := line_ends e
  rw [hv,List.append_assoc] at h
  have p : D (tr::sw::w) := d_suf v _ h
  intro y
  have k : point (sw::w) = point (tr::sw::w) := by
    rw [point,point,run_cons tr,run_cons sw,symb_tr,symb_sw,ev_mul T,y,T_inf]
  have b := d_min p _ k
  simp at b

lemma edge_same {u v w : Word} {c : Chain} (e : point v = point (u++line c++w)) :
    ev (edge c ((run u)⁻¹*run v)) (some 0) = ev (S*run w) (some 0) := by
  rw [point,point,run_cat,run_cat] at e
  rw [edge,trail,ev_mul,ev_mul,ev_mul,e,ev_mul,ev_mul,ev_inv,ev_inv,ev_mul]

lemma sync {c : Chain} (l : 150002 ≤ c.length)
    (u w : Word) (hu : L (u++line c)) (hw : D (line c++w)) : D (u++line c++w) := by
  have ne : c ≠ [] := by intro e; simp [e] at l
  apply sync_of_split _ _ _ hu hw
  intro v h e
  have p := initial_L ne hu
  have q := terminal_L ne (d_l _ hw)
  have r := f_same (edge_same e) (terminal_D ne hw)
  obtain ⟨a,b,x,y,z,rfl,k,_⟩ := hit_cut (hit_long (l_tight (d_l _ h)) l p (by linarith))
  rw [inv_mul_eq_iff_eq_mul] at k
  refine ⟨x,y,a,b,rfl,z,by rw [run_cat,k],?_⟩
  rw [z,point_cat,k] at e
  apply ev_inj (run u * run a)
  convert e using 1
  simp [point_cat,ev_mul]

lemma embedded {v u w : Word} {c : Chain} (e : c ≠ []) (h : L v)
    (k : v = u++line c++w) :
    f (run u)⁻¹ ≤ 50039 ∧ -50039 ≤ f (edge c ((run u)⁻¹*run v)) := by
  subst v
  refine ⟨initial_L e (l_left h),?_⟩
  rw [List.append_assoc] at h
  have p := terminal_L e (l_right h)
  rw [List.append_assoc,run_cat,inv_mul_cancel_left,edge,trail,run_cat,inv_mul_cancel_left]
  linarith

lemma only_T (n : ℕ) : L (rep tr n) := by
  let k : Tile := ⟨n+200200,by omega⟩
  have h := chain_L [k]
  rw [line_one,piece,show k.val=n+200200 from rfl,rep_add] at h
  exact l_left (l_left h)


end
end GaussianRatio

/-! ## Coding and protection of the cut: cancelling a short tail leaves a positive potential. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma choose_left (u : Word) :
    ∃ a : Word, (a=[] ∨ a=[sw]) ∧ f (run (u++a))⁻¹ ≤ 50039 := by
  by_cases h : ‖pc (run u)⁻¹‖ ≤ 1
  · refine ⟨[],Or.inl rfl,?_⟩
    rw [List.append_nil,f]
    linarith [(abs_le.mp (abs_re_le_norm (pc (run u)⁻¹))).2]
  · refine ⟨[sw],Or.inr rfl,?_⟩
    rw [run_cat,run_one,symb_sw,mul_inv_rev,invS,f]
    linarith [(abs_le.mp (abs_re_le_norm (pc (S*(run u)⁻¹)))).2,
      pc_S_le (le_of_not_ge h)]

lemma choose_right (v : Word) :
    ∃ (b : Word) (z : ℂ), (b=[] ∨ b=[sw]) ∧
      ev (S*run (b++v)) (some 0) = some z ∧ ‖z‖ ≤ 1 := by
  cases e : ev (run v) (some 0) with
  | none => exact ⟨[],0,Or.inl rfl,by simp [ev_mul,e]⟩
  | some z =>
    by_cases h : ‖z‖ ≤ 1
    · refine ⟨[sw],z,Or.inr rfl,?_,h⟩
      rw [run_cat,run_one,symb_sw,←mul_assoc,S_self,one_mul,e]
    have p : z ≠ 0 := by intro y; simp [y] at h
    refine ⟨[],z⁻¹,Or.inl rfl,?_,?_⟩
    · rw [List.nil_append,ev_mul,e,S_fin p]
    · have n1 : ‖(1:ℂ)‖ = 1 := by
        have r := Complex.sq_norm 1
        rw [map_one] at r
        nlinarith [norm_nonneg (1:ℂ)]
      rw [←one_div,Complex.norm_div,n1]
      exact div_le_one_of_le₀ (le_of_not_ge h) (norm_nonneg _)

lemma wt_big (c : Chain) : 200200*c.length ≤ wt (line c) := by
  induction c with
  | nil => simp
  | cons k c ih =>
    rw [line_cons,wt_cat,wt_piece,List.length_cons]
    have h := k.property
    omega

lemma transfer {a : Chain} {x : G} {u : Word} (l : 150002 ≤ a.length)
    (p : u.length ≤ (line a).length + 1)
    (q : -50039 ≤ f (edge (a++a) (x*run u))) : 0 ≤ f (S*x) := by
  rw [f_S_nonneg]
  by_contra! r
  have j := pot_walk (a++a) x u
  rw [pot_zero _ r.le,zero_add] at j
  have i := pot_end _ q
  have k : wt (line (a++a)) ≤ wt u + 50039 := by
    exact_mod_cast (show (wt (line (a++a)):ℝ) ≤ wt u + 50039 by linarith)
  rw [line_cat,wt_cat] at k
  have b := wt_fee (line a)
  rw [fee_line] at b
  have d := wt_fee u
  have t := wt_big a
  omega

lemma no_earlier {a m : Chain} {γ u z : Word}
    (l : 150002 ≤ a.length) (h : L γ) (g : L u)
    (avoid : Avoid (line m) u) (short : z.length ≤ (line a).length+1)
    (e : run γ = run u * run z) :
    Avoid (line (a++m++a++(a++a))) γ := by
  intro α β k
  have ne : a++m++a++(a++a) ≠ [] := by
    intro y
    have t := congrArg List.length y
    simp only [List.length_append,List.length_nil] at t
    omega
  obtain ⟨p,q⟩ := embedded ne h k
  rw [e,←mul_assoc,edge_cat,trail_mul] at q
  have j := transfer l short q
  have r : -50039 ≤ f (edge (a++m++a) ((run α)⁻¹*run u)) :=
    le_trans (by norm_num) j
  obtain ⟨s,_,ξ,t,v,_,_,d⟩ := flank (l_tight g) l l p r
  exact avoid (s++ξ) (t++v) (by simpa [List.append_assoc] using d)

lemma encoded (a m : Chain) (l : 150002 ≤ a.length)
    (u v : Word) (g : L u) (avoid : Avoid (line m) u) (_hv : D v) :
    let V := line (a++m++a++(a++a))
    ∃ A B γ χ ξ β z : Word,
      (A=[] ∨ A=[sw]) ∧ (B=[] ∨ B=[sw]) ∧ D z ∧
      point z = point (u++A++(line a++V++line a)++B++v) ∧
      line a = χ++ξ ∧ run γ = run (u++A++χ) ∧
      z = γ++ξ++V++β ∧ Avoid V γ := by
  intro V
  let mid := a++m++a++(a++a)
  let whole := a++mid++a
  obtain ⟨A,ha,p⟩ := choose_left u
  obtain ⟨B,b,hb,eb,nb⟩ := choose_right v
  obtain ⟨z,hz,ez⟩ := d_exists (u++A++line whole++(B++v))
  have t := (edge_same ez).trans eb
  have q : -50039 ≤ f (edge whole ((run (u++A))⁻¹*run z)) := by
    linarith [(abs_le.mp (f_near t)).1,(abs_le.mp (abs_re_le_norm b)).1]
  obtain ⟨γ,χ,ξ,y,w,zu,ru,de⟩ := flank (a:=a) (b:=mid) (c:=a)
    (l_tight (d_l _ hz)) l l p q
  rw [inv_mul_eq_iff_eq_mul] at ru
  have hγ : L γ := by
    have e := d_l _ hz
    rw [de] at e
    exact l_left (l_left (l_left (l_left e)))
  have sh : (A++χ).length ≤ (line a).length+1 := by
    have k : A.length ≤ 1 := by rcases ha with rfl|rfl <;> simp
    rw [List.length_append,zu,List.length_append]
    omega
  refine ⟨A,B,γ,χ,ξ,y++w,z,ha,hb,hz,?_,zu,?_,?_,?_⟩
  · rw [ez]
    simp [whole,mid,V]
  · rw [run_cat,ru]
  · rw [de,List.append_assoc]
  · exact no_earlier l hγ g avoid sh (by rw [ru,run_cat,run_cat,mul_assoc])


end
end GaussianRatio

/-! ## Bounded ambiguity via the location of the first occurrence of the intervening word. -/

namespace GaussianRatio

noncomputable section

namespace Coding

structure Data where
  A : Word
  B : Word
  cut : Word
  left : Word
  right : Word
  rest : Word
  out : Word

def Good (P V u v : Word) (p : Data) : Prop :=
  (p.A = [] ∨ p.A = [sw]) ∧ (p.B = [] ∨ p.B = [sw]) ∧ D p.out ∧
  point p.out = point (u ++ p.A ++ (P ++ V ++ P) ++ p.B ++ v) ∧
  P = p.left ++ p.right ∧ run p.cut = run (u ++ p.A ++ p.left) ∧
  p.out = p.cut ++ p.right ++ V ++ p.rest ∧ Avoid V p.cut

abbrev Label (P V : Word) :=
  Bool × Bool × Fin (P.length + 1) × Fin (P.length + V.length + 1)

def label (P V : Word) (p : Data) : Label P V :=
  (decide (p.A = []), decide (p.B = []),
    ⟨p.left.length % (P.length + 1), Nat.mod_lt _ (by omega)⟩,
    ⟨p.cut.length % (P.length + V.length + 1), Nat.mod_lt _ (by omega)⟩)

lemma option_length {w : Word} (h : w = [] ∨ w = [sw]) : w.length ≤ 1 := by
  rcases h with rfl | rfl <;> decide

lemma option_eq {a b : Word} (ha : a = [] ∨ a = [sw]) (hb : b = [] ∨ b = [sw])
    (e : decide (a = []) = decide (b = [])) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

lemma short_mod {m n k : ℕ} (h : m % k = n % k) (hl : m < n+k) (hr : n < m+k) :
    m = n := by
  have a := Nat.mod_add_div m k
  have b := Nat.mod_add_div n k
  rcases lt_trichotomy (m/k) (n/k) with u | u | u
  · have t := Nat.mul_le_mul_left k (show m/k+1 ≤ n/k by omega)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  · rw [u] at a
    omega
  · have t := Nat.mul_le_mul_left k (show n/k+1 ≤ m/k by omega)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega

/-- Two valid cut positions of the same output lie in a bounded window:
the later cut must not contain the earlier copy of V. -/
lemma cut_lt {P V u v x y : Word} {p q : Data}
    (hp : Good P V u v p) (hq : Good P V x y q) (e : p.out = q.out) :
    p.cut.length < q.cut.length + (P.length + V.length + 1) := by
  obtain ⟨_,_,_,_,_,_,hpout,ha⟩ := hp
  obtain ⟨_,_,_,_,hP,_,hqout,_⟩ := hq
  simp only [List.append_assoc] at hpout
  have w := hqout.symm.trans (e.symm.trans hpout)
  rcases List.append_eq_append_iff.mp w with ⟨r,hr,_⟩ | ⟨r,hr,_⟩
  · exact (ha (q.cut ++ q.right) r hr).elim
  · have h₁ := congrArg List.length hr
    have h₂ := congrArg List.length hP
    simp only [List.length_append] at h₁ h₂
    omega

lemma recover {P V u v x y : Word} {p q : Data}
    (hp : Good P V u v p) (hq : Good P V x y q)
    (hu : L u) (hv : D v) (hx : L x) (hy : D y)
    (e : p.out = q.out) (ht : label P V p = label P V q) :
    u = x ∧ v = y := by
  have h₁ := cut_lt hp hq e
  have h₂ := cut_lt hq hp e.symm
  obtain ⟨pa,pb,_,pp,pP,pr,po,_⟩ := hp
  obtain ⟨qa,qb,_,qp,qP,qr,qo,_⟩ := hq
  obtain ⟨eA,eB,eL,eC⟩ : decide (p.A = []) = decide (q.A = []) ∧
      decide (p.B = []) = decide (q.B = []) ∧
      p.left.length % (P.length+1) = q.left.length % (P.length+1) ∧
      p.cut.length % (P.length+V.length+1) = q.cut.length % (P.length+V.length+1) := by
    unfold label at ht
    obtain ⟨a,b⟩ := Prod.mk.inj ht
    obtain ⟨b,c⟩ := Prod.mk.inj b
    obtain ⟨c,d⟩ := Prod.mk.inj c
    exact ⟨a,b,congrArg Fin.val c,congrArg Fin.val d⟩
  have a := option_eq pa qa eA
  have b := option_eq pb qb eB
  have el : p.left = q.left := by
    have l := congrArg List.length pP
    have r := congrArg List.length qP
    rw [List.length_append] at l r
    exact List.append_inj_left (pP.symm.trans qP)
      (short_mod eL (by omega) (by omega))
  have ec : p.cut = q.cut := by
    have h := po.symm.trans (e.trans qo)
    simp only [List.append_assoc] at h
    exact List.append_inj_left h (short_mod eC h₁ h₂)
  have hrun := pr.symm.trans ((congrArg run ec).trans qr)
  rw [a,el] at hrun
  simp only [run_cat] at hrun
  have ux := l_uniq hu hx (mul_right_cancel (mul_right_cancel hrun))
  have he := pp.symm.trans ((congrArg point e).trans qp)
  rw [ux,a,b,point_cat,point_cat] at he
  exact ⟨ux,d_uniq hv hy (ev_inj _ he)⟩

end Coding

open Coding in
lemma bounded_coding (P V M : Word) (hMV : ∃ x y : Word, V = x ++ M ++ y)
    (hs : ∀ u v, L u → Avoid M u → D v →
      ∃ A B γ χ ξ β z : Word, (A = [] ∨ A = [sw]) ∧ (B = [] ∨ B = [sw]) ∧
      D z ∧ point z = point (u ++ A ++ (P ++ V ++ P) ++ B ++ v) ∧
      P = χ ++ ξ ∧ run γ = run (u ++ A ++ χ) ∧ z = γ ++ ξ ++ V ++ β ∧ Avoid V γ) :
    ∃ (enc : Word → Word → Word) (tag : Word → Word → ℕ) (H d : ℕ), 0 < H ∧
      (∀ u v, L u → Avoid M u → D v →
        D (enc u v) ∧ ¬ Avoid M (enc u v) ∧
        (enc u v).length ≤ u.length + v.length + d ∧ tag u v < H) ∧
      (∀ u v x y, L u → Avoid M u → D v → L x → Avoid M x → D y →
        enc u v = enc x y → tag u v = tag x y → u = x ∧ v = y) := by
  classical
  have pick (u v : Word) : ∃ p : Data, L u → Avoid M u → D v → Good P V u v p := by
    by_cases h : L u ∧ Avoid M u ∧ D v
    · obtain ⟨a,b,c,l,r,t,z,hz⟩ := hs u v h.1 h.2.1 h.2.2
      exact ⟨⟨a,b,c,l,r,t,z⟩, fun _ _ _ => hz⟩
    · exact ⟨⟨[],[],[],[],[],[],[]⟩,fun a b c => (h ⟨a,b,c⟩).elim⟩
  let p (u v : Word) := (pick u v).choose
  let labelFin := Fintype.equivFin (Label P V)
  refine ⟨fun u v => (p u v).out, fun u v => (labelFin (label P V (p u v))).val,
    Fintype.card (Label P V), (P ++ V ++ P).length+2,
    Fintype.card_pos_iff.mpr ⟨label P V (p [] [])⟩, ?_, ?_⟩
  · intro u v hu ha hv
    have hp : Good P V u v (p u v) := (pick u v).choose_spec hu ha hv
    obtain ⟨a,b,hd,he,_,_,ho,_⟩ := hp
    refine ⟨hd,?_,?_,(labelFin (label P V (p u v))).isLt⟩
    · obtain ⟨x,y,h⟩ := hMV
      intro avoid
      apply avoid ((p u v).cut ++ (p u v).right ++ x) (y ++ (p u v).rest)
      simp only [ho,h,List.append_assoc]
    · have hi := d_min hd _ he.symm
      simp only [List.length_append] at hi ⊢
      have la := option_length a
      have lb := option_length b
      omega
  · intro u v x y hu ha hv hx hb hy e t
    have hp : Good P V u v (p u v) := (pick u v).choose_spec hu ha hv
    have hq : Good P V x y (p x y) := (pick x y).choose_spec hx hb hy
    exact recover hp hq hu hv hx hy e (labelFin.injective (Fin.ext t))

end

end GaussianRatio

/-! ## Adding one initial translation makes the marker unbordered. -/

namespace GaussianRatio

noncomputable section

namespace Border

def blocks (k n : ℕ) : Word := (List.replicate n (rep tr k ++ [sw])).flatten

lemma succ (k n : ℕ) : blocks k (n+1) = rep tr k ++ sw :: blocks k n := by
  simp only [blocks,List.replicate_succ,List.flatten_cons,List.append_assoc,
    List.singleton_append]

lemma runs {x z : Word} {k n : ℕ} (h : blocks k n = x ++ z) (hz : z ≠ []) :
    ∃ j ≤ k, ∃ t : Word, z = rep tr j ++ sw :: t := by
  induction n generalizing x with
  | zero =>
    have hx : x ++ z = [] := h.symm
    simp [hz] at hx
  | succ n ih =>
    rw [succ] at h
    rcases List.append_eq_append_iff.mp h with ⟨r,_,hr⟩ | ⟨r,hr,e⟩
    · cases r with
      | nil => exact ⟨0,Nat.zero_le _,_,hr.symm⟩
      | cons i r => exact ih (List.cons.inj hr).2
    · have hl := congrArg List.length hr
      rw [rep_len,List.length_append] at hl
      have he : rep tr x.length ++ rep tr r.length = x ++ r := by
        rw [← rep_add,← hl,hr]
      have he' := List.append_inj_right he (rep_len _ _)
      exact ⟨r.length,by omega,_,by rwa [he']⟩

lemma extra (k n j : ℕ) (h : j ≤ k) :
    ∃ t : Word, tr :: blocks k (n+1) = rep tr j ++ tr :: t := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨rep tr a ++ sw :: blocks (j+a) n, ?_⟩
  rw [succ,← List.cons_append,← rep_succ,show j+a+1 = j+(a+1) by omega,
    rep_add, rep_succ,List.append_assoc,List.cons_append]

end Border

lemma border (k n : ℕ) (_hk : 0 < k) (hn : 0 < n) :
    let M : Word := tr :: (List.replicate n (rep tr k ++ [sw])).flatten
    (∀ x y z : Word, z ≠ [] → M = x ++ z → M = z ++ y → z = M) ∧
    (∀ j : ℕ, Avoid M (rep tr j)) := by
  cases n with
  | zero => omega
  | succ n =>
    let M := tr :: Border.blocks k (n+1)
    have hsw : sw ≠ tr := by decide
    constructor
    · intro x y z hz hx hy
      cases x with
      | nil => exact hx.symm
      | cons i x =>
        obtain ⟨j,hj,t,he⟩ := Border.runs (List.cons.inj hx).2 hz
        obtain ⟨a,ha⟩ := Border.extra k n j hj
        have e : rep tr j ++ tr :: a = z ++ y := ha.symm.trans hy
        rw [he,List.append_assoc,List.cons_append] at e
        exact (hsw (List.cons.inj (List.append_cancel_left e)).1.symm).elim
    · intro j x y e
      have hs : sw ∈ M := by
        simp [M,Border.succ]
      have hs' : sw ∈ rep tr j := by
        rw [e]
        exact List.mem_append_left _ (List.mem_append_right x hs)
      exact hsw (List.eq_of_mem_replicate hs')

end

end GaussianRatio

/-! ## The analytic renewal argument and the counts for a synchronizing marker. -/

namespace GaussianRatio

open Filter Finset
open scoped Topology

noncomputable section

namespace Renewal

/-!
A discrete renewal lemma. We work with sequences indexed by the naturals, extending
each sequence by zero at negative arguments. First we establish summability and
find a rescaling for which the interarrival weights have mass exactly one.
-/

abbrev Conv (p u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), p i * u (n-i)

abbrev Acc (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), u i

abbrev Scale (u : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ := u n * s ^ n

def past (u : ℕ → ℝ) (n j : ℕ) : ℝ := if j ≤ n then u (n-j) else 0

lemma acc_zero (u : ℕ → ℝ) : Acc u 0 = u 0 := by simp [Acc]

lemma acc_succ (u : ℕ → ℝ) (n : ℕ) : Acc u (n+1) = Acc u n + u (n+1) :=
  sum_range_succ u _

lemma acc_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (n : ℕ) : 0 ≤ Acc u n :=
  sum_nonneg fun i _ => hu i

lemma acc_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (hs : Summable u) (n : ℕ) :
    Acc u n ≤ ∑' i, u i := hs.sum_le_tsum _ fun i _ => hu i

lemma acc_mono {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) : Monotone (Acc u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [acc_succ]
  exact le_add_of_nonneg_right (hu _)

lemma acc_lim {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (Acc u) atTop (𝓝 (∑' i, u i)) :=
  (tendsto_add_atTop_iff_nat 1).mpr hu.hasSum.tendsto_sum_nat

lemma acc_sum {u : ℕ → ℝ} {b : ℝ} (hu : ∀ n, 0 ≤ u n)
    (ha : ∀ n, Acc u n ≤ b) : Summable u := by
  apply summable_of_sum_range_le hu (c := b)
  rintro (_ | n)
  · simpa using (acc_nonneg hu 0).trans (ha 0)
  · exact ha n

lemma acc_conv (p u : ℕ → ℝ) (n : ℕ) :
    Acc (Conv p u) n = Conv p (Acc u) n := by
  induction n with
  | zero => simp [Acc, Conv]
  | succ n ih =>
    rw [acc_succ, ih]
    unfold Conv
    rw [sum_range_succ (fun i => p i * u (n+1-i)),
      sum_range_succ (fun i => p i * Acc u (n+1-i)), ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [show n+1-i = (n-i)+1 by omega, acc_succ, mul_add]
    · simp [acc_zero]

lemma acc_conv_bound {p u : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hs : Summable p)
    (hu : ∀ n, 0 ≤ u n) (n : ℕ) :
    Acc (Conv p u) n ≤ (∑' i, p i) * Acc u n := by
  rw [acc_conv]
  calc
    _ ≤ ∑ i ∈ range (n+1), p i * Acc u n :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (acc_mono hu (Nat.sub_le n i)) (hp i)
    _ = Acc p n * Acc u n := by rw [Acc, ← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (acc_le hp hs n) (acc_nonneg hu n)

lemma rescale {v b p u : ℕ → ℝ} (h : ∀ n, v n = b n + Conv p u n)
    (s : ℝ) (n : ℕ) :
    Scale v s n = Scale b s n + Conv (Scale p s) (Scale u s) n := by
  unfold Scale Conv
  rw [h n, add_mul]
  unfold Conv
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show s ^ n = s ^ i * s ^ (n-i) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
  ring

lemma scale_nonneg {u : ℕ → ℝ} {s : ℝ} (hu : ∀ n, 0 ≤ u n) (hs : 0 ≤ s) (n : ℕ) :
    0 ≤ Scale u s n := mul_nonneg (hu n) (pow_nonneg hs n)

lemma past_bound {u : ℕ → ℝ} {b : ℝ} (hu : ∀ n, 0 ≤ u n) (hb : ∀ n, u n ≤ b)
    (n j : ℕ) : 0 ≤ past u n j ∧ past u n j ≤ b := by
  unfold past
  split
  · exact ⟨hu _, hb _⟩
  · exact ⟨le_rfl, (hu 0).trans (hb 0)⟩

lemma conv_tsum (p u : ℕ → ℝ) (n : ℕ) :
    Conv p u n = ∑' j, p j * past u n j := by
  rw [tsum_eq_sum (s := range (n+1))]
  · refine sum_congr rfl fun i hi => ?_
    simp [past, Nat.le_of_lt_succ (mem_range.mp hi)]
  · intro i hi
    rw [mem_range] at hi
    simp [past, show ¬i ≤ n by omega]

lemma summable_shift {f g : ℕ → ℝ} {q : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n) (hs : Summable g) (hq : q < 1) (j : ℕ)
    (h : ∀ n, f (j+n) ≤ q * f n + g n) : Summable f := by
  apply summable_of_sum_range_le hf (c := ((∑ i ∈ range j, f i) + ∑' i, g i) / (1-q))
  intro n
  rw [le_div_iff₀ (by linarith : 0 < 1-q)]
  have h1 : ∑ i ∈ range n, f i ≤ ∑ i ∈ range (j+n), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => hf i
  rw [sum_range_add] at h1
  have h2 := sum_le_sum (s := range n) fun i _ => h i
  rw [sum_add_distrib, ← mul_sum] at h2
  linarith [hs.sum_le_tsum (range n) (fun i _ => hg i)]

lemma summable_submultiplicative {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hm : ∀ i j, a (i+j) ≤ a i * a j) {j : ℕ} (hj : a j < 1) :
    Summable a ∧ Summable (fun n : ℕ => (n : ℝ) * a n) := by
  have h : Summable a := by
    apply summable_shift (g := fun _ => 0) ha (fun _ => le_rfl) summable_zero hj j
    simpa using hm j
  refine ⟨h, ?_⟩
  have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (ha j)
  refine summable_shift (fun n => mul_nonneg (Nat.cast_nonneg n) (ha n))
    (fun n => mul_nonneg p (ha n)) (h.mul_left ((j : ℝ) * a j)) hj j ?_
  intro n
  calc
    _ ≤ ((j+n : ℕ) : ℝ) * (a j * a n) :=
      mul_le_mul_of_nonneg_left (hm j n) (by positivity)
    _ = _ := by push_cast; ring

lemma scale_summable {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n)
    (hm : ∀ i j, a (i+j) ≤ a i * a j) {s : ℝ} (hs : 0 ≤ s) {N : ℕ}
    (hN : Acc (Scale a s) N < (N:ℝ)+1) :
    Summable (Scale a s) ∧ Summable (fun n : ℕ => (n:ℝ)*Scale a s n) := by
  have hN' : Acc (Scale a s) N < ∑ _i ∈ range (N+1), (1:ℝ) := by simpa using hN
  obtain ⟨j, _, hj⟩ := exists_lt_of_sum_lt hN'
  refine summable_submultiplicative (scale_nonneg (fun n => (zero_le_one.trans (ha n))) hs) ?_ hj
  intro i k
  unfold Scale
  rw [pow_add, mul_mul_mul_comm (a i)]
  exact mul_le_mul_of_nonneg_right (hm i k) (by positivity)

lemma scale_dominated {a f : ℕ → ℝ} {s r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hf : ∀ n, 0 ≤ f n) (ha : ∀ n, f n ≤ a n)
    (hs : Summable (Scale a s)) : Summable (Scale f r) := by
  refine hs.of_nonneg_of_le (scale_nonneg hf hr) ?_
  intro n
  exact mul_le_mul (ha n) (pow_le_pow_left₀ hr hrs n)
    (pow_nonneg hr n) ((hf n).trans (ha n))

lemma scale_shifted {a f : ℕ → ℝ} {s r : ℝ} {w : ℕ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hf : ∀ n, 0 ≤ f n) (ha : ∀ n, f (n+w) ≤ a n)
    (hs : Summable (Scale a s)) (hm : Summable (fun n : ℕ => (n:ℝ)*Scale a s n)) :
    Summable (Scale f r) ∧ Summable (fun n : ℕ => (n:ℝ)*Scale f r n) := by
  have hb (n : ℕ) : Scale f r (n+w) ≤ Scale a s n * r ^ w := by
    unfold Scale
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (ha n) (pow_le_pow_left₀ hr hrs n)
      (by positivity) ((hf _).trans (ha n))) (by positivity)
  constructor
  · apply (summable_nat_add_iff w).mp
    exact (hs.mul_right (r ^ w)).of_nonneg_of_le (fun n => scale_nonneg hf hr _) hb
  · apply (summable_nat_add_iff w).mp
    apply ((hm.add (hs.mul_left (w:ℝ))).mul_right (r ^ w)).of_nonneg_of_le
    · intro n
      exact mul_nonneg (Nat.cast_nonneg _) (scale_nonneg hf hr _)
    · intro n
      simpa only [Nat.cast_add, add_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left (hb n) (Nat.cast_nonneg (α := ℝ) (n+w))

lemma geom_cut (n : ℕ) :
    (∑ i ∈ range n, (3/4:ℝ)^i) + 4 * (3/4:ℝ)^n = 4 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, pow_succ]; linarith

/-- The encoding forces a radius at which the avoidance series has even a first
moment but the total series diverges. A single finite polynomial gives such a radius. -/
lemma growth_gap {a c : ℕ → ℝ} {d H : ℕ}
    (ha : ∀ n, 1 ≤ a n) (ha3 : ∀ n, a n ≤ 3 ^ n)
    (hasub : ∀ n m, a (n+m) ≤ a n * a m)
    (hc : ∀ n, 0 ≤ c n) (hc0 : c 0 = 1)
    (henc : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ N M : ℕ,
      s ^ d * Acc (Scale a s) N * Acc (Scale c s) M ≤
        H * Acc (Scale c s) (N+M+d)) :
    ∃ s : ℝ, 0 < s ∧ Summable (Scale a s) ∧
      Summable (fun n : ℕ => (n:ℝ) * Scale a s n) ∧ ¬ Summable (Scale c s) := by
  let K := (H:ℝ) * 4 ^ d + 5
  obtain ⟨N,hN⟩ := exists_nat_gt K
  let f (x : ℝ) := Acc (Scale a x) N
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_id.pow i)
  have hlow : f (1/4) ≤ K := by
    calc
      _ ≤ ∑ i ∈ range (N+1), (3/4:ℝ)^i := by
        apply sum_le_sum
        intro i _
        unfold Scale
        rw [show (3/4:ℝ)^i = 3^i * (1/4:ℝ)^i by rw [← mul_pow]; ring_nf]
        exact mul_le_mul_of_nonneg_right (ha3 i) (by positivity)
      _ ≤ K := by
        dsimp [K]
        linarith [geom_cut (N+1), show 0 ≤ (3/4:ℝ)^(N+1) by positivity,
          show 0 ≤ (H:ℝ) * 4^d by positivity]
  have hhigh : K ≤ f 1 := by
    calc
      K ≤ ∑ _i ∈ range (N+1), (1:ℝ) := by simp; linarith
      _ ≤ f 1 := sum_le_sum fun i _ => by simpa [Scale] using ha i
  obtain ⟨s,⟨hs,hs1⟩,hfs⟩ :=
    intermediate_value_Icc (show (1/4:ℝ) ≤ 1 by norm_num) hf.continuousOn
      (show K ∈ Set.Icc _ _ from ⟨hlow, hhigh⟩)
  have hs0 : 0 < s := by linarith
  change Acc (Scale a s) N = K at hfs
  obtain ⟨hsa,hma⟩ := scale_summable ha hasub hs0.le
    (show Acc (Scale a s) N < (N:ℝ)+1 by linarith)
  refine ⟨s,hs0,hsa,hma,?_⟩
  intro hsc
  have hcn := scale_nonneg hc hs0.le
  have hcp := hsc.tsum_pos hcn 0 (by simp [Scale, hc0])
  have bound : s^d * K * (∑' i, Scale c s i) ≤ H * ∑' i, Scale c s i := by
    apply le_of_tendsto ((acc_lim hsc).const_mul (s^d*K))
    apply Eventually.of_forall
    intro m
    rw [← hfs]
    exact (henc s hs0.le hs1 N m).trans (mul_le_mul_of_nonneg_left
      (acc_le hcn hsc _) (Nat.cast_nonneg H))
  have hlarge : (H:ℝ) < s^d * K := by
    calc
      (H:ℝ) < (1/4:ℝ)^d * K := by
        dsimp [K]
        rw [div_pow, one_pow, one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity : 0 < (4:ℝ)^d)]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hs d)
        (show 0 ≤ K by unfold K; positivity)
  exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_right hlarge hcp)

lemma acc_rec {v b p u : ℕ → ℝ} (heq : ∀ n, v n = b n + Conv p u n)
    (n : ℕ) : Acc v n = Acc b n + Acc (Conv p u) n := by
  unfold Acc
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => heq i

lemma summable_rec {b p u : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 ≤ p n) (hu : ∀ n, 0 ≤ u n)
    (sb : Summable b) (sp : Summable p) (hlt : (∑' i, p i) < 1)
    (heq : ∀ n, u n = b n + Conv p u n) : Summable u := by
  apply acc_sum hu (b := (∑' i, b i) / (1 - ∑' i, p i))
  intro n
  rw [le_div_iff₀ (sub_pos.mpr hlt)]
  linarith [acc_rec heq n, acc_le hb sb n, acc_conv_bound hp sp hu n]

lemma summable_count {c b p u : ℕ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 ≤ p n)
    (hu : ∀ n, 0 ≤ u n) (sb : Summable b) (sp : Summable p) (su : Summable u)
    (heq : ∀ n, c n = b n + Conv p u n) : Summable c := by
  apply acc_sum hc (b := (∑' i, b i) + (∑' i, p i) * (∑' i, u i))
  intro n
  rw [acc_rec heq n]
  exact add_le_add (acc_le hb sb _) ((acc_conv_bound hp sp hu n).trans
    (mul_le_mul_of_nonneg_left (acc_le hu su n) (tsum_nonneg hp)))

lemma find_radius {p : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
    (hp : ∀ n, 0 ≤ p n) (h0 : p 0 = 0)
    (hsp : Summable (Scale p s)) (hm : 1 ≤ ∑' i, Scale p s i) :
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ ∑' i, Scale p r i = 1 := by
  have hc : ContinuousOn (fun r => ∑' i, Scale p r i) (Set.Icc 0 s) := by
    refine continuousOn_tsum (fun i => ?_) hsp ?_
    · exact (continuous_const.mul (continuous_id.pow _)).continuousOn
    · intro n x hx
      rw [Real.norm_of_nonneg (scale_nonneg hp hx.1 n)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (hp _)
  have hz : (∑' i, Scale p 0 i) = 0 := by
    have z : Scale p 0 = 0 := by
      funext n
      cases n <;> simp [Scale, h0]
    rw [z]
    exact tsum_zero
  obtain ⟨r,⟨hr,hrs⟩,he⟩ := intermediate_value_Icc hs.le hc
    (show (1:ℝ) ∈ Set.Icc _ _ from ⟨hz.trans_le zero_le_one,hm⟩)
  refine ⟨r, lt_of_le_of_ne hr ?_, hrs, he⟩
  rintro rfl
  exact zero_ne_one (hz.symm.trans he)

lemma point_bound {b p u : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 ≤ p n)
    (sb : Summable b) (sp : Summable p) (h0 : p 0 = 0)
    (hm : ∑' i, p i = 1) (heq : ∀ n, u n = b n + Conv p u n) :
    ∀ n, u n ≤ ∑' i, b i := by
  have haux (n : ℕ) : u n ≤ Acc b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [heq n]
      cases n with
      | zero => simp [Acc, Conv, h0]
      | succ n =>
        have c : Conv p u (n+1) ≤ Acc b n := by
          calc
            _ ≤ ∑ i ∈ range (n+1+1), p i * Acc b n := by
              refine sum_le_sum fun i _ => ?_
              by_cases hi : i = 0
              · simp [hi,h0]
              exact mul_le_mul_of_nonneg_left
                ((ih (n+1-i) (by omega)).trans (acc_mono hb (by omega))) (hp i)
            _ = Acc p (n+1) * Acc b n := (sum_mul _ _ _).symm
            _ ≤ (∑' i, p i) * Acc b n :=
              mul_le_mul_of_nonneg_right (acc_le hp sp _) (acc_nonneg hb _)
            _ = _ := by rw [hm, one_mul]
        rw [acc_succ]
        linarith
  exact fun n => (haux n).trans (acc_le hb sb n)

/-!
The renewal limit. The key step sums a quadratic dissipation inequality, first
to show convergence to zero of successive differences, then to compare a
weighted average of the recent values to the last value.
-/

def diss (p u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), p i * (u n - u (n-i)) ^ 2

lemma diss_le {b p u : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (sp : Summable p) (hm : ∑' i, p i = 1)
    (heq : ∀ n, u n = b n + Conv p u n) (n : ℕ) :
    diss p u n ≤ 2 * u n * b n + Conv p (fun i => (u i)^2) n - (u n)^2 := by
  have hx : diss p u n = (u n)^2 * Acc p n - 2 * u n * Conv p u n +
      Conv p (fun i => (u i)^2) n := by
    unfold diss Conv Acc
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  have ha := (acc_le hp sp n).trans_eq hm
  rw [hx]
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (u n)),
    congrArg (fun t => 2 * u n * t) (heq n)]

lemma lag_limit {b p u : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 ≤ p n)
    (sb : Summable b) (sp : Summable p) (hm : ∑' i, p i = 1)
    (heq : ∀ n, u n = b n + Conv p u n)
    (hu : ∀ n, u n ≤ ∑' i, b i) {k : ℕ} (hk : 0 < p k) :
    Tendsto (fun n => u (n+k) - u n) atTop (𝓝 0) := by
  let B := ∑' i, b i
  have hB : 0 ≤ B := tsum_nonneg hb
  have hd : Summable (diss p u) := by
    apply acc_sum (b := 2 * B * B) (fun n => sum_nonneg fun i _ =>
      mul_nonneg (hp _) (sq_nonneg _))
    intro n
    have hcc := acc_conv_bound (u := fun i => (u i)^2) hp sp (fun _ => sq_nonneg _) n
    rw [hm, one_mul] at hcc
    calc
      _ ≤ ∑ i ∈ range (n+1), (2 * B * b i + Conv p (fun j => (u j)^2) i - (u i)^2) := by
        refine sum_le_sum fun i _ => (diss_le hp sp hm heq i).trans ?_
        have hi : u i ≤ B := hu i
        linarith [mul_le_mul_of_nonneg_right hi (hb i)]
      _ ≤ _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
        exact sub_le_iff_le_add.mpr (add_le_add
          (mul_le_mul_of_nonneg_left (acc_le hb sb n) (by positivity)) hcc)
  have ht : Tendsto (fun n => p k * (u (n+k) - u n)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg hk.le (sq_nonneg _)) _
      ((tendsto_add_atTop_iff_nat k).mpr hd.tendsto_atTop_zero)
    intro n
    have hx := single_le_sum (f := fun i => p i * (u (n+k) - u (n+k-i))^2)
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
      (show k ∈ range (n+k+1) by rw [mem_range]; omega)
    simpa only [diss, Nat.add_sub_cancel] using hx
  have ht' : Tendsto (fun n => (u (n+k) - u n)^2) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ hk.ne', zero_div] using ht.div_const (p k)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using ht'.sqrt

lemma succ_limit {b p u : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 ≤ p n)
    (sb : Summable b) (sp : Summable p) (hm : ∑' i, p i = 1)
    (heq : ∀ n, u n = b n + Conv p u n)
    (hu : ∀ n, u n ≤ ∑' i, b i) {k : ℕ} (hk : 0 < p k) (hn : 0 < p (k+1)) :
    Tendsto (fun n => u (n+1) - u n) atTop (𝓝 0) := by
  have h := (lag_limit hb hp sb sp hm heq hu hn).sub
    ((tendsto_add_atTop_iff_nat 1).mpr (lag_limit hb hp sb sp hm heq hu hk))
  simpa only [Nat.add_right_comm _ 1 k, Nat.add_assoc _ k 1, sub_sub_sub_cancel_left,
    sub_zero] using h

lemma fixed_shift {u : ℕ → ℝ}
    (hu : Tendsto (fun n => u (n+1)-u n) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n => past u n i - u n) atTop (𝓝 0) := by
  have hadd : Tendsto (fun n => u n - u (n+i)) atTop (𝓝 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih.sub ((tendsto_add_atTop_iff_nat i).mpr hu)
      simpa only [Nat.add_assoc, sub_sub_sub_cancel_right, sub_zero] using h
  apply (tendsto_add_atTop_iff_nat i).mp
  simpa [past] using hadd

def window (u : ℕ → ℝ) (n i : ℕ) : ℝ :=
  Acc u n - past (Acc u) n i

lemma window_zero (u : ℕ → ℝ) (n : ℕ) : window u n 0 = 0 := by
  simp [window,past]

lemma window_succ (u : ℕ → ℝ) (n i : ℕ) :
    window u n (i+1) = window u n i + past u n i := by
  unfold window past
  by_cases h : i + 1 ≤ n
  · rw [if_pos h, if_pos (show i ≤ n by omega), if_pos (show i ≤ n by omega)]
    rw [show n-i = n-(i+1)+1 by omega, acc_succ]
    ring
  by_cases h' : i ≤ n
  · obtain rfl : i = n := by omega
    simp [acc_zero]
  · simp [h, h']

lemma window_bound {u : ℕ → ℝ} {B : ℝ} (hu : ∀ n, 0 ≤ u n) (hb : ∀ n, u n ≤ B)
    (n i : ℕ) : 0 ≤ window u n i ∧ window u n i ≤ i * B := by
  induction i with
  | zero => simp [window_zero]
  | succ i ih =>
    rw [window_succ, Nat.cast_succ, add_mul, one_mul]
    exact ⟨add_nonneg ih.1 (past_bound hu hb n i).1,
      add_le_add ih.2 (past_bound hu hb n i).2⟩

lemma window_limit {u : ℕ → ℝ}
    (hu : Tendsto (fun n => u (n+1)-u n) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun n => window u n i - i * u n) atTop (𝓝 0) := by
  induction i with
  | zero => simp [window_zero]
  | succ i ih =>
    have h := ih.add (fixed_shift hu i)
    simpa only [window_succ, Nat.cast_succ, add_mul, one_mul,
      sub_add_sub_comm, add_zero] using h

lemma renewal_sum {b p u : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hu : ∀ n, 0 ≤ u n)
    (sp : Summable p) (hm : ∑' i, p i = 1)
    (heq : ∀ n, u n = b n + Conv p u n) (n : ℕ) :
    (∑' i, p i * window u n i) = Acc b n := by
  have hs : Summable (fun i => p i * past (Acc u) n i) := by
    apply (sp.mul_right (Acc u n)).of_nonneg_of_le
    · intro i
      refine mul_nonneg (hp i) ?_
      unfold past
      split
      · exact acc_nonneg hu _
      · exact le_rfl
    · intro i
      refine mul_le_mul_of_nonneg_left ?_ (hp i)
      unfold past
      split
      · exact acc_mono hu (Nat.sub_le _ _)
      · exact acc_nonneg hu _
  simp_rw [window, mul_sub]
  rw [(sp.mul_right (Acc u n)).tsum_sub hs, sp.tsum_mul_right, hm, one_mul,
    ← conv_tsum, ← acc_conv]
  linarith [acc_rec heq n]

lemma renewal_limit {b p u : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) (hp : ∀ n, 0 ≤ p n) (hu : ∀ n, 0 ≤ u n)
    (sb : Summable b) (sp : Summable p) (hm : ∑' i, p i = 1)
    (sm : Summable (fun n : ℕ => (n:ℝ) * p n))
    (h0 : p 0 = 0) {k : ℕ} (hk : 0 < k) (hpk : 0 < p k) (hpn : 0 < p (k+1))
    (hbp : ∃ n, 0 < b n)
    (heq : ∀ n, u n = b n + Conv p u n) :
    ∃ z : ℝ, 0 < z ∧ Tendsto u atTop (𝓝 z) := by
  let B := ∑' i, b i
  let m := ∑' i : ℕ, (i:ℝ) * p i
  have hB : 0 < B := by
    obtain ⟨n, hn⟩ := hbp
    exact sb.tsum_pos hb n hn
  have hm0 : 0 < m :=
    sm.tsum_pos (fun i => mul_nonneg (Nat.cast_nonneg i) (hp i)) k
      (mul_pos (by positivity) hpk)
  have hub : ∀ n, u n ≤ B := point_bound hb hp sb sp h0 hm heq
  have hdiff := succ_limit hb hp sb sp hm heq hub hpk hpn
  have hlim : Tendsto (fun n => ∑' i : ℕ, (p i * window u n i - i * p i * u n))
      atTop (𝓝 (∑' _i : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (sm.mul_right B) ?_ ?_
    · intro i
      have h := (window_limit hdiff i).const_mul (p i)
      simp only [mul_sub, mul_zero, ← mul_assoc, mul_comm (p i) (i:ℝ)] at h
      exact h
    · refine Eventually.of_forall fun n i => ?_
      have h1 : 0 ≤ p i * window u n i := mul_nonneg (hp i) (window_bound hu hub n i).1
      have h2 : p i * window u n i ≤ i * p i * B := by
        rw [mul_comm (i:ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left (window_bound hu hub n i).2 (hp i)
      have h3 : 0 ≤ i * p i * u n :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp i)) (hu n)
      have h4 : i * p i * u n ≤ i * p i * B :=
        mul_le_mul_of_nonneg_left (hub n) (mul_nonneg (Nat.cast_nonneg _) (hp i))
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [tsum_zero] at hlim
  have hz : Tendsto (fun n => Acc b n - m * u n) atTop (𝓝 0) := by
    refine hlim.congr (fun n => ?_)
    have sw : Summable (fun i => p i * window u n i) := by
      refine (sm.mul_right B).of_nonneg_of_le
        (fun i => mul_nonneg (hp i) (window_bound hu hub n i).1) ?_
      intro i
      rw [mul_comm (i:ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (window_bound hu hub n i).2 (hp i)
    rw [sw.tsum_sub (sm.mul_right (u n)), renewal_sum hp hu sp hm heq n, sm.tsum_mul_right]
  refine ⟨B / m, div_pos hB hm0, ?_⟩
  have h := ((acc_lim sb).sub hz).div_const m
  simpa only [sub_sub_cancel, mul_div_cancel_left₀ _ hm0.ne', sub_zero] using h

lemma convolution_limit {p u : ℕ → ℝ} {B z : ℝ}
    (hp : ∀ n, 0 ≤ p n) (sp : Summable p) (hu : ∀ n, 0 ≤ u n)
    (hub : ∀ n, u n ≤ B) (hu' : Tendsto u atTop (𝓝 z)) :
    Tendsto (Conv p u) atTop (𝓝 ((∑' i, p i) * z)) := by
  simp_rw [show Conv p u = fun n => ∑' i, p i * past u n i from funext (conv_tsum p u)]
  rw [← sp.tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence (sp.mul_right B) ?_ ?_
  · intro i
    apply (tendsto_add_atTop_iff_nat i).mp
    simpa [past] using hu'.const_mul (p i)
  · refine Eventually.of_forall fun n i => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hp _) (past_bound hu hub n i).1)]
    exact mul_le_mul_of_nonneg_left (past_bound hu hub n i).2 (hp i)

lemma ratio_of_limit {c : ℕ → ℝ} {r z : ℝ} (hr : 0 < r)
    (hz : 0 < z) (h : Tendsto (Scale c r) atTop (𝓝 z)) :
    CauchySeq (fun n => c (n+1) / c n) := by
  have h' := (((tendsto_add_atTop_iff_nat 1).mpr h).div h hz.ne').div_const r
  suffices Tendsto (fun n => c (n+1) / c n) atTop (𝓝 (z / z / r)) from this.cauchySeq
  refine h'.congr (fun n => ?_)
  change c (n+1) * r ^ (n+1) / (c n * r ^ n) / r = _
  rw [pow_succ, ← mul_assoc, div_right_comm, mul_div_cancel_right₀ _ hr.ne',
    mul_div_mul_right _ _ (pow_ne_zero _ hr.ne')]

end Renewal

open Renewal in
theorem renewal_cauchy
    (w d H : ℕ) (hw : 0 < w) (_hH : 0 < H)
    (c U B F J A a : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n) (hU : ∀ n, 0 ≤ U n)
    (hB : ∀ n, 0 ≤ B n) (hF : ∀ n, 0 ≤ F n)
    (hJ : ∀ n, 0 ≤ J n) (hA : ∀ n, 0 ≤ A n)
    (hc0 : c 0 = 1)
    (ha : ∀ n, 1 ≤ a n) (ha3 : ∀ n, a n ≤ 3 ^ n)
    (hAa : ∀ n, A n ≤ a n) (hBa : ∀ n, B n ≤ a n)
    (hasub : ∀ n m, a (n + m) ≤ a n * a m)
    (_hJ0 : ∀ n < w, J n = 0) (hF0 : ∀ n < w, F n = 0)
    (hJa : ∀ n, J (n + w) ≤ a n) (hFa : ∀ n, F (n + w) ≤ a n)
    (hJw : 0 < J w) (hFw : 0 < F w) (hFn : 0 < F (w+1))
    (hBp : ∃ n, 0 < B n)
    (hrec : ∀ n, U n = B n + ∑ i ∈ Finset.range (n+1), F i * U (n-i))
    (hcount : ∀ n, c n = A n + ∑ i ∈ Finset.range (n+1), J i * U (n-i))
    (henc : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ N M : ℕ,
      s ^ d * (∑ i ∈ Finset.range (N+1), a i * s ^ i) *
          (∑ j ∈ Finset.range (M+1), c j * s ^ j) ≤
        H * ∑ k ∈ Finset.range (N+M+d+1), c k * s ^ k) :
    CauchySeq (fun n => c (n+1) / c n) := by
  obtain ⟨s, hs, hsa, hma, hsc⟩ := growth_gap ha ha3 hasub hc hc0 henc
  have hB' := scale_dominated hs.le le_rfl hB hBa hsa
  have hA' := scale_dominated hs.le le_rfl hA hAa hsa
  have hJ' := (scale_shifted hs.le le_rfl hJ hJa hsa hma).1
  have hF' := (scale_shifted hs.le le_rfl hF hFa hsa hma).1
  have hmass : 1 ≤ ∑' i, Scale F s i := by
    by_contra! hbad
    have hsu := summable_rec (scale_nonneg hB hs.le) (scale_nonneg hF hs.le)
      (scale_nonneg hU hs.le) hB' hF' hbad (rescale hrec s)
    exact hsc (summable_count (scale_nonneg hc hs.le) (scale_nonneg hA hs.le)
      (scale_nonneg hJ hs.le) (scale_nonneg hU hs.le) hA' hJ' hsu (rescale hcount s))
  obtain ⟨r, hr, hrs, hm⟩ := find_radius hs hF (hF0 0 hw) hF' hmass
  have sb := scale_dominated hr.le hrs hB hBa hsa
  have sa := scale_dominated hr.le hrs hA hAa hsa
  have sj := (scale_shifted hr.le hrs hJ hJa hsa hma).1
  obtain ⟨sf,sm⟩ := scale_shifted hr.le hrs hF hFa hsa hma
  have h0 : Scale F r 0 = 0 := by simp [Scale, hF0 0 hw]
  have hbp : ∃ n, 0 < Scale B r n := by
    obtain ⟨n, hn⟩ := hBp
    exact ⟨n, mul_pos hn (pow_pos hr _)⟩
  have hn : ∀ n, 0 ≤ Scale U r n := scale_nonneg hU hr.le
  obtain ⟨z,hz,hlim⟩ := renewal_limit (scale_nonneg hB hr.le)
    (scale_nonneg hF hr.le) hn sb sf hm sm h0 hw
    (mul_pos hFw (pow_pos hr _)) (mul_pos hFn (pow_pos hr _)) hbp (rescale hrec r)
  have hub := point_bound (scale_nonneg hB hr.le) (scale_nonneg hF hr.le)
    sb sf h0 hm (rescale hrec r)
  have hconv := convolution_limit (scale_nonneg hJ hr.le) sj hn hub hlim
  have hjpos := sj.tsum_pos (scale_nonneg hJ hr.le) w (mul_pos hJw (pow_pos hr _))
  apply ratio_of_limit hr (mul_pos hjpos hz)
  have ht := sa.tendsto_atTop_zero.add hconv
  rw [zero_add] at ht
  exact ht.congr (fun n => (rescale hcount r n).symm)

/-!
Counting occurrences of an unbordered synchronizing word.
-/

namespace Marked

open scoped Classical

def pack (P : Word → Prop) (n : ℕ) : Finset Word :=
  (univ.image (List.ofFn (n := n) (α := Letter))).filter P

@[simp] lemma mem_pack {P : Word → Prop} {n : ℕ} {u : Word} :
    u ∈ pack P n ↔ P u ∧ u.length = n := by
  rw [pack, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨f,_,rfl⟩,h⟩
    exact ⟨h, List.length_ofFn⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨u.get, mem_univ _, List.ofFn_get u⟩, h⟩

lemma wc (P : Word → Prop) (n : ℕ) : wcount P n = (pack P n).card := by
  have e : {u : Word | P u ∧ u.length = n} = ↑(pack P n) := by ext; simp
  rw [wcount, e, Set.ncard_coe_finset]

lemma wc_pos {P : Word → Prop} {n : ℕ} {u : Word}
    (h : P u) (hl : u.length = n) : 0 < wcount P n := by
  rw [wc, card_pos]
  exact ⟨u,mem_pack.mpr ⟨h,hl⟩⟩

lemma wc_mono {P Q : Word → Prop} (h : ∀ u, P u → Q u) (n : ℕ) :
    wcount P n ≤ wcount Q n := by
  rw [wc,wc]
  refine card_le_card fun u hu => ?_
  rw [mem_pack] at hu ⊢
  exact ⟨h u hu.1,hu.2⟩

lemma wc_nil {P : Word → Prop} (h : P []) : wcount P 0 = 1 := by
  have e : pack P 0 = {[]} := by
    ext u
    simp only [mem_pack, List.length_eq_zero_iff, mem_singleton]
    exact ⟨fun a => a.2,fun a => ⟨a.symm ▸ h,a⟩⟩
  rw [wc, e, card_singleton]

lemma wc_ternary (P : Word → Prop) (n : ℕ) : wcount P n ≤ 3 ^ n := by
  rw [wc,pack]
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  simp [Letter]

def short (P : Word → Prop) (n : ℕ) : Finset Word :=
  (range (n+1)).biUnion (pack P)

@[simp] lemma mem_short {P : Word → Prop} {n : ℕ} {u : Word} :
    u ∈ short P n ↔ P u ∧ u.length ≤ n := by
  rw [short, mem_biUnion]
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨h₁,h₂⟩ := mem_pack.mp h
    exact ⟨h₁,h₂.trans_le (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  · rintro ⟨h,hn⟩
    exact ⟨u.length, mem_range.mpr (Nat.lt_succ_of_le hn), mem_pack.mpr ⟨h,rfl⟩⟩

lemma short_weight (P : Word → Prop) (n : ℕ) (s : ℝ) :
    (∑ i ∈ range (n+1), (wcount P i:ℝ) * s^i) =
      ∑ u ∈ short P n, s^u.length := by
  rw [short, sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ _ ∈ pack P i, s^i := by rw [wc, sum_const, nsmul_eq_mul]
      _ = _ := sum_congr rfl fun u hu => by rw [(mem_pack.mp hu).2]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij ((mem_pack.mp hi).2.symm.trans (mem_pack.mp hj).2)

def stopped (M : Word) (P : Word → Prop) (u : Word) := P u ∧ Avoid M u

lemma submult {M : Word} {L : Word → Prop}
    (hls : ∀ u v w, L (u ++ v ++ w) → L v) (n m : ℕ) :
    wcount (stopped M L) (n+m) ≤ wcount (stopped M L) n * wcount (stopped M L) m := by
  rw [wc, wc, wc, ← card_product]
  refine card_le_card_of_injOn (fun u : Word => (u.take n, u.drop n)) ?_ ?_
  · intro u hu
    obtain ⟨⟨hl,ha⟩,he⟩ := mem_pack.mp hu
    rw [mem_coe, mem_product, mem_pack, mem_pack]
    dsimp only
    refine ⟨⟨⟨hls [] _ (u.drop n) (by simpa using hl),?_⟩,?_⟩,
      ⟨⟨hls (u.take n) _ [] (by simpa using hl),?_⟩,?_⟩⟩
    · intro x y hxy
      apply ha x (y ++ u.drop n)
      calc
        u = u.take n ++ u.drop n := (List.take_append_drop n u).symm
        _ = _ := by rw [hxy, List.append_assoc]
    · rw [List.length_take, he, min_eq_left (by omega)]
    · intro x y hxy
      apply ha (u.take n ++ x) y
      calc
        u = u.take n ++ u.drop n := (List.take_append_drop n u).symm
        _ = _ := by simp only [hxy,List.append_assoc]
    · rw [List.length_drop, he, Nat.add_sub_cancel_left]
  · intro u _ v _ huv
    simpa using congrArg (fun p : Word × Word => p.1 ++ p.2) huv

lemma weighted_encoding {L D : Word → Prop} {M : Word}
    {enc : Word → Word → Word} {tag : Word → Word → ℕ} {H d : ℕ}
    (he : ∀ u v, L u → Avoid M u → D v →
      D (enc u v) ∧ ¬ Avoid M (enc u v) ∧
      (enc u v).length ≤ u.length + v.length + d ∧ tag u v < H)
    (hei : ∀ u v x y, L u → Avoid M u → D v → L x → Avoid M x → D y →
      enc u v = enc x y → tag u v = tag x y → u = x ∧ v = y)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (N T : ℕ) :
    s ^ d * (∑ i ∈ range (N+1), (wcount (stopped M L) i:ℝ) * s ^ i) *
          (∑ j ∈ range (T+1), (wcount D j:ℝ) * s ^ j) ≤
        H * ∑ k ∈ range (N+T+d+1), (wcount D k:ℝ) * s ^ k := by
  rw [short_weight,short_weight,short_weight]
  let X := short (stopped M L) N ×ˢ short D T
  let Y := short D (N+T+d) ×ˢ range H
  let f (p : Word × Word) := (enc p.1 p.2, tag p.1 p.2)
  have hf (p : Word × Word) (hp : p ∈ X) : f p ∈ Y ∧
      (f p).1.length ≤ p.1.length + p.2.length + d := by
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    obtain ⟨⟨hl,ha⟩,hn⟩ := mem_short.mp hp₁
    obtain ⟨hd,ht⟩ := mem_short.mp hp₂
    obtain ⟨hD,_,hL,hT⟩ := he _ _ hl ha hd
    exact ⟨mem_product.mpr ⟨mem_short.mpr ⟨hD, hL.trans (by omega)⟩, mem_range.mpr hT⟩,hL⟩
  have hi : Set.InjOn f X := by
    rintro ⟨u,v⟩ hp ⟨x,y⟩ hq hf
    simp only [mem_coe, X, mem_product, mem_short, stopped] at hp hq
    obtain ⟨h1,h2⟩ := Prod.mk.inj hf
    exact Prod.ext (hei u v x y hp.1.1.1 hp.1.1.2 hp.2.1
      hq.1.1.1 hq.1.1.2 hq.2.1 h1 h2).1
      (hei u v x y hp.1.1.1 hp.1.1.2 hp.2.1 hq.1.1.1 hq.1.1.2 hq.2.1 h1 h2).2
  calc
    _ = ∑ p ∈ X, s ^ (p.1.length + p.2.length + d) := by
      unfold X
      rw [sum_product, mul_assoc, sum_mul, mul_sum]
      exact sum_congr rfl fun u _ => by
        rw [← mul_assoc, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [pow_add, pow_add]
        ring
    _ ≤ ∑ p ∈ X, s ^ (f p).1.length :=
      sum_le_sum fun p hp => pow_le_pow_of_le_one hs hs1 (hf p hp).2
    _ = ∑ q ∈ X.image f, s ^ q.1.length := (sum_image (f := fun q : Word × ℕ => s ^ q.1.length) hi).symm
    _ ≤ ∑ q ∈ Y, s ^ q.1.length :=
      sum_le_sum_of_subset_of_nonneg (by
        intro q hq
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
        exact (hf p hp).1) fun q _ _ => pow_nonneg hs _
    _ = _ := by
      unfold Y
      rw [sum_product, mul_sum]
      exact sum_congr rfl fun u _ => by simp [nsmul_eq_mul]

def Ended (M : Word) (P : Word → Prop) (u : Word) : Prop :=
  P u ∧ ∃ x, Avoid M x ∧ u = x ++ M

lemma ended_zero {M : Word} (P : Word → Prop) (n : ℕ) (hn : n < M.length) :
    wcount (Ended M P) n = 0 := by
  rw [wc, card_eq_zero, eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨⟨_,x,_,rfl⟩,hx⟩ := mem_pack.mp hu
  rw [List.length_append] at hx
  omega

lemma ended_bound {M : Word} {L P : Word → Prop}
    (hle : ∀ u, P (u ++ M) → L u) (n : ℕ) :
    wcount (Ended M P) (n+M.length) ≤ wcount (stopped M L) n := by
  rw [wc,wc]
  have hs : pack (Ended M P) (n+M.length) ⊆
      (pack (stopped M L) n).image (fun u => u ++ M) := by
    intro u hu
    obtain ⟨⟨hp,x,hx,rfl⟩,hl⟩ := mem_pack.mp hu
    rw [List.length_append] at hl
    exact mem_image.mpr ⟨x,mem_pack.mpr ⟨⟨hle x hp,hx⟩,by omega⟩,rfl⟩
  exact (card_le_card hs).trans card_image_le

lemma avoid_nil {M : Word} (hm : M ≠ []) : Avoid M [] := by
  intro x y he
  have h := congrArg List.length he
  simp only [List.length_nil,List.length_append] at h
  exact hm (List.length_eq_zero_iff.mp (by omega))

lemma first_split {M u : Word} (hm : M ≠ []) (hu : ¬ Avoid M u) :
    ∃ x y : Word, Avoid M x ∧ u = x ++ M ++ y := by
  unfold Avoid at hu
  push Not at hu
  have h : ∃ n : ℕ, ∃ x y : Word, u = x ++ M ++ y ∧ x.length = n := by
    obtain ⟨x,y,hxy⟩ := hu
    exact ⟨_,x,y,hxy,rfl⟩
  obtain ⟨x,y,hxy,hx⟩ := Nat.find_spec h
  refine ⟨x,y,?_,hxy⟩
  intro a b e
  have ew : u = a ++ M ++ (b ++ M ++ y) := by
    simp only [hxy,e,List.append_assoc]
  have hle : Nat.find h ≤ a.length := Nat.find_min' h ⟨a,_,ew,rfl⟩
  have ht : 0 < M.length := List.length_pos_iff.mpr hm
  rw [e,List.length_append,List.length_append] at hx
  omega

/-- If the marker begins twice, the space between its two starts contains a
whole marker: otherwise the overlap is a proper nonempty border. -/
lemma overlap {M : Word}
    (hb : ∀ x y z : Word, z ≠ [] → M = x ++ z → M = z ++ y → z = M)
    {r u v x : Word} (ha : Avoid M (x ++ r)) (e : M ++ u = r ++ (M ++ v)) :
    r = [] := by
  rcases List.append_eq_append_iff.mp e with ⟨s,hs,_⟩ | ⟨t,hm,ht⟩
  · exact (ha x s (by rw [hs,List.append_assoc])).elim
  · rcases List.append_eq_append_iff.mp ht with ⟨s,hs,_⟩ | ⟨s,hs,_⟩
    · subst t
      have he := congrArg List.length hm
      simp only [List.length_append] at he
      exact List.length_eq_zero_iff.mp (by omega)
    · by_cases h : t = []
      · subst t
        rw [List.append_nil] at hm
        exact (ha x [] (by simp [hm])).elim
      · have he := congrArg List.length hm
        rw [List.length_append, hb r s t h hm hs] at he
        exact List.length_eq_zero_iff.mp (by omega)

lemma first_unique {M : Word}
    (hb : ∀ x y z : Word, z ≠ [] → M = x ++ z → M = z ++ y → z = M)
    {x y u v : Word} (hx : Avoid M x) (hu : Avoid M u)
    (he : x ++ M ++ y = u ++ M ++ v) : x = u ∧ y = v := by
  rw [List.append_assoc, List.append_assoc] at he
  have hxu : x = u := by
    rcases List.append_eq_append_iff.mp he with ⟨r,hr,h⟩ | ⟨r,hr,h⟩
    · subst u
      simp [overlap hb hu h]
    · subst x
      simp [overlap hb hx h]
  subst u
  exact ⟨rfl,List.append_cancel_left (List.append_cancel_left he)⟩

/-- A word containing the marker is counted once, at its first occurrence. -/
lemma containing {M : Word} {P Q D : Word → Prop}
    (hm : M ≠ [])
    (hb : ∀ x y z : Word, z ≠ [] → M = x ++ z → M = z ++ y → z = M)
    (he : ∀ x y, Q (x ++ M ++ y) ↔ P (x ++ M) ∧ D y)
    (n : ℕ) :
    ((pack Q n).filter (fun u => ¬ Avoid M u)).card =
      ∑ i ∈ range (n+1), wcount (Ended M P) i * wcount D (n-i) := by
  let T (i : ℕ) := pack (Ended M P) i ×ˢ pack D (n-i)
  let X := (range (n+1)).sigma (α := fun _ : ℕ => Word × Word) T
  have hX : X.card = ∑ i ∈ range (n+1),
      wcount (Ended M P) i * wcount D (n-i) := by
    simp only [X,T,card_sigma,card_product,wc]
  rw [← hX]
  symm
  refine card_bij (fun t _ => t.2.1 ++ t.2.2) ?_ ?_ ?_
  · rintro ⟨i,x,y⟩ hi
    simp only [X,T,mem_sigma,mem_range,mem_product,mem_pack,Ended] at hi
    obtain ⟨hi,⟨⟨hp,z,hz,rfl⟩,hl⟩,hd,hmn⟩ := hi
    rw [mem_filter, mem_pack]
    exact ⟨⟨(he z y).mpr ⟨hp,hd⟩, by rw [List.length_append, hl, hmn]; omega⟩,
      fun h => h z y rfl⟩
  · rintro ⟨i,x,y⟩ hxy ⟨j,u,v⟩ huv eq
    simp only [X,T,mem_sigma,mem_range,mem_product,mem_pack,Ended] at hxy huv
    obtain ⟨_,⟨⟨_,a,ha,rfl⟩,hi⟩,_⟩ := hxy
    obtain ⟨_,⟨⟨_,b,hb',rfl⟩,hj⟩,_⟩ := huv
    obtain ⟨rfl,rfl⟩ := first_unique hb ha hb' eq
    rw [← hi, ← hj]
  · intro u hu
    obtain ⟨hu',hna⟩ := mem_filter.mp hu
    obtain ⟨hq,hl⟩ := mem_pack.mp hu'
    obtain ⟨x,y,hx,rfl⟩ := first_split hm hna
    obtain ⟨hp,hd⟩ := (he x y).mp hq
    refine ⟨⟨(x++M).length,x++M,y⟩,?_,rfl⟩
    rw [List.length_append] at hl
    simp only [X,T,mem_sigma,mem_range,mem_product,mem_pack]
    exact ⟨by omega,⟨⟨hp,x,hx,rfl⟩,trivial⟩,hd,by omega⟩

lemma split_count {M : Word} {P Q D : Word → Prop}
    (hm : M ≠ [])
    (hb : ∀ x y z : Word, z ≠ [] → M = x ++ z → M = z ++ y → z = M)
    (he : ∀ x y, Q (x ++ M ++ y) ↔ P (x ++ M) ∧ D y)
    (n : ℕ) :
    (wcount Q n : ℝ) = wcount (stopped M Q) n +
      ∑ i ∈ range (n+1), (wcount (Ended M P) i:ℝ) * wcount D (n-i) := by
  have hp : pack (stopped M Q) n = (pack Q n).filter (Avoid M) := by
    ext u
    simp only [mem_pack,stopped,mem_filter]
    tauto
  have heq := containing hm hb he n
  have hnat : wcount Q n = wcount (stopped M Q) n +
      ∑ i ∈ range (n+1), wcount (Ended M P) i * wcount D (n-i) := by
    rw [wc, wc (stopped M Q), hp, ←heq]
    exact (card_filter_add_card_filter_not _).symm
  exact_mod_cast hnat

lemma stopped_exists {M : Word} {D : Word → Prop}
    (hm : M ≠ []) (hds : ∀ u v, D (u ++ v) → D v)
    {u : Word} (hu : D u) (hna : ¬ Avoid M u) :
    ∃ n, 0 < wcount (stopped M (fun v => D (M ++ v))) n := by
  have h : ∃ n : ℕ, ∃ y : Word, D (M ++ y) ∧ y.length = n := by
    obtain ⟨x,y,_,rfl⟩ := first_split hm hna
    exact ⟨_,y,hds x _ (by rwa [← List.append_assoc]),rfl⟩
  obtain ⟨y,hy,hl⟩ := Nat.find_spec h
  refine ⟨_,wc_pos (u := y) ⟨hy,?_⟩ hl⟩
  by_contra! ha
  obtain ⟨a,b,_,rfl⟩ := first_split hm ha
  have hd : D (M ++ b) := hds (M ++ a) _ (by simpa only [List.append_assoc] using hy)
  have hle : Nat.find h ≤ b.length := Nat.find_min' h ⟨b,hd,rfl⟩
  have ht : 0 < M.length := List.length_pos_iff.mpr hm
  simp only [List.length_append] at hl
  omega

end Marked

open Marked in
theorem marker_cauchy
    (M : Word) (L D : Word → Prop) (hd0 : D [])
    (hdl : ∀ u, D u → L u)
    (hds : ∀ u v, D (u ++ v) → D v)
    (hls : ∀ u v w, L (u ++ v ++ w) → L v)
    (hm : M ≠ [])
    (hborder : ∀ x y z : Word, z ≠ [] → M = x ++ z → M = z ++ y → z = M)
    (hlm : L M) (hlmm : L (M ++ M))
    (hlmtm : ∃ t : Letter, L (M ++ [t] ++ M) ∧ Avoid M [t])
    (hsync : ∀ u v, L (u ++ M) → D (M ++ v) → D (u ++ M ++ v))
    (hall : ∀ n : ℕ, ∃ u : Word, L u ∧ Avoid M u ∧ u.length = n)
    (enc : Word → Word → Word) (tag : Word → Word → ℕ)
    (H d : ℕ) (hH : 0 < H)
    (he : ∀ u v, L u → Avoid M u → D v →
      D (enc u v) ∧ ¬ Avoid M (enc u v) ∧
      (enc u v).length ≤ u.length + v.length + d ∧ tag u v < H)
    (hei : ∀ u v x y, L u → Avoid M u → D v → L x → Avoid M x → D y →
      enc u v = enc x y → tag u v = tag x y → u = x ∧ v = y) :
    CauchySeq (fun n => (wcount D (n+1) : ℝ) / wcount D n) := by
  let U : Word → Prop := fun y => D (M ++ y)
  let P : Word → Prop := fun x => L (M ++ x)
  have hw : 0 < M.length := List.length_pos_iff.mpr hm
  have hdl' (x y : Word) : D (x ++ M ++ y) ↔ L (x ++ M) ∧ U y := by
    constructor
    · intro h
      exact ⟨hls [] _ y (by simpa using hdl _ h),hds x _ (by rwa [← List.append_assoc])⟩
    · exact fun h => hsync x y h.1 h.2
  have hul (x y : Word) : U (x ++ M ++ y) ↔ P (x ++ M) ∧ U y := by
    simpa only [U,P,List.append_assoc] using hdl' (M ++ x) y
  refine renewal_cauchy M.length d H hw hH (fun n => wcount D n)
    (fun n => wcount U n) (fun n => wcount (stopped M U) n)
    (fun n => wcount (Ended M P) n) (fun n => wcount (Ended M L) n)
    (fun n => wcount (stopped M D) n) (fun n => wcount (stopped M L) n)
    (fun n => by positivity) (fun n => by positivity) (fun n => by positivity)
    (fun n => by positivity) (fun n => by positivity) (fun n => by positivity)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (split_count hm hborder hul) (split_count hm hborder hdl') (weighted_encoding he hei)
  · exact_mod_cast wc_nil hd0
  · intro n
    obtain ⟨u,hl,ha,hn⟩ := hall n
    exact_mod_cast (wc_pos (P := stopped M L) (u := u) ⟨hl,ha⟩ hn :
      1 ≤ wcount (stopped M L) n)
  · intro n
    exact_mod_cast wc_ternary (stopped M L) n
  · intro n
    exact_mod_cast wc_mono (P := stopped M D) (Q := stopped M L)
      (fun u h => ⟨hdl u h.1,h.2⟩) n
  · intro n
    exact_mod_cast wc_mono (P := stopped M U) (Q := stopped M L)
      (fun u h => ⟨hls M u [] (by simpa using hdl _ h.1),h.2⟩) n
  · intro i j
    exact_mod_cast submult (M := M) hls i j
  · intro n hn
    exact_mod_cast ended_zero L n hn
  · intro n hn
    exact_mod_cast ended_zero P n hn
  · intro n
    exact_mod_cast ended_bound (M := M) (P := L) (L := L)
      (fun x h => hls [] x M (by simpa using h)) n
  · intro n
    exact_mod_cast ended_bound (M := M) (P := P) (L := L)
      (fun x h => hls M x M (by simpa [P] using h)) n
  · exact_mod_cast wc_pos (P := Ended M L) (u := M)
      ⟨hlm,[],avoid_nil hm,rfl⟩ rfl
  · exact_mod_cast wc_pos (P := Ended M P) (u := M)
      ⟨hlmm,[],avoid_nil hm,rfl⟩ rfl
  · obtain ⟨t,hlt,hat⟩ := hlmtm
    exact_mod_cast wc_pos (P := Ended M P) (u := [t] ++ M)
      ⟨by simpa [P] using hlt,[t],hat,rfl⟩
      (show ([t] ++ M).length = M.length + 1 by simp [Nat.add_comm])
  · obtain ⟨hd,ha,_⟩ := he [] [] (hdl _ hd0) (avoid_nil hm) hd0
    obtain ⟨n,hp⟩ := stopped_exists hm hds hd ha
    exact ⟨n,by exact_mod_cast hp⟩

end

end GaussianRatio

/-! ## Choice of marker and application of the renewal criterion. -/

namespace GaussianRatio

open Complex ComplexConjugate

noncomputable section

lemma grow_head {a : Chain} (e : a ≠ []) :
    ∃ m : Chain, m.length = a.length ∧ line m = tr :: line a := by
  cases a with
  | nil => contradiction
  | cons k c =>
    let l : Tile := ⟨k.val+1,le_trans k.property (Nat.le_succ _)⟩
    refine ⟨l::c,rfl,?_⟩
    rw [line_cons,line_cons,piece,piece,show l.val=k.val+1 from rfl,rep_succ]
    rfl

lemma repeated (k : Tile) (n : ℕ) :
    line (List.replicate n k) = (List.replicate n (rep tr k.val ++ [sw])).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,line_cons,ih,List.flatten_cons]
    rfl

lemma gaussian_cauchy (k : Tile) (n : ℕ) (hn : 150002 ≤ n) :
    CauchySeq (fun i => (wcount D (i+1) : ℝ) / wcount D i) := by
  let a : Chain := List.replicate n k
  have l : 150002 ≤ a.length := by simpa [a] using hn
  obtain ⟨m,e,p⟩ := grow_head (a:=a) (by intro z; simp [z] at l)
  have lm : 150002 ≤ m.length := e.symm ▸ l
  have hm : line m ≠ [] := by rw [p]; simp
  have q : line m = tr :: (List.replicate n (rep tr k.val ++ [sw])).flatten :=
    p.trans (congrArg (tr :: ·) (repeated k n))
  obtain ⟨hb,ha⟩ := border k.val n (by have := k.property; omega) (by omega)
  rw [←q] at hb ha
  let V := line (a++m++a++(a++a))
  have hv : ∃ x y : Word, V = x ++ line m ++ y :=
    ⟨line a,line a++line a++line a,by simp [V]⟩
  obtain ⟨enc,tag,H,d,hH,hz,hy⟩ :=
    bounded_coding (line a) V (line m) hv (encoded a m l)
  have h2 : L (line m ++ line m) := by simpa using chain_L (m++m)
  obtain ⟨t,_,ht⟩ := grow_head (a:=m) (by intro z; simp [z] at lm)
  have h3 : L (line m ++ [tr] ++ line m) := by
    simpa [ht] using chain_L (m++t)
  exact marker_cauchy (line m) L D d0 d_l d_suf l_sub hm hb (chain_L m)
    h2 ⟨tr,h3,ha 1⟩ (sync lm)
    (fun j => ⟨rep tr j,only_T j,ha j,rep_len tr j⟩) enc tag H d hH hz hy

theorem spheres_cauchy :
    CauchySeq (fun i => (wcount D (i+1) : ℝ) / wcount D i) :=
  gaussian_cauchy ⟨200200,le_rfl⟩ 150002 le_rfl


end
end GaussianRatio

/-! ## Return from the extended plane to the exact generation sets. -/

namespace GaussianRatio

open OMA.S_oeis_a245264 Filter

noncomputable section

namespace Spheres

/-- A ball for the original graph, which does not admit inversion at zero. -/
def reached (n : ℕ) : Set ℂ := (state n).2

def neighbor (x y : ℂ) : Prop :=
  y = x + 1 ∨ y = Complex.I * x ∨ (x ≠ 0 ∧ y = x⁻¹)

lemma reached_succ (n : ℕ) {y : ℂ} :
    y ∈ reached (n+1) ↔ y ∈ reached n ∨ y ∈ gen (n+1) := Iff.rfl

lemma gen_succ (n : ℕ) {y : ℂ} :
    y ∈ gen (n+1) ↔ (∃ x ∈ gen n, neighbor x y) ∧ y ∉ reached n := Iff.rfl

lemma sphere (n : ℕ) {y : ℂ} :
    y ∈ gen (n+1) ↔ y ∈ reached (n+1) ∧ y ∉ reached n := by
  rw [reached_succ]
  exact ⟨fun hy => ⟨Or.inr hy, ((gen_succ _).mp hy).2⟩,
    fun h => h.1.resolve_left h.2⟩

lemma subset (n : ℕ) : gen n ⊆ reached n := by
  cases n with
  | zero => exact fun _ h => h
  | succ n => exact fun _ h => (reached_succ _).mpr (Or.inr h)

lemma mono : Monotone reached :=
  monotone_nat_of_le_succ fun _ _ h => (reached_succ _).mpr (Or.inl h)

lemma zero (n : ℕ) : 0 ∈ reached n :=
  mono (Nat.zero_le n) (show (0:ℂ) ∈ reached 0 from Set.mem_singleton _)

lemma advance {x y : ℂ} (h : neighbor x y) (n : ℕ) (hx : x ∈ reached n) :
    y ∈ reached (n+1) := by
  have new (k : ℕ) (hk : x ∈ gen k) : y ∈ reached (k+1) := by
    rw [reached_succ, gen_succ]
    by_cases p : y ∈ reached k
    · exact Or.inl p
    · exact Or.inr ⟨⟨x,hk,h⟩,p⟩
  induction n with
  | zero => exact new 0 hx
  | succ n ih =>
    rcases (reached_succ n).mp hx with old | recent
    · exact mono (Nat.le_succ _) (ih old)
    · exact new _ recent

lemma pt_cons (i : Letter) (w : Word) :
    point (i :: w) = ev (symb i) (point w) := by
  rw [point, run_cons, ev_mul, point]

lemma run_of_reached (n : ℕ) (y : ℂ) (hy : y ∈ reached n) :
    ∃ w : Word, point w = some y ∧ w.length ≤ n := by
  induction n generalizing y with
  | zero =>
    have e : y = 0 := hy
    exact ⟨[], by rw [e]; rfl, le_rfl⟩
  | succ n ih =>
    rcases (reached_succ _).mp hy with old | fresh
    · obtain ⟨w,hw,h⟩ := ih y old
      exact ⟨w,hw,Nat.le_succ_of_le h⟩
    obtain ⟨⟨x,hx,ne⟩,_⟩ := (gen_succ n).mp fresh
    obtain ⟨w,hw,h⟩ := ih x (subset n hx)
    rcases ne with rfl | rfl | ⟨hn,rfl⟩
    · exact ⟨tr :: w, by rw [pt_cons,hw,symb_tr,T_fin], Nat.succ_le_succ h⟩
    · exact ⟨rt :: w, by rw [pt_cons,hw,symb_rt,R_fin], Nat.succ_le_succ h⟩
    · exact ⟨sw :: w, by rw [pt_cons,hw,symb_sw,S_fin hn], Nat.succ_le_succ h⟩

/-- An excursion through infinity can only leave it at zero. -/
lemma reached_of_run {w : Word} {y : ℂ} (hy : point w = some y) :
    y ∈ reached w.length := by
  induction w generalizing y with
  | nil =>
    change some (0:ℂ) = some y at hy
    rw [← Option.some.inj hy]
    exact zero _
  | cons i v ih =>
    rw [pt_cons] at hy
    cases h : point v with
    | none =>
      rw [h] at hy
      rcases letters i with rfl | rfl | rfl <;> simp at hy
      rw [← hy]
      exact zero _
    | some x =>
      rw [h] at hy
      apply advance (x := x) _ v.length (ih h)
      rcases letters i with rfl | rfl | rfl
      · exact Or.inl (Option.some.inj hy).symm
      · exact Or.inr (Or.inl (Option.some.inj hy).symm)
      · by_cases hx : x = 0
        · simp [hx] at hy
        rw [symb_sw,S_fin hx] at hy
        exact Or.inr (Or.inr ⟨hx,(Option.some.inj hy).symm⟩)

def dest (w : Word) : ℂ := (point w).getD 0

lemma finite_dest {w : Word} (hd : D w) (hl : 2 ≤ w.length) :
    point w = some (dest w) := by
  unfold dest
  cases h : point w with
  | some z => rfl
  | none =>
    have hf := d_min hd [sw] (by simp [point] at h ⊢; rw [h])
    have : w.length ≤ 1 := hf
    omega

lemma count_eq (n : ℕ) (hn : 2 ≤ n) :
    wcount D n = (gen n).ncard := by
  cases n with
  | zero => omega
  | succ n =>
    apply Set.ncard_congr (fun w _ => dest w)
    · rintro w ⟨hw,hl⟩
      have he := finite_dest hw (by omega)
      apply (sphere _).mpr
      refine ⟨hl ▸ reached_of_run he,?_⟩
      intro old
      obtain ⟨x,hx,hxl⟩ := run_of_reached _ _ old
      have := d_min hw x (hx.trans he.symm)
      omega
    · rintro u v ⟨hu,hul⟩ ⟨hv,hvl⟩ e
      exact d_uniq hu hv ((finite_dest hu (by omega)).trans
        ((congrArg some e).trans (finite_dest hv (by omega)).symm))
    · intro y hy
      obtain ⟨hny,hnot⟩ := (sphere _).mp hy
      obtain ⟨u,hu,hul⟩ := run_of_reached _ _ hny
      obtain ⟨v,hv,he⟩ := d_exists u
      have hsy := he.trans hu
      have hvl : v.length = n+1 := by
        have hle := (d_min hv u he.symm).trans hul
        have hlt : ¬ v.length ≤ n := fun h => hnot (mono h (reached_of_run hsy))
        omega
      exact ⟨v,⟨hv,hvl⟩,by simp [dest,hsy]⟩

end Spheres

lemma finish (h : CauchySeq (fun n => (wcount D (n+1) : ℝ) / wcount D n)) :
    OMA.R_oeis_a245264_R1.H1 := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete h
  suffices Tendsto (fun n => ((gen (n+1)).ncard : ℝ) / (gen n).ncard)
      atTop (nhds z) from this.cauchySeq
  apply hz.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [Spheres.count_eq _ hn, Spheres.count_eq _ (show 2 ≤ n+1 by omega)]

end

end GaussianRatio

theorem result : OMA.R_oeis_a245264_R1.H1 :=
  GaussianRatio.finish GaussianRatio.spheres_cauchy

end Child0

-- Adapted from proofs/oeis-a245264.R1.H2.lean.
namespace Child1

-- Credit: @damred

/-!
# Uniform growth of the Gaussian rational tree

Write T, R, S for translation by one, multiplication by i, and inversion.
We pack three regions of the *ball*, not the sphere, by words of length at
most four.  The separating circles are checked using only real inequalities.
The resulting three recurrences admit the subsolution
`(10,19,21) * (203/100)^m`.  Moving an arbitrary ball into the first region
and comparing balls to spheres gives the uniform block bound.  No existence
of the consecutive-ratio limit (the separate H1) is assumed or asserted.

See the original statement (PR 73257) and block criterion (PR 162218).
Desk note 2425551 on A245264 reports another approach to H2 through
a depth-13 disk packing. Here three regions and short words suffice.
-/

namespace GaussianGrowth

open OMA.S_oeis_a245264 Set Complex

noncomputable section

def ball (n : ℕ) := (state n).2
def T (z : ℂ) := z + 1
def R (z : ℂ) := I * z
def S (z : ℂ) := z⁻¹

lemma injT : Function.Injective T := fun _ _ h => add_right_cancel h
lemma injR : Function.Injective R := fun _ _ h => mul_left_cancel₀ I_ne_zero h
lemma injS : Function.Injective S := inv_injective

lemma layers (n : ℕ) : ball (n+1) = ball n ∪ gen (n+1) := by
  rw [ball, gen, state]
  rfl

lemma finite_gen (n : ℕ) : (gen n).Finite :=
  (ParallelA245264.generations_are_finite_and_nonempty n).1

lemma finite_ball (n : ℕ) : (ball n).Finite := by
  induction n with
  | zero => exact finite_singleton _
  | succ n ih => rw [layers]; exact ih.union (finite_gen _)

lemma mono_ball : Monotone ball := by
  apply monotone_nat_of_le_succ
  intro n
  rw [layers]
  exact subset_union_left

lemma moves {z : ℂ} {n : ℕ} (hz : z ∈ ball n) :
    T z ∈ ball (n+1) ∧ R z ∈ ball (n+1) ∧ S z ∈ ball (n+1) := by
  have step' {k : ℕ} (hg : z ∈ gen k) (hb : z ∈ ball k) :
      T z ∈ ball (k+1) ∧ R z ∈ ball (k+1) ∧ S z ∈ ball (k+1) := by
    have add {y : ℂ} (h : y = T z ∨ y = R z ∨ (z ≠ 0 ∧ y = S z)) : y ∈ ball (k+1) := by
      rw [layers]
      by_cases old : y ∈ ball k
      · exact Or.inl old
      · right
        unfold gen
        rw [state]
        exact ⟨⟨z, hg, h⟩, old⟩
    refine ⟨add (.inl rfl), add (.inr (.inl rfl)), ?_⟩
    by_cases h : z = 0
    · subst z
      simpa [S] using mono_ball (Nat.le_succ k) hb
    exact add (.inr (.inr ⟨h, rfl⟩))
  induction n with
  | zero => exact step' hz hz
  | succ n ih =>
    have hz' := hz
    rw [layers] at hz'
    rcases hz' with old | recent
    · obtain ⟨a,b,c⟩ := ih old
      have inc := mono_ball (Nat.le_succ (n+1))
      exact ⟨inc a, inc b, inc c⟩
    exact step' recent hz

lemma mt {z : ℂ} {n : ℕ} (h : z ∈ ball n) : T z ∈ ball (n+1) := (moves h).1
lemma mr {z : ℂ} {n : ℕ} (h : z ∈ ball n) : R z ∈ ball (n+1) := (moves h).2.1
lemma ms {z : ℂ} {n : ℕ} (h : z ∈ ball n) : S z ∈ ball (n+1) := (moves h).2.2

def mass (A : Set ℂ) : ℝ := A.ncard

lemma mass_nn (A : Set ℂ) : 0 ≤ mass A := Nat.cast_nonneg _

lemma mass_le {A B : Set ℂ} (h : A ⊆ B) (hb : B.Finite) : mass A ≤ mass B :=
  Nat.cast_le.mpr (ncard_le_ncard h hb)

lemma mass_union (A B : Set ℂ) : mass (A ∪ B) ≤ mass A + mass B := by
  unfold mass
  exact_mod_cast ncard_union_le A B

lemma fan (n : ℕ) : mass (gen (n+1)) ≤ 3 * mass (gen n) := by
  let a := T '' gen n
  let b := R '' gen n
  let c := S '' gen n
  have sub : gen (n+1) ⊆ a ∪ (b ∪ c) := by
    intro y hy
    unfold gen at hy
    rw [state] at hy
    obtain ⟨⟨z, hz, move⟩, _⟩ := hy
    rcases move with h | h | ⟨_, h⟩
    · exact Or.inl ⟨z,hz,h.symm⟩
    · exact Or.inr (Or.inl ⟨z,hz,h.symm⟩)
    · exact Or.inr (Or.inr ⟨z,hz,h.symm⟩)
  have fin := finite_gen n
  have h := (mass_le sub ((fin.image T).union ((fin.image R).union (fin.image S)))).trans
    (mass_union a (b ∪ c))
  have g := mass_union b c
  simp only [a,b,c,mass,ncard_image_of_injective _ injT,ncard_image_of_injective _ injR,
    ncard_image_of_injective _ injS] at h g ⊢
  linarith

lemma forward (n m : ℕ) :
    mass (ball (n+m)) + mass (gen (n+m)) ≤
      mass (ball n) + 6^m * mass (gen n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, layers, pow_succ]
    have u := mass_union (ball (n+m)) (gen (n+m+1))
    have v := mass_le (mono_ball (Nat.le_add_right n m)) (finite_ball (n+m))
    linarith [fan (n+m)]

-- Three open regions. No partition assumption is necessary.
def A (z : ℂ) : Prop := 1 < z.re ∧ 1 < z.im
def B (z : ℂ) : Prop := 1 < z.re ∧ 0 < z.im ∧ z.im < 1
def F (z : ℂ) : Prop := 1 < z.re ∧ -1 < z.im ∧ z.im < 0
def U (z : ℂ) : Prop := 1 < z.re ∧ 0 < z.im

-- Every packed word ends in T.  Test the point just before this last T.
def tagA (z : ℂ) : ℕ := if 1 < z.re then 0 else 1

def tagB (z : ℂ) : ℕ :=
  if 1 < z.re then 0 else if normSq z < z.im then 1 else if normSq z < z.re then 2 else 3

def tagF (z : ℂ) : ℕ :=
  if 1 < z.re then 0 else if normSq z < z.re then 1 else if normSq z < -z.im then 2 else 3

lemma A0 {z : ℂ} (h : A z) : A (T z) ∧ tagA z = 0 := by
  simp [A, T, tagA, h.1, h.2, show 0 < z.re by linarith [h.1]]

lemma A1 {z : ℂ} (h : F z) : A (T (R z)) ∧ tagA (R z) = 1 := by
  rcases h with ⟨a,b,c⟩
  simp [A, T, R, tagA, a, c, show ¬ 1 < -z.im by linarith]

lemma B0 {z : ℂ} (h : B z) : B (T z) ∧ tagB z = 0 := by
  simp [B,T,tagB,h.1,h.2,show 0 < z.re by linarith [h.1]]

lemma F0 {z : ℂ} (h : F z) : F (T z) ∧ tagF z = 0 := by
  simp [F,T,tagF,h.1,h.2,show 0 < z.re by linarith [h.1]]

lemma coords {z : ℂ} (h : 1 < z.re) :
    0 < (S z).re ∧ (S z).re < 1 ∧ normSq (S z) < (S z).re ∧
    -1/2 < (S z).im ∧ (S z).im < 1/2 := by
  have u : z.re < normSq z := by nlinarith [re_sq_le_normSq z]
  have p : 0 < normSq z := by linarith
  have a := normSq_apply z
  rw [S, inv_re, inv_im, normSq_inv, ← one_div]
  refine ⟨div_pos (by linarith) p, (div_lt_one p).mpr u,
    (div_lt_div_iff_of_pos_right p).mpr h, (lt_div_iff₀ p).mpr ?_, (div_lt_iff₀ p).mpr ?_⟩
  · nlinarith [sq_nonneg (z.im-1)]
  · nlinarith [sq_nonneg (z.im+1)]

lemma norm_pos' {z : ℂ} (h : 1 < z.re) : 0 < normSq z := by
  nlinarith [re_sq_le_normSq z]

lemma north {z : ℂ} (h : U z) : (S z).im < 0 := by
  rw [S, inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h.2) (norm_pos' h.1)

lemma south {z : ℂ} (h : F z) : 0 < (S z).im ∧ (S z).im < normSq (S z) := by
  have p := norm_pos' h.1
  rw [S, inv_im, normSq_inv, ← one_div]
  exact ⟨div_pos (neg_pos.mpr h.2.2) p,
    (div_lt_div_iff_of_pos_right p).mpr (by linarith [h.2.1])⟩

lemma sr (z : ℂ) : S (R z) = -R (S z) := by simp [R, S, mul_comm]

lemma B1 {z : ℂ} (h : U z) :
    B (T (R (S z))) ∧ tagB (R (S z)) = 1 := by
  obtain ⟨a,b,c,d,_⟩ := coords h.1
  simp [B,T,tagB,R,normSq_mul,normSq_I,a,b,c,north h,show ¬ 1 < -(S z).im by linarith]

lemma B2 {z : ℂ} (h : F z) : B (T (S z)) ∧ tagB (S z) = 2 := by
  obtain ⟨a,b,c,_,e⟩ := coords h.1
  obtain ⟨g,f⟩ := south h
  simp [B,T,tagB,a,g,b.not_gt,f.not_gt,c,show (S z).im < 1 by linarith]

lemma F1 {z : ℂ} (h : U z) : F (T (S z)) ∧ tagF (S z) = 1 := by
  obtain ⟨a,b,c,d,_⟩ := coords h.1
  simp [F,T,tagF,a,b.not_gt,c,north h,show -1 < (S z).im by linarith]

lemma F2 {z : ℂ} (h : F z) :
    F (T (S (R z))) ∧ tagF (S (R z)) = 2 := by
  obtain ⟨a,b,c,_,e⟩ := coords h.1
  obtain ⟨g,f⟩ := south h
  rw [sr]
  simp [F,T,tagF,R,normSq_mul,normSq_I,a,b,c,f.not_gt,g,
    show ¬ 1 < (S z).im by linarith]

lemma after_shift {w : ℂ} (a : -1/2 < w.re) (b : w.re < 0)
    (c : -w.re < normSq w) :
    0 < (T w).re ∧ (T w).re < 1 ∧ (T w).re < normSq (T w) ∧
      (T w).im < normSq (T w) ∧ -(T w).im < normSq (T w) := by
  have t : 1/2 < (T w).re := by simp only [T,add_re,one_re]; linarith
  have u : (T w).re < normSq (T w) := by
    rw [normSq_apply] at c ⊢
    simp only [T,add_re,one_re,add_im,one_im,add_zero]
    linarith
  refine ⟨by linarith, by simp [T,b], u, ?_, ?_⟩
  · rw [normSq_apply]
    nlinarith [sq_nonneg ((T w).im-1/2)]
  · rw [normSq_apply]
    nlinarith [sq_nonneg ((T w).im+1/2)]

lemma B3 {z : ℂ} (h : F z) :
    B (T (T (R (S z)))) ∧ tagB (T (R (S z))) = 3 := by
  obtain ⟨a,b,_,_,e⟩ := coords h.1
  obtain ⟨g,f⟩ := south h
  obtain ⟨w,x,y,v,_⟩ := after_shift (w := R (S z))
    (by simp [R]; linarith) (by simp [R,g]) (by simpa [R,normSq_mul] using f)
  refine ⟨⟨?_,?_,?_⟩, ?_⟩
  · simpa only [T,add_re,one_re,lt_add_iff_pos_left] using w
  · simpa [T,R] using a
  · simpa [T,R] using b
  simp [tagB,x.not_gt,v.not_gt,y.not_gt]

lemma F3 {z : ℂ} (h : B z) :
    F (T (T (S (R z)))) ∧ tagF (T (S (R z))) = 3 := by
  obtain ⟨a,b,_,d,_⟩ := coords h.1
  have p := norm_pos' h.1
  have g := north (show U z from ⟨h.1,h.2.1⟩)
  have f : -(S z).im < normSq (S z) := by
    rw [S, inv_im, normSq_inv, ← one_div, ← neg_div, neg_neg]
    exact (div_lt_div_iff_of_pos_right p).mpr h.2.2
  rw [sr]
  obtain ⟨w,x,y,_,v⟩ := after_shift (w := -R (S z))
    (by simpa [R] using d) (by simpa [R] using g) (by simpa [R,normSq_mul] using f)
  refine ⟨⟨?_,?_,?_⟩, ?_⟩
  · simpa only [T,add_re,one_re,lt_add_iff_pos_left] using w
  · simpa [T,R] using b
  · simpa [T,R] using a
  simp [tagF,x.not_gt,y.not_gt,v.not_gt]

-- Disjoint cells let us add counts of images without counting collisions.
def sector (p : ℂ → Prop) (n : ℕ) : Set ℂ := {z | z ∈ ball n ∧ p z}
def num (p : ℂ → Prop) (n : ℕ) := mass (sector p n)

lemma sf (p : ℂ → Prop) (n : ℕ) : (sector p n).Finite :=
  (finite_ball n).subset fun _ h => h.1

lemma num_le (p : ℂ → Prop) (n : ℕ) : num p n ≤ mass (ball n) :=
  mass_le (fun _ h => h.1) (finite_ball n)

lemma num_mono (p : ℂ → Prop) : Monotone (num p) := by
  intro i j h
  exact mass_le (fun _ hz => ⟨mono_ball h hz.1,hz.2⟩) (sf p j)

lemma pack {X Y W : Set ℂ} (hw : W.Finite) (hx : X ⊆ W) (hy : Y ⊆ W)
    (sep : ∀ z, z ∈ X → z ∈ Y → False) : mass X + mass Y ≤ mass W := by
  have u := mass_le (union_subset hx hy) hw
  unfold mass at *
  rw [ncard_union_eq (disjoint_left.mpr (fun {z} => sep z)) (hw.subset hx) (hw.subset hy),
    Nat.cast_add] at u
  exact u

lemma upper (n : ℕ) : num A n + num B n ≤ num U n := by
  refine pack (sf U n) ?_ ?_ ?_
  · exact fun _ h => ⟨h.1,h.2.1,lt_trans zero_lt_one h.2.2⟩
  · exact fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  · exact fun _ h k => (not_lt.mpr h.2.2.le) k.2.2.2

def cell (W : Set ℂ) (tag : ℂ → ℕ) (i : ℕ) := {z | z ∈ W ∧ tag (z-1) = i}

lemma cf {W : Set ℂ} (hw : W.Finite) (tag : ℂ → ℕ) (i : ℕ) :
    (cell W tag i).Finite := hw.subset fun _ h => h.1

lemma pack2 {W : Set ℂ} (hw : W.Finite) (tag : ℂ → ℕ) :
    mass (cell W tag 0) + mass (cell W tag 1) ≤ mass W :=
  pack hw (fun _ h => h.1) (fun _ h => h.1)
    (fun _ h k => Nat.zero_ne_one (h.2.symm.trans k.2))

lemma pack4 {W : Set ℂ} (hw : W.Finite) (tag : ℂ → ℕ) :
    mass (cell W tag 0) + mass (cell W tag 1) + mass (cell W tag 2) +
    mass (cell W tag 3) ≤ mass W := by
  let u := cell W tag 0 ∪ cell W tag 1
  let v := cell W tag 2 ∪ cell W tag 3
  have hu : u ⊆ W := union_subset (fun _ h => h.1) (fun _ h => h.1)
  have hv : v ⊆ W := union_subset (fun _ h => h.1) (fun _ h => h.1)
  rw [add_assoc _ (mass (cell W tag 2))]
  apply le_trans _ (pack hw hu hv ?_)
  · exact add_le_add
      (pack (hw.subset hu) subset_union_left subset_union_right
        (fun _ h k => Nat.zero_ne_one (h.2.symm.trans k.2)))
      (pack (hw.subset hv) subset_union_left subset_union_right
        (fun _ h k => (by decide : (2 : ℕ) ≠ 3) (h.2.symm.trans k.2)))
  intro z hz kz
  rcases hz with h | h <;> rcases kz with k | k <;>
    have eq := h.2.symm.trans k.2 <;> contradiction

lemma count_edge {p q : ℂ → Prop} {n m i : ℕ} {tag : ℂ → ℕ}
    (g : ℂ → ℂ) (inj : Function.Injective g)
    (reach : ∀ {z}, z ∈ ball n → T (g z) ∈ ball m)
    (place : ∀ {z}, p z → q (T (g z)) ∧ tag (g z) = i) :
    num p n ≤ mass (cell (sector q m) tag i) := by
  apply Nat.cast_le.mpr
  refine ncard_le_ncard_of_injOn (T ∘ g) ?_ (injT.comp inj).injOn (cf (sf q m) tag i)
  intro z hz
  obtain ⟨a,b⟩ := place hz.2
  exact ⟨⟨reach hz.1,a⟩,by simpa [T] using b⟩

-- The three recurrences have word lengths (1,2), (1,3,2,4), (1,2,3,4).
lemma recA (n : ℕ) :
    num A (n+3) + num F (n+2) ≤ num A (n+4) := by
  apply le_trans _ (pack2 (sf A (n+4)) tagA)
  exact add_le_add (count_edge id Function.injective_id (fun h => mt h) A0)
    (count_edge R injR (fun h => mt (mr h)) A1)

lemma recB (n : ℕ) :
    num B (n+3) + (num A (n+1) + num B (n+1)) + num F (n+2) + num F n ≤ num B (n+4) := by
  apply le_trans _ (pack4 (sf B (n+4)) tagB)
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact count_edge id Function.injective_id (fun h => mt h) B0
  · exact (upper _).trans (count_edge (R ∘ S) (injR.comp injS) (fun h => mt (mr (ms h))) B1)
  · exact count_edge S injS (fun h => mt (ms h)) B2
  · exact count_edge (T ∘ R ∘ S) (injT.comp (injR.comp injS))
      (fun h => mt (mt (mr (ms h)))) B3

lemma recF (n : ℕ) :
    num F (n+3) + (num A (n+2) + num B (n+2)) + num F (n+1) + num B n ≤ num F (n+4) := by
  apply le_trans _ (pack4 (sf F (n+4)) tagF)
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact count_edge id Function.injective_id (fun h => mt h) F0
  · exact (upper _).trans (count_edge S injS (fun h => mt (ms h)) F1)
  · exact count_edge (S ∘ R) (injS.comp injR) (fun h => mt (ms (mr h))) F2
  · exact count_edge (T ∘ S ∘ R) (injT.comp (injS.comp injR))
      (fun h => mt (mt (ms (mr h)))) F3

-- Rotate into the lower right quadrant, then use T,T,R,T,T.
def corner (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im ≤ 0

lemma cover (n : ℕ) : mass (ball n) ≤ 4 * num corner (n+3) := by
  let cut (g : ℂ → ℂ) := sector (fun z => corner (g z)) n
  have h (g : ℂ → ℂ) (hi : Function.Injective g)
      (hg : ∀ {z}, z ∈ ball n → g z ∈ ball (n+3)) :
      mass (cut g) ≤ num corner (n+3) := by
    apply Nat.cast_le.mpr
    exact ncard_le_ncard_of_injOn g (fun _ hz => ⟨hg hz.1,hz.2⟩) hi.injOn (sf _ _)
  let a := cut id
  let b := cut R
  let c := cut (R ∘ R)
  let d := cut (R ∘ R ∘ R)
  have inc : ball n ⊆ (a ∪ b) ∪ (c ∪ d) := by
    intro z hz
    rcases le_total 0 z.re with x | x <;> rcases le_total z.im 0 with y | y
    · exact Or.inl (Or.inl ⟨hz,x,y⟩)
    · exact Or.inr (Or.inr ⟨hz,by simpa [corner,R] using And.intro y x⟩)
    · exact Or.inl (Or.inr ⟨hz,by simpa [corner,R] using And.intro y x⟩)
    · exact Or.inr (Or.inl ⟨hz,by simpa [corner,R] using And.intro x y⟩)
  have fin (g : ℂ → ℂ) : (cut g).Finite := sf _ _
  have f : ((a ∪ b) ∪ (c ∪ d)).Finite :=
    ((fin id).union (fin R)).union ((fin (R ∘ R)).union (fin (R ∘ R ∘ R)))
  have ha : mass a ≤ num corner (n+3) :=
    h id Function.injective_id (fun hz => mono_ball (by omega) hz)
  have hb : mass b ≤ num corner (n+3) :=
    h R injR (fun hz => mono_ball (by omega) (mr hz))
  have hc : mass c ≤ num corner (n+3) :=
    h (R ∘ R) (injR.comp injR) (fun hz => mono_ball (by omega) (mr (mr hz)))
  have hd : mass d ≤ num corner (n+3) :=
    h (R ∘ R ∘ R) (injR.comp (injR.comp injR)) (fun hz => mr (mr (mr hz)))
  linarith only [ha,hb,hc,hd,mass_le inc f,mass_union (a ∪ b) (c ∪ d),
    mass_union a b,mass_union c d]

lemma corner_shift (n : ℕ) : num corner n ≤ num A (n+5) := by
  apply Nat.cast_le.mpr
  refine ncard_le_ncard_of_injOn (T ∘ T ∘ R ∘ T ∘ T) ?_
    (injT.comp (injT.comp (injR.comp (injT.comp injT)))).injOn (sf A _)
  intro z hz
  refine ⟨mt (mt (mr (mt (mt hz.1)))),?_⟩
  obtain ⟨x,y⟩ := hz.2
  simp [A,T,R]
  constructor <;> linarith

lemma num_nn (p : ℂ → Prop) (n : ℕ) : 0 ≤ num p n := mass_nn _

lemma seeds (n : ℕ) :
    mass (ball n) ≤ 4 * num A (n+11) ∧
    mass (ball n) ≤ 4 * num B (n+11) ∧
    mass (ball n) ≤ 4 * num F (n+11) := by
  have h : mass (ball n) ≤ 4 * num A (n+8) :=
    (cover n).trans (mul_le_mul_of_nonneg_left (corner_shift (n+3)) (by norm_num))
  refine ⟨h.trans (by gcongr; exact num_mono A (by omega)), ?_, ?_⟩
  · linarith only [h, recB (n+7), num_nn B (n+10), num_nn B (n+8),
      num_nn F (n+9), num_nn F (n+7)]
  · have ha : num A (n+8) ≤ num A (n+9) := num_mono A (by omega)
    linarith only [ha,h, recF (n+7), num_nn F (n+10), num_nn B (n+9),
      num_nn F (n+8), num_nn B (n+7)]

def rate : ℝ := 203/100

lemma rate_pos : 0 < rate := by norm_num [rate]

/-- Simultaneously iterate the three disjoint-packing inequalities. -/
lemma growth (n m : ℕ) :
    10 * rate^m * mass (ball n) ≤ 1024 * num A (n+11+m) ∧
    19 * rate^m * mass (ball n) ≤ 1024 * num B (n+11+m) ∧
    21 * rate^m * mass (ball n) ≤ 1024 * num F (n+11+m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m < 4
    · have seed (p : ℂ → Prop) (w : ℝ) (hw : 0 ≤ w) (h : w ≤ 21)
          (hs : mass (ball n) ≤ 4 * num p (n+11)) :
          w * rate^m * mass (ball n) ≤ 1024 * num p (n+11+m) := by
        have r : rate^m ≤ 9 := by
          apply le_trans (pow_le_pow_right₀ (show 1 ≤ rate by norm_num [rate])
            (show m ≤ 3 by omega))
          norm_num [rate]
        have hp := mass_nn (ball n)
        have up : num p (n+11) ≤ num p (n+11+m) := num_mono p (by omega)
        calc
          _ ≤ 21 * 9 * mass (ball n) := mul_le_mul_of_nonneg_right
            (mul_le_mul h r (pow_nonneg rate_pos.le _) (by norm_num)) hp
          _ ≤ _ := by linarith
      obtain ⟨a,b,c⟩ := seeds n
      exact ⟨seed A 10 (by norm_num) (by norm_num) a,
        seed B 19 (by norm_num) (by norm_num) b, seed F 21 (by norm_num) le_rfl c⟩
    obtain ⟨k,rfl⟩ : ∃ k, m = k+4 := ⟨m-4,by omega⟩
    obtain ⟨_,b₀,f₀⟩ := ih k (by omega)
    obtain ⟨a₁,b₁,f₁⟩ := ih (k+1) (by omega)
    obtain ⟨a₂,b₂,f₂⟩ := ih (k+2) (by omega)
    obtain ⟨a₃,b₃,f₃⟩ := ih (k+3) (by omega)
    have nonneg := mul_nonneg (pow_nonneg rate_pos.le k) (mass_nn (ball n))
    have ha := mul_le_mul_of_nonneg_right
      (show 10*rate^4 ≤ 10*rate^3 + 21*rate^2 by norm_num [rate]) nonneg
    have hb := mul_le_mul_of_nonneg_right
      (show 19*rate^4 ≤ 19*rate^3 + 29*rate + 21*rate^2 + 21 by norm_num [rate]) nonneg
    have hf := mul_le_mul_of_nonneg_right
      (show 21*rate^4 ≤ 21*rate^3 + 29*rate^2 + 21*rate + 19 by norm_num [rate]) nonneg
    simp only [pow_add rate k, pow_one, ← Nat.add_assoc] at a₁ b₁ f₁ a₂ b₂ f₂ a₃ b₃ f₃ ⊢
    refine ⟨?_,?_,?_⟩
    · linarith only [ha,a₃,f₂,recA (n+11+k)]
    · linarith only [hb,b₃,a₁,b₁,f₂,f₀,recB (n+11+k)]
    · linarith only [hf,f₃,a₂,b₂,f₁,b₀,recF (n+11+k)]

lemma ball_growth (n m : ℕ) :
    rate^m * mass (ball n) ≤ 1024 * mass (ball (n+11+m)) := by
  have h := (growth n m).1
  have p := mul_nonneg (pow_nonneg rate_pos.le m) (mass_nn (ball n))
  linarith only [h,p,num_le A (n+11+m)]

lemma compare (n : ℕ) : mass (ball n) ≤ 6^23 * mass (gen n) := by
  have h := ball_growth n 12
  have c := mul_le_mul_of_nonneg_right (show 2048 ≤ rate^12 by norm_num [rate])
    (mass_nn (ball n))
  linarith only [h,c,forward n 23,mass_nn (gen (n+23))]

lemma gen_sub (n : ℕ) : gen n ⊆ ball n := by
  cases n with
  | zero => exact fun _ h => h
  | succ n => rw [layers]; exact subset_union_right

/-- A uniform, explicit exponential estimate for the spheres themselves. -/
theorem sphere_growth (n m : ℕ) :
    rate^m * mass (gen n) ≤ (1024 * 6^23) * mass (gen (n+(11+m))) := by
  have h := mul_le_mul_of_nonneg_left (mass_le (gen_sub n) (finite_ball n))
    (pow_nonneg rate_pos.le m)
  rw [← Nat.add_assoc, mul_assoc]
  exact (h.trans (ball_growth n m)).trans
    (mul_le_mul_of_nonneg_left (compare _) (by norm_num))

theorem block : OMA.R_oeis_a245264_R1.H2 := by
  let C : ℝ := 1024 * 6^23
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C * 2^12)
    (show 1 < rate/2 by norm_num [rate])
  rw [div_pow] at hm
  have cp : 0 < C := by unfold C; positivity
  have h : C * (2^(11+m) + 1) ≤ rate^m := by
    apply le_trans _ ((lt_div_iff₀ (by positivity)).mp hm).le
    rw [pow_add, mul_assoc C (2^12)]
    apply mul_le_mul_of_nonneg_left _ cp.le
    linarith only [one_le_pow₀ (show 1 ≤ (2:ℝ) by norm_num) (n := m)]
  refine ⟨11+m,by omega,0,fun n _ => ?_⟩
  have e := (mul_le_mul_of_nonneg_right h (mass_nn (gen n))).trans (sphere_growth n m)
  rw [mul_assoc C (_ + 1)] at e
  have bound := le_of_mul_le_mul_left e cp
  unfold mass at bound
  exact_mod_cast bound

end
end GaussianGrowth

theorem result : OMA.R_oeis_a245264_R1.H2 := GaussianGrowth.block

end Child1

theorem OMA.solution : type_of% @OMA.S_oeis_a245264.main := OMA.R_oeis_a245264_R1.main Child0.result Child1.result
