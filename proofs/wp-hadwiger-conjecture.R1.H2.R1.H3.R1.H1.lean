import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1
import Mathlib

-- Step wp-hadwiger-conjecture.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction wp-hadwiger-conjecture.R1.H2.R1.H3.R1
-- Credit: @minimumnz

/-!
For a convex hull of n+1 points take a vertex with barycentric
coefficient at least 1/(n+1), remove this much of its weight, then
renormalize. The n+1 copies have ratio n/(n+1).

For the ball take shifts of length 1/n along the 2n signed axes.
The square of the distance to the best center is at most 1-1/n².
Use the affine transfer argument of the parent reduction to transport
the cover to any ellipsoid.
-/

namespace CoversH
open OMA.S_wp_hadwiger_conjecture Finset

lemma from_centers {n m : ℕ} {I : Type} [Fintype I] [Nonempty I]
    {K : Set (Fin n → ℝ)} (h : Fintype.card I ≤ m)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) (v : I → Fin n → ℝ)
    (cov : ∀ x ∈ K, ∃ i, ∃ y ∈ K, a • y + v i = x) :
    CoveredBy K m := by
  classical
  let e : I ↪ Fin m := (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb h)
  refine ⟨fun _ => a,fun j => v (Function.invFun e j),fun _ => ⟨ha,ha'⟩,?_⟩
  intro x hx
  obtain ⟨i,y,hy,eq⟩ := cov x hx
  refine Set.mem_iUnion.mpr ⟨e i,y,hy,?_⟩
  simpa only [Function.leftInverse_invFun e.injective i] using eq

lemma small_count {n : ℕ} (hn : 4 ≤ n) : 2*n ≤ 2^n-1 := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];omega

lemma vertex_cover {n : ℕ} (hn : 4 ≤ n) (p : Fin (n+1) → Fin n → ℝ) :
    CoveredBy (convexHull ℝ (Set.range p)) (2^n-1) := by
  let a := (1:ℝ)/(n+1)
  have nr : (4:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by unfold a;positivity
  have e : ((n:ℝ)+1)*a = 1 := by unfold a;field_simp
  have c : 0 < 1-a := by nlinarith
  apply from_centers (by rw [Fintype.card_fin];have := small_count hn;omega) c
    (by linarith) (fun i => a • p i)
  intro x hx
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s,w,hw,sw,rfl⟩ := hx
  have ne : s.Nonempty := by
    by_contra! k
    simp [k] at sw
  have big : ∃ i ∈ s, a ≤ w i := by
    by_contra! h
    have sm := sum_lt_sum_of_nonempty ne h
    rw [sw,sum_const,nsmul_eq_mul] at sm
    have b : (s.card : ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show s.card ≤ n+1 by simpa using s.card_le_univ)
    nlinarith
  obtain ⟨i,hi,wi⟩ := big
  let u := fun j => (w j - if j=i then a else 0)/(1-a)
  have un (j) (hj : j ∈ s) : 0 ≤ u j := by
    refine div_nonneg ?_ c.le
    split
    · subst j;linarith
    · simpa using hw j hj
  have su : ∑ j ∈ s, u j = 1 := by
    simp only [u,←Finset.sum_div,sum_sub_distrib,sw]
    simp [hi,c.ne']
  refine ⟨i,∑ j ∈ s, u j • p j,
    (convex_convexHull ℝ _).sum_mem un su (fun j _ => subset_convexHull ℝ _ (Set.mem_range_self j)),?_⟩
  rw [s.affineCombination_eq_linear_combination p w sw,Finset.smul_sum]
  have aux (j) : (1-a) • (u j • p j) = w j • p j - if j=i then a • p j else 0 := by
    rw [smul_smul,show (1-a)*u j = w j - if j=i then a else 0 by
      unfold u;field_simp,sub_smul]
    split <;> simp
  simp only [aux,sum_sub_distrib]
  simp [hi]
lemma ball_cover {n : ℕ} (hn : 4 ≤ n) :
    CoveredBy {x : Fin n → ℝ | ∑ i : Fin n, (x i)^2 ≤ 1} (2^n-1) := by
  have : NeZero n := ⟨by omega⟩
  have nr : (4:ℝ) ≤ n := by exact_mod_cast hn
  let u := (1:ℝ)/n
  have up : 0 < u := by unfold u;positivity
  have eq : (n:ℝ)*u = 1 := by unfold u;field_simp
  have us : 2*u^2 < 1 := by nlinarith [show u ≤ 1/4 by nlinarith]
  let a := Real.sqrt (1-u^2)
  have ap : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have a2 : a^2 = 1-u^2 := Real.sq_sqrt (by linarith)
  have al : a < 1 := by nlinarith
  let v := fun z : Fin n × Bool => fun j => if j=z.1 then (if z.2 then u else -u) else (0:ℝ)
  apply from_centers (by simpa [mul_comm] using small_count hn) ap al v
  intro x hx
  let S := ∑ j, (x j)^2
  change S ≤ 1 at hx
  obtain ⟨i,_,mi⟩ := Finset.exists_max_image univ (fun j => |x j|) univ_nonempty
  have b : S ≤ (n:ℝ)*|x i| := by
    have tr (j) (hj : j ∈ (univ : Finset (Fin n))) : (x j)^2 ≤ |x i| := by
      have le : (x j)^2 ≤ S := Finset.single_le_sum (f:=fun j => (x j)^2)
        (fun _ _ => sq_nonneg _) hj
      have one : |x j| ≤ 1 := by nlinarith [sq_abs (x j)]
      exact le_trans (by nlinarith [sq_abs (x j),abs_nonneg (x j)] : (x j)^2 ≤ |x j|) (mi j hj)
    simpa [nsmul_eq_mul] using sum_le_card_nsmul univ (fun j => (x j)^2) |x i| tr
  let z : Fin n × Bool := (i,decide (0 ≤ x i))
  have vi : (x i - v z i)^2 = (x i)^2 - 2*u*|x i| + u^2 := by
    by_cases h : 0 ≤ x i
    · simp [z,v,h,abs_of_nonneg h];ring
    · simp [z,v,h,abs_of_neg (lt_of_not_ge h)];ring
  have sqsum : ∑ j, (x j - v z j)^2 ≤ a^2 := by
    have e : (∑ j, (x j - v z j)^2) = S - 2*u*|x i| + u^2 := by
      unfold S
      rw [←Finset.add_sum_erase _ _ (mem_univ i),vi,
        ←Finset.add_sum_erase univ (fun j => (x j)^2) (mem_univ i)]
      have aux : ∑ j ∈ univ.erase i, (x j - v z j)^2 =
          ∑ j ∈ univ.erase i, (x j)^2 := by
        apply sum_congr rfl
        intro j hj
        simp [z,v,(mem_erase.mp hj).1]
      rw [aux]
      ring
    rw [e,a2]
    have su : S*u ≤ |x i| := by
      calc
        _ ≤ (n:ℝ)*|x i| *u := mul_le_mul_of_nonneg_right b up.le
        _ = |x i| := by linear_combination |x i| *eq
    linarith only [mul_le_mul_of_nonneg_right su up.le,
      mul_le_mul_of_nonneg_right hx (show 0 ≤ 1-2*u^2 by linarith)]
  refine ⟨z,fun j => (x j-v z j)/a,?_,?_⟩
  · change (∑ j, ((x j-v z j)/a)^2) ≤ 1
    simp only [div_pow,←Finset.sum_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using sqsum)
  · ext j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    <;> ring

private lemma affine_apply_decomp {n : ℕ} (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (z : Fin n → ℝ) : f z = f.linear z + f 0 := by
  have hz : z = z +ᵥ (0 : Fin n → ℝ) := by simp [vadd_eq_add]
  conv_lhs => rw [hz]
  simpa [vadd_eq_add] using f.toAffineMap.map_vadd (0 : Fin n → ℝ) z

private lemma coveredBy_affine_image {n m : ℕ} {K : Set (Fin n → ℝ)}
    (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (h : CoveredBy K m) :
    CoveredBy (f '' K) m := by
  rcases h with ⟨s, v, hs, hcov⟩
  refine ⟨s, fun i => f.linear (v i) + (1 - s i) • f 0, hs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, x, hx, hxy⟩ := Set.mem_iUnion.1 (hcov hy)
  refine Set.mem_iUnion.2 ⟨i, f x, ⟨x, hx, rfl⟩, ?_⟩
  rw [ ← hxy, affine_apply_decomp f (s i • x + v i), affine_apply_decomp f x,
    map_add, map_smul ]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end CoversH
open CoversH
theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro n hn K _ _ _ h
  rcases h with ⟨p,rfl⟩ | ⟨f,rfl⟩
  · exact vertex_cover hn p
  · exact coveredBy_affine_image f (ball_cover hn)
