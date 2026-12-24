import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1

/-!
# A sparse integer determinant criterion for a power gain

At scale m = 2^k work on the integer square of side m². Count unordered
triples, including collinear ones, by an integer test on the absolute
determinant D. No labelling or choice of orientation is required.

H1 asks for a pool of at least 2m sites, allowing a proportion of order
1/m² of small determinants. H2 is a separate uniform sampling bound
for arbitrary families of triples. The factor 8 comes from sampling
2m vertices: the inclusion probability of a triple is at most
(2m / |S|)³.

We delete a transversal of the surviving triples, normalize the grid,
and interpolate between consecutive scales. The deletion and the
passage to the real supremum are proved here.
-/

namespace OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R1

open Finset Filter OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem
open scoped Classical

private lemma thin {m n : ℕ} (hn : n ≤ m)
    (S : Finset (ℤ × ℤ)) (F : Finset (Finset (ℤ × ℤ)))
    (hf : F ⊆ S.powersetCard 3)
    (sample : ∃ T ⊆ S, T.card = 2 * m ∧ (F.filter fun e => e ⊆ T).card ≤ m) :
    ∃ U ⊆ S, U.card = n ∧ ∀ e ∈ F, ¬ e ⊆ U := by
  obtain ⟨T, ht, hsize, hfew⟩ := sample
  let G := F.filter fun e => e ⊆ T
  let f := fun e : Finset (ℤ × ℤ) => if h : e.Nonempty then h.choose else (0, 0)
  let D := G.image f
  have hd : D.card ≤ m := card_image_le.trans hfew
  have hleft : n ≤ (T \ D).card := by
    have := card_sdiff_add_card_inter T D
    have := card_le_card (inter_subset_right (s₁ := T) (s₂ := D))
    omega
  obtain ⟨U, hu, hu'⟩ := exists_subset_card_eq hleft
  have hut : U ⊆ T := hu.trans sdiff_subset
  refine ⟨U, hut.trans ht, hu', ?_⟩
  intro e he heu
  have hne : e.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp (hf he)).2]; decide)
  have hfe : f e ∈ e := by simpa only [f, dif_pos hne] using hne.choose_spec
  exact (mem_sdiff.mp (hu (heu hfe))).2
    (mem_image_of_mem f (mem_filter.mpr ⟨he, heu.trans hut⟩ : e ∈ G))

private noncomputable def point (m : ℕ) (a : ℤ × ℤ) : Fin 2 → ℝ :=
  ![(a.1 : ℝ) / (m : ℝ)^2, (a.2 : ℝ) / (m : ℝ)^2]

private lemma point_inj {m : ℕ} (hm : 0 < m) : Function.Injective (point m) := by
  have h : (m : ℝ)^2 ≠ 0 := by positivity
  intro a b hab
  have h₀ := congrFun hab 0
  have h₁ := congrFun hab 1
  simp [point, div_left_inj' h] at h₀ h₁
  exact Prod.ext h₀ h₁

private lemma area_bound {m n t : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hm : m ≤ 2*n)
    (ht : 2 ≤ t) (a b c : ℤ × ℤ)
    (h : ((m : ℤ)^2)^t * m ≤
      |(b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)| ^ t) :
    1/8 * (n : ℝ)^(-2 + (t : ℝ)⁻¹) ≤ triArea (point m a) (point m b) (point m c) := by
  let d : ℤ := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hm' : (0 : ℝ) < m := hn'.trans_le hn₁
  have hm₁ : (m : ℝ) ≤ 2*n := by exact_mod_cast hm
  have hp : ((m : ℝ)^2)^t * m ≤ |(d : ℝ)| ^ t := by
    change ((m : ℤ)^2)^t * m ≤ |d| ^ t at h
    exact_mod_cast h
  have hd : (m : ℝ)^2 * (n : ℝ)^((t : ℝ)⁻¹) ≤ |(d : ℝ)| := by
    apply le_of_pow_le_pow_left₀ (show t ≠ 0 by omega) (abs_nonneg _)
    rw [mul_pow, Real.rpow_inv_natCast_pow hn'.le (by omega)]
    exact (mul_le_mul_of_nonneg_left hn₁ (by positivity)).trans hp
  have eq : triArea (point m a) (point m b) (point m c) =
      |(d : ℝ)| / (m : ℝ)^4 / 2 := by
    unfold triArea
    simp only [point, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((b.1 : ℝ) / (m : ℝ)^2 - a.1 / (m : ℝ)^2) *
          (c.2 / (m : ℝ)^2 - a.2 / (m : ℝ)^2) -
          (b.2 / (m : ℝ)^2 - a.2 / (m : ℝ)^2) *
          (c.1 / (m : ℝ)^2 - a.1 / (m : ℝ)^2) = (d : ℝ) / (m : ℝ)^4 by
            dsimp [d]; push_cast; field_simp,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ)^4)]
  rw [eq, show -2 + (t : ℝ)⁻¹ = (t : ℝ)⁻¹ - (2 : ℕ) by push_cast; ring,
    Real.rpow_sub hn', Real.rpow_natCast]
  calc
    _ ≤ (n : ℝ)^((t : ℝ)⁻¹) / (2 * (m : ℝ)^2) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hm₂ : (m : ℝ)^2 ≤ 4 * (n : ℝ)^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hm₂
        (by positivity : 0 ≤ (n : ℝ)^((t : ℝ)⁻¹))]
    _ = (m : ℝ)^2 * (n : ℝ)^((t : ℝ)⁻¹) / (m : ℝ)^4 / 2 := by field_simp
    _ ≤ _ := by gcongr

private lemma area_le_one {p q r : Fin 2 → ℝ}
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) (hr : r ∈ unitSquare) :
    triArea p q r ≤ 1 := by
  have hdiff {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      |x - y| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  have h₁ := mul_le_mul (hdiff hq.1 hp.1) (hdiff hr.2 hp.2) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (hdiff hq.2 hp.2) (hdiff hr.1 hp.1) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at h₁ h₂
  unfold triArea
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (abs_sub _ _).trans (by linarith)

private lemma witness {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (S : Finset (Fin 2 → ℝ)) (hsize : S.card = n) (hs : ∀ p ∈ S, p ∈ unitSquare)
    (h : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → x ≤ triArea p q r) :
    x ≤ delta n := by
  rw [delta, if_pos hn]
  refine le_csSup ?_ ⟨hx, S, hsize, hs, h⟩
  refine ⟨1, ?_⟩
  rintro y ⟨_, T, ht, hb, ha⟩
  obtain ⟨a, ha', b, hb', c, hc', ab, ac, bc⟩ := two_lt_card.mp (show 2 < T.card by omega)
  exact (ha a ha' b hb' c hc' ab bc ac).trans
    (area_le_one (hb a ha') (hb b hb') (hb c hc'))

/-- A dyadic pool with few small integer minors. -/
def H1 : Prop :=
  ∃ t : ℕ, 2 ≤ t ∧ ∀ᶠ k : ℕ in atTop,
    let m := 2 ^ k
    ∃ S : Finset (ℤ × ℤ), 2 * m ≤ S.card ∧
      (∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ (m : ℤ)^2 ∧ 0 ≤ p.2 ∧ p.2 ≤ (m : ℤ)^2) ∧
      let F := (S.powersetCard 3).filter fun e =>
        ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
          |(b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)| ^ t < ((m : ℤ)^2)^t * m
      8 * m^2 * F.card ≤ S.card^3

/-- Fixed-size sampling for a sparse three-uniform hypergraph. -/
def H2 : Prop :=
  ∀ (m : ℕ) (S : Finset (ℤ × ℤ)) (F : Finset (Finset (ℤ × ℤ))),
    2 ≤ m → 2 * m ≤ S.card → F ⊆ S.powersetCard 3 →
    8 * m^2 * F.card ≤ S.card^3 →
    ∃ T ⊆ S, T.card = 2 * m ∧ (F.filter fun e => e ⊆ T).card ≤ m

theorem main : H1 → H2 → OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1.H1 := by
  rintro ⟨t, ht, hpool⟩ sample
  have ht' : 0 < t := by omega
  refine ⟨1/8, (t : ℝ)⁻¹, by norm_num, by positivity, ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hpool
  filter_upwards [eventually_ge_atTop (2^K : ℕ), eventually_ge_atTop (3 : ℕ)] with n hK' hn
  let k := Nat.log 2 n + 1
  let m := 2 ^ k
  have hk : K ≤ k := by
    have hlog := Nat.log_mono_right (b := 2) hK'
    rw [Nat.log_pow (by decide : 1 < 2)] at hlog
    exact hlog.trans (Nat.le_succ _)
  have hnm : n ≤ m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hm : m ≤ 2*n := by
    dsimp [m, k]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))
  have hm' : 0 < m := by omega
  obtain ⟨S, hs, hbox, hcount⟩ := hK k hk
  obtain ⟨U, hus, hu, hfree⟩ := thin hnm S _ (filter_subset _ _) (sample m S _ (by omega) hs
    (filter_subset _ _) hcount)
  refine witness hn (by positivity) (U.image (point m))
    ((card_image_of_injective _ (point_inj hm')).trans hu) ?_ ?_
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨hx, hx', hy, hy'⟩ := hbox a (hus ha)
    have hd : (0 : ℝ) < (m : ℝ)^2 := by positivity
    change (a.1 : ℝ) / (m : ℝ)^2 ∈ Set.Icc (0 : ℝ) 1 ∧
      (a.2 : ℝ) / (m : ℝ)^2 ∈ Set.Icc (0 : ℝ) 1
    exact ⟨⟨div_nonneg (by exact_mod_cast hx) hd.le, (div_le_one hd).mpr (by exact_mod_cast hx')⟩,
      ⟨div_nonneg (by exact_mod_cast hy) hd.le, (div_le_one hd).mpr (by exact_mod_cast hy')⟩⟩
  · intro p hp q hq r hr hpq hqr hpr
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hr
    have hab : a ≠ b := fun e => hpq (congrArg _ e)
    have hbc : b ≠ c := fun e => hqr (congrArg _ e)
    have hac : a ≠ c := fun e => hpr (congrArg _ e)
    apply area_bound (by omega) hnm hm ht
    by_contra! bad
    have sub : ({a,b,c} : Finset (ℤ × ℤ)) ⊆ U := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    apply hfree {a,b,c} _ sub
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans hus, ?_⟩,
      a, by simp, b, by simp, c, by simp, hab, hbc, hac, bad⟩
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

end OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R1
