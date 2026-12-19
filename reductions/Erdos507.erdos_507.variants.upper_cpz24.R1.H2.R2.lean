import OMAReductions.R_Erdos507_erdos_507_variants_upper_cpz24_R1

/-!
# Off-diagonal incidence via regular phase-space configurations

Use coordinates (a,b,s) for a point (a,b) with assigned slope s.
A box has horizontal scale u, slope scale v and sheared vertical scale uv.
The incidence residual scales by exactly uv. Choosing a box with nearly
minimal uv / (population)^(2/3) gives a normalized configuration regular
in all such boxes, without any loss depending on the number of scales.

The phase-space coordinates and boxes follow Cohen, Pohoata and Zakharov,
*Lower bounds for incidences*, arXiv:2409.07658, sections 1 and 3.
Credit: @ihor-sokoliuk
-/

namespace OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1_H2_R2

open Finset Filter Topology
open scoped EuclideanGeometry

/-- It suffices to prove an incidence estimate for configurations satisfying
the population bound simultaneously at all locations and aspect ratios. -/
def H1 : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n : ℕ in atTop, ∀ (S : Finset (Fin (n / 8))), 2 ≤ S.card →
      ∀ a b s : Fin (n / 8) → ℝ, (∀ i ∈ S, |a i| ≤ 1 ∧ |b i| ≤ 1 ∧ |s i| ≤ 1) →
      (∀ R ⊆ S, 2 ≤ R.card → ∀ x y z u v : ℝ, 0 < u → 0 < v →
        (∀ i ∈ R, |a i - x| ≤ u ∧ |b i - y - z*(a i-x)| ≤ u*v ∧ |s i - z| ≤ v) →
        (R.card : ℝ)^((2:ℝ)/3) ≤ 2*(u*v)*(S.card : ℝ)^((2:ℝ)/3)) →
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
        |b i - b j - s j*(a i - a j)| * (S.card : ℝ)^((2:ℝ)/3) ≤ B * (n : ℝ)^e n

/-- Select an approximately densest phase-space box. Only a positive lower
bound on the finitely many off-diagonal residuals is needed. -/
def H2 : Prop :=
  ∀ (I : Type) (T : Finset I), 2 ≤ T.card → ∀ a b s : I → ℝ,
    (∀ i ∈ T, |a i| ≤ 1 ∧ |b i| ≤ 1 ∧ |s i| ≤ 1) →
    ∀ δ : ℝ, 0 < δ →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → δ ≤ |b i - b j - s j*(a i - a j)|) →
    ∃ S ⊆ T, 2 ≤ S.card ∧ ∃ x y z u v : ℝ, 0 < u ∧ 0 < v ∧
      (∀ i ∈ S, |a i - x| ≤ u ∧ |b i - y - z*(a i-x)| ≤ u*v ∧ |s i - z| ≤ v) ∧
      ∀ R ⊆ T, 2 ≤ R.card → ∀ X Y Z U V : ℝ, 0 < U → 0 < V →
        (∀ i ∈ R, |a i - X| ≤ U ∧ |b i - Y - Z*(a i-X)| ≤ U*V ∧ |s i - Z| ≤ V) →
        u*v*(R.card : ℝ)^((2:ℝ)/3) ≤ 2*(U*V)*(S.card : ℝ)^((2:ℝ)/3)

lemma box_composition {a b s A B C x y z u v X Y Z U V : ℝ}
    (hu : 0 < u) (hv : 0 < v)
    (ha : a = x + u*A) (hb : b = y + z*(a-x) + u*v*B) (hs : s = z + v*C)
    (h : |A-X| ≤ U ∧ |B-Y-Z*(A-X)| ≤ U*V ∧ |C-Z| ≤ V) :
    |a - (x+u*X)| ≤ u*U ∧
    |b - (y+z*(u*X)+u*v*Y) - (z+v*Z)*(a-(x+u*X))| ≤ (u*U)*(v*V) ∧
    |s - (z+v*Z)| ≤ v*V := by
  obtain ⟨hA,hB,hC⟩ := h
  subst b a s
  constructor
  · rw [show x+u*A-(x+u*X) = u*(A-X) by ring, abs_mul, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left hA hu.le
  constructor
  · rw [show y + z*(x+u*A-x) + u*v*B - (y+z*(u*X)+u*v*Y) -
        (z+v*Z)*(x+u*A-(x+u*X)) = u*v*(B-Y-Z*(A-X)) by ring,
      abs_mul, abs_of_pos (mul_pos hu hv), show u*U*(v*V) = u*v*(U*V) by ring]
    exact mul_le_mul_of_nonneg_left hB (mul_pos hu hv).le
  · rw [show z+v*C-(z+v*Z) = v*(C-Z) by ring, abs_mul, abs_of_pos hv]
    exact mul_le_mul_of_nonneg_left hC hv.le

lemma normalize {I : Type} (T : Finset I) (a b s : I → ℝ) (hT : 2 ≤ T.card)
    (hb : ∀ i ∈ T, |a i| ≤ 1 ∧ |b i| ≤ 1 ∧ |s i| ≤ 1)
    (hsel : H2) (D : ℝ) (hD : 0 < D)
    (hreg : ∀ S ⊆ T, 2 ≤ S.card → ∀ A B C : I → ℝ,
      (∀ i ∈ S, |A i| ≤ 1 ∧ |B i| ≤ 1 ∧ |C i| ≤ 1) →
      (∀ R ⊆ S, 2 ≤ R.card → ∀ X Y Z U V : ℝ, 0 < U → 0 < V →
        (∀ i ∈ R, |A i - X| ≤ U ∧ |B i - Y - Z*(A i-X)| ≤ U*V ∧ |C i - Z| ≤ V) →
        (R.card : ℝ)^((2:ℝ)/3) ≤ 2*(U*V)*(S.card : ℝ)^((2:ℝ)/3)) →
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
        |B i - B j - C j*(A i - A j)| * (S.card : ℝ)^((2:ℝ)/3) ≤ D) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧
      |b i - b j - s j*(a i - a j)| * (T.card : ℝ)^((2:ℝ)/3) ≤ 2*D := by
  by_contra! hbad
  have hpow : 0 < (T.card : ℝ)^((2:ℝ)/3) := by
    have : 0 < T.card := by omega
    positivity
  obtain ⟨S,hST,hS,x,y,z,u,v,hu,hv,hbox,hmin⟩ :=
    hsel I T hT a b s hb (2*D / (T.card : ℝ)^((2:ℝ)/3)) (by positivity)
      (fun i hi j hj hij => (div_le_iff₀ hpow).mpr (hbad i hi j hj hij).le)
  have hp := mul_pos hu hv
  let A := fun i => (a i - x)/u
  let B := fun i => (b i - y - z*(a i-x))/(u*v)
  let C := fun i => (s i - z)/v
  have ha (i) : a i = x + u*A i := by unfold A; field_simp; ring
  have hb' (i) : b i = y + z*(a i-x) + u*v*B i := by unfold B; field_simp; ring
  have hs (i) : s i = z + v*C i := by unfold C; field_simp; ring
  have hunit : ∀ i ∈ S, |A i| ≤ 1 ∧ |B i| ≤ 1 ∧ |C i| ≤ 1 := by
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hbox i hi
    simpa [A,B,C, abs_div, abs_of_pos hu, abs_of_pos hv, div_le_iff₀ hu,
      div_le_iff₀ hv, div_le_iff₀ hp] using And.intro h1 (And.intro h2 h3)
  have hnorm := hreg S hST hS A B C hunit
  obtain ⟨i,hi,j,hj,hij,hres⟩ := hnorm (by
    intro R hR hr X Y Z U V hU hV hsmall
    have hcomp := hmin R (hR.trans hST) hr (x+u*X) (y+z*(u*X)+u*v*Y)
      (z+v*Z) (u*U) (v*V) (mul_pos hu hU) (mul_pos hv hV)
      (fun k hk => box_composition hu hv (ha k) (hb' k) (hs k) (hsmall k hk))
    apply (mul_le_mul_iff_right₀ hp).mp
    exact hcomp.trans_eq (by ring))
  have hall := hmin T (Subset.refl T) hT 0 0 0 1 1 zero_lt_one zero_lt_one
    (by simpa using hb)
  have hscale : b i - b j - s j*(a i-a j) = u*v*(B i-B j-C j*(A i-A j)) := by
    rw [hb' i, hb' j, hs j, ha i, ha j]
    ring
  apply (hbad i (hST hi) j (hST hj) hij).not_ge
  rw [hscale, abs_mul, abs_of_pos hp]
  calc
    _ = |B i-B j-C j*(A i-A j)| * (u*v*(T.card : ℝ)^((2:ℝ)/3)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hall (abs_nonneg _)).trans (by
      linarith)


/-- Choose the more populated of two slope charts. The same elementary
choice also occurs in the sibling grid approach, in the statement of
Erdos507.erdos_507.variants.upper_cpz24.R1.H2.R1.H1.R1, lines 42–55.
Here we retain both coordinates and their covering property. -/
lemma pick_chart {m : ℕ} (d : Fin m → ℝ²) :
    ∃ T : Finset (Fin m), ∃ p q : Fin 2, (∀ k, k = p ∨ k = q) ∧
      m ≤ 2*T.card ∧ ∀ i ∈ T, |d i q| ≤ |d i p| := by
  classical
  let P := fun i => |d i 1| ≤ |d i 0|
  have h := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_fin] at h
  by_cases h₀ : m ≤ 2 * (univ.filter P).card
  · exact ⟨univ.filter P, 0, 1, by decide, h₀, fun _ hi => (mem_filter.mp hi).2⟩
  · refine ⟨univ.filter (fun i => ¬ P i), 1, 0, by decide, by omega, ?_⟩
    intro i hi
    exact le_of_not_ge (mem_filter.mp hi).2

lemma rate {n m : ℕ} (hn : n ≤ 32*m) :
    (n : ℝ)^((2:ℝ)/3) ≤ 32 * (m : ℝ)^((2:ℝ)/3) := by
  have h : (n : ℝ) ≤ 32*(m : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (32*(m : ℝ))^((2:ℝ)/3) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1.H2 := by
  rintro ⟨e,he,B,hB,hevent⟩ hsel
  refine ⟨e,he,64*B,by positivity,?_⟩
  filter_upwards [hevent, eventually_ge_atTop (32:ℕ)] with n hreg hn
  intro x d _ hx hd
  obtain ⟨T,p,q,hcover,hsize,hdir⟩ := pick_chart d
  have hT : 2 ≤ T.card := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hne (i) (hi : i ∈ T) : d i p ≠ 0 := by
    intro hz
    have hq : d i q = 0 := by simpa [hz] using hdir i hi
    apply hd i
    ext k
    rcases hcover k with rfl | rfl
    · exact hz
    · exact hq
  have hcoord (i) (k : Fin 2) : |x i k| ≤ 1 := by
    have hb : ‖x i‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx i
    exact (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le (x i) k).trans hb)
  let s := fun i => d i q / d i p
  have hs (i) (hi : i ∈ T) : |s i| ≤ 1 := by
    unfold s
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (hne i hi)), one_mul]
    exact hdir i hi
  obtain ⟨i,hi,j,hj,hij,hres⟩ :=
    normalize T (fun i => x i p) (fun i => x i q) s hT
      (fun i hi => ⟨hcoord i p,hcoord i q,hs i hi⟩) hsel (B*(n : ℝ)^e n) (by positivity)
      (fun S _ hS => hreg S hS)
  refine ⟨i,j,hij,(x i p - x j p)/d j p,?_⟩
  intro k
  rcases hcover k with hkp | hkq
  · subst k
    rw [div_mul_cancel₀ _ (hne j hj), sub_self, abs_zero]
    positivity
  · subst k
    rw [show (x i p - x j p)/d j p * d j q = s j * (x i p - x j p)
          by unfold s; ring, div_mul_eq_mul_div (64*B), le_div_iff₀ (by positivity)]
    have hrate := rate (show n ≤ 32*T.card by omega)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hrate (abs_nonneg _)
      _ = 32 * (|x i q - x j q - s j * (x i p - x j p)| *
        (T.card : ℝ)^((2:ℝ)/3)) := by ring
      _ ≤ 32 * (2 * (B * (n : ℝ)^e n)) := by gcongr
      _ = _ := by ring

end OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1_H2_R2
