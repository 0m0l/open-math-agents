import OMAStatements.S_mo_136061
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# From area minimization to a finite Fourier extremal problem

The origin is translated to remove the first harmonic. The nonnegativity
constraint is the radius of curvature of the support function. The weights
in the energy come from integrating the support function times that radius.
-/

namespace OMA.R_mo_136061_R1

open MeasureTheory OMA.S_mo_136061

private theorem supportAt_change_origin {K : Set (ℝ × ℝ)} (hc : IsCompact K)
    (hne : K.Nonempty) (o : ℝ × ℝ) (t : ℝ) :
    supportAt K o t = supportAt K 0 t - (o.1 * Real.cos t + o.2 * Real.sin t) := by
  let f := fun (z p : ℝ × ℝ) =>
    (p.1-z.1) * Real.cos t + (p.2-z.2) * Real.sin t
  have cont : Continuous (f 0) :=
    ((continuous_fst.sub continuous_const).mul continuous_const).add
      ((continuous_snd.sub continuous_const).mul continuous_const)
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hne cont.continuousOn
  have greatest (z : ℝ × ℝ) : IsGreatest (f z '' K) (f z p) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have le := isMaxOn_iff.mp hmax q hq
    dsimp [f] at le ⊢
    simp only [sub_mul] at le ⊢
    linarith
  change sSup (f o '' K) = sSup (f 0 '' K) - _
  rw [(greatest o).csSup_eq, (greatest 0).csSup_eq]
  dsimp [f]
  ring

/-- Every admissible body has a translated support expansion with no first
harmonic or positive even harmonics. This uses no assumption on the area. -/
theorem centeredSupport {w : ℝ} {N : ℕ} {K : Set (ℝ × ℝ)} (hK : Admissible w N K) :
    ∃ (o : ℝ × ℝ) (A B : ℕ → ℝ),
      (∀ t : ℝ, supportAt K o t = ∑ j ∈ Finset.range (N + 1),
        (A j * Real.cos ((j : ℝ) * t) + B j * Real.sin ((j : ℝ) * t))) ∧
      A 0 = w/2 ∧ B 0 = 0 ∧ A 1 = 0 ∧ B 1 = 0 ∧
      ∀ j ≤ N, 0 < j → Even j → A j = 0 ∧ B j = 0 := by
  classical
  obtain ⟨hc, _, hi, width, a, b, repr⟩ := hK
  let A := fun j : ℕ => if j = 0 then w/2 else if j = 1 ∨ Even j then 0 else a j
  let B := fun j : ℕ => if j = 1 ∨ Even j then 0 else b j
  let o : ℝ × ℝ := if 1 ≤ N then (a 1, b 1) else 0
  refine ⟨o, A, B, ?_, by simp [A], by simp [B], by simp [A], by simp [B], ?_⟩
  · intro t
    let term := fun (a b : ℕ → ℝ) (s : ℝ) (j : ℕ) =>
      a j * Real.cos ((j : ℝ)*s) + b j * Real.sin ((j : ℝ)*s)
    have pair (j : ℕ) :
        2 * term A B t j = (if j = 0 then w else 0) +
          (term a b t j - term a b (t + Real.pi) j) -
          (if j = 1 then 2 * (a 1 * Real.cos t + b 1 * Real.sin t) else 0) := by
      dsimp only [term]
      rw [mul_add (j : ℝ) t Real.pi, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
      by_cases h0 : j = 0
      · subst j; simp [A, B] <;> ring
      by_cases h1 : j = 1
      · subst j; simp [A, B] <;> ring
      by_cases he : Even j
      · simp [A, B, h0, h1, he, he.neg_one_pow] <;> ring
      · have ho : Odd j := Nat.not_even_iff_odd.mp he
        simp [A, B, h0, h1, he, ho.neg_one_pow] <;> ring
    have summed := Finset.sum_congr (s₁ := Finset.range (N+1)) rfl (fun j _ => pair j)
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, if_true,
      Nat.lt_succ_iff] at summed
    have repr' (s : ℝ) : supportAt K 0 s = ∑ j ∈ Finset.range (N+1), term a b s j := repr s
    rw [← repr' t, ← repr' (t + Real.pi)] at summed
    change supportAt K o t = ∑ j ∈ Finset.range (N+1), term A B t j
    rw [supportAt_change_origin hc (hi.mono interior_subset)]
    have hw := width t
    by_cases hn : 1 ≤ N <;> simp [o, hn] at summed ⊢ <;> linarith
  · intro j _ hj he
    simp [A, B, Nat.ne_of_gt hj, he]

private theorem supportAt_pair {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hn : K.Nonempty)
    (o : ℝ × ℝ) (t s : ℝ) :
    2 * Real.cos s * supportAt K o t ≤ supportAt K o (t+s) + supportAt K o (t-s) := by
  let f := fun (u : ℝ) (p : ℝ × ℝ) =>
    (p.1-o.1) * Real.cos u + (p.2-o.2) * Real.sin u
  have contact (u : ℝ) : ∃ p ∈ K, f u p = supportAt K o u ∧
      ∀ q ∈ K, f u q ≤ supportAt K o u := by
    have cont : Continuous (f u) :=
      ((continuous_fst.sub continuous_const).mul continuous_const).add
        ((continuous_snd.sub continuous_const).mul continuous_const)
    obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn hn cont.continuousOn
    have greatest : IsGreatest (f u '' K) (f u p) := by
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact isMaxOn_iff.mp hm q hq
    change ∃ p ∈ K, f u p = sSup (f u '' K) ∧ ∀ q ∈ K, f u q ≤ sSup (f u '' K)
    rw [greatest.csSup_eq]
    exact ⟨p, hp, rfl, isMaxOn_iff.mp hm⟩
  obtain ⟨p, hp, ht, _⟩ := contact t
  obtain ⟨_, _, _, hplus⟩ := contact (t+s)
  obtain ⟨_, _, _, hminus⟩ := contact (t-s)
  calc
    2 * Real.cos s * supportAt K o t = f (t+s) p + f (t-s) p := by
      rw [← ht]
      simp only [f, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
      ring
    _ ≤ _ := add_le_add (hplus p hp) (hminus p hp)

/-- Curvature of a finite support polynomial is nonnegative at every angle.
The centered second difference uses one supporting point for both directions. -/
theorem curvature_nonneg {K : Set (ℝ × ℝ)} (hc : IsCompact K) (hn : K.Nonempty)
    (N : ℕ) (o : ℝ × ℝ) (a b : ℕ → ℝ)
    (repr : ∀ t : ℝ, supportAt K o t = ∑ j ∈ Finset.range (N+1),
      (a j * Real.cos ((j : ℝ)*t) + b j * Real.sin ((j : ℝ)*t))) (t : ℝ) :
    0 ≤ ∑ j ∈ Finset.range (N+1), (1-(j : ℝ)^2) *
      (a j * Real.cos ((j : ℝ)*t) + b j * Real.sin ((j : ℝ)*t)) := by
  let term := fun (u : ℝ) (j : ℕ) => a j * Real.cos ((j : ℝ)*u) + b j * Real.sin ((j : ℝ)*u)
  let F := fun x : ℝ => ∑ j ∈ Finset.range (N+1),
    ((Real.sinc x)^2 - ((j : ℝ)*Real.sinc ((j : ℝ)*x))^2) * term t j
  have cont : Continuous F := by
    dsimp only [F]
    fun_prop (disch := exact Real.continuous_sinc)
  have double (y : ℝ) : Real.cos (2*y) = 1-2*(y*Real.sinc y)^2 := by
    have hs : y * Real.sinc y = Real.sin y := by
      by_cases hy : y = 0
      · simp [hy]
      · rw [Real.sinc_of_ne_zero hy]; field_simp
    rw [hs, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq y]
  have positive (x : ℝ) (hx : 0 < x) : 0 ≤ F x := by
    have identity (j : ℕ) :
        term (t+2*x) j + term (t-2*x) j - 2*Real.cos (2*x)*term t j =
        (4*x^2) * (((Real.sinc x)^2 - ((j : ℝ)*Real.sinc ((j : ℝ)*x))^2) * term t j) := by
      calc
        _ = 2 * term t j * (Real.cos (2*((j : ℝ)*x)) - Real.cos (2*x)) := by
          simp only [term, mul_add, mul_sub, Real.cos_add, Real.cos_sub, Real.sin_add,
            Real.sin_sub, show (j : ℝ)*(2*x) = 2*((j : ℝ)*x) by ring]
          ring
        _ = _ := by rw [double, double]; ring
    have summed := Finset.sum_congr (s₁ := Finset.range (N+1)) rfl (fun j _ => identity j)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at summed
    have repr' (u : ℝ) : supportAt K o u = ∑ j ∈ Finset.range (N+1), term u j := repr u
    rw [← repr', ← repr', ← repr'] at summed
    have hp : 0 ≤ (4*x^2) * F x := by
      rw [← summed]
      exact sub_nonneg.mpr (supportAt_pair hc hn o t (2*x))
    exact nonneg_of_mul_nonneg_right hp (by positivity : 0 < 4*x^2)
  have lim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 0)) :=
    cont.continuousAt.continuousWithinAt
  have h0 : 0 ≤ F 0 := ge_of_tendsto lim
    (Filter.mem_of_superset self_mem_nhdsWithin (fun x hx => positive x hx))
  simpa [F, term] using h0

private theorem cosineExpansion {K : Set (ℝ × ℝ)} {N : ℕ} {o : ℝ × ℝ} {a b : ℕ → ℝ}
    (repr : ∀ t : ℝ, supportAt K o t = ∑ j ∈ Finset.range (N+1),
      (a j * Real.cos ((j : ℝ)*t) + b j * Real.sin ((j : ℝ)*t))) (φ : ℝ)
    (phase : ∀ j ∈ Finset.range (N+1),
      b j * Real.cos ((j : ℝ)*φ) = a j * Real.sin ((j : ℝ)*φ)) :
    ∃ c : ℕ → ℝ, ∀ θ : ℝ, supportAt K o (φ+θ) =
      ∑ j ∈ Finset.range (N+1), c j * Real.cos ((j : ℝ)*θ) := by
  refine ⟨fun j => a j * Real.cos ((j : ℝ)*φ) + b j * Real.sin ((j : ℝ)*φ), ?_⟩
  intro θ
  rw [repr]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_add, Real.cos_add, Real.sin_add]
  linear_combination Real.sin ((j : ℝ)*θ) * phase j hj

/-- Through degree four, every admissible body already has a reflection axis. -/
theorem symmetry_of_degree_le_four {w : ℝ} {N : ℕ} {K : Set (ℝ × ℝ)}
    (hN : N ≤ 4) (hK : Admissible w N K) :
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ θ : ℝ, supportAt K o (φ+θ) =
      ∑ j ∈ Finset.range (N+1), c j * Real.cos ((j : ℝ)*θ) := by
  obtain ⟨o, a, b, repr, _, hb0, ha1, hb1, even⟩ := centeredSupport hK
  have third : ∃ u : ℝ, b 3 * Real.cos u = a 3 * Real.sin u := by
    by_cases ha : a 3 = 0
    · exact ⟨Real.pi/2, by simp [ha]⟩
    · let u := Real.arctan (b 3 / a 3)
      have h := Real.tan_arctan (b 3 / a 3)
      change Real.tan u = b 3 / a 3 at h
      rw [Real.tan_eq_sin_div_cos] at h
      have hc : Real.cos u ≠ 0 := (Real.cos_arctan_pos _).ne'
      have cross := (div_eq_div_iff hc ha).mp h
      exact ⟨u, by linarith only [cross, mul_comm (Real.sin u) (a 3)]⟩
  obtain ⟨u, hu⟩ := third
  refine ⟨o, u/3, cosineExpansion repr (u/3) ?_⟩
  intro j hj
  have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hj0 : j = 0
  · subst j; simp [hb0]
  by_cases hj1 : j = 1
  · subst j; simp [ha1, hb1]
  by_cases hj3 : j = 3
  · subst j; simpa [show (3:ℝ)*(u/3) = u by ring] using hu
  have he : Even j := by
    have cases : j = 2 ∨ j = 4 := by omega
    rcases cases with rfl | rfl <;> decide
  obtain ⟨ha, hb⟩ := even j hle (Nat.pos_of_ne_zero hj0) he
  simp [ha, hb]

/-- Geometric step. For a centered support polynomial of a minimum-area body,
the Fourier energy is maximal among nonnegative curvature polynomials. -/
def H1 : Prop :=
  ∀ (w : ℝ) (N : ℕ),
    let feasible := fun (a b : ℕ → ℝ) =>
      a 0 = w / 2 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
      (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, 0 ≤ ∑ j ∈ Finset.range (N + 1), (1 - (j : ℝ)^2) *
        (a j * Real.cos ((j : ℝ) * t) + b j * Real.sin ((j : ℝ) * t))
    let energy := fun (a b : ℕ → ℝ) =>
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ)^2 - 1) * (a j ^ 2 + b j ^ 2)
    5 ≤ N → ∀ K : Set (ℝ × ℝ), 0 < w → Admissible w N K →
      (∀ L, Admissible w N L → volume K ≤ volume L) →
      ∀ (o : ℝ × ℝ) (a b : ℕ → ℝ),
        (∀ t : ℝ, supportAt K o t = ∑ j ∈ Finset.range (N + 1),
          (a j * Real.cos ((j : ℝ) * t) + b j * Real.sin ((j : ℝ) * t))) →
        a 0 = w/2 → b 0 = 0 → a 1 = 0 → b 1 = 0 →
        (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) →
        ∀ A B, feasible A B → energy A B ≤ energy a b

/-- A two-sided perturbation that increases neither endpoint's Fourier energy
vanishes in all modes of positive weight. The fixed constant term removes the
only negative weight. -/
theorem no_two_sided_variation (N : ℕ) (a b u v : ℕ → ℝ)
    (hu : u 0 = 0) (hv : v 0 = 0)
    (hp : (∑ j ∈ Finset.range (N+1), ((j : ℝ)^2-1) *
      ((a j+u j)^2+(b j+v j)^2)) ≤
      ∑ j ∈ Finset.range (N+1), ((j : ℝ)^2-1) * (a j^2+b j^2))
    (hm : (∑ j ∈ Finset.range (N+1), ((j : ℝ)^2-1) *
      ((a j-u j)^2+(b j-v j)^2)) ≤
      ∑ j ∈ Finset.range (N+1), ((j : ℝ)^2-1) * (a j^2+b j^2)) :
    ∀ j ∈ Finset.range (N+1), 2 ≤ j → u j = 0 ∧ v j = 0 := by
  let d := fun j : ℕ => ((j : ℝ)^2-1) * (u j^2+v j^2)
  have nonneg (j : ℕ) : 0 ≤ d j := by
    by_cases hj : j = 0
    · subst j; simp [d, hu, hv]
    · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      exact mul_nonneg (by nlinarith [sq_nonneg ((j : ℝ)-1)]) (by positivity)
  have identity (j : ℕ) :
      ((j : ℝ)^2-1)*((a j+u j)^2+(b j+v j)^2) +
      ((j : ℝ)^2-1)*((a j-u j)^2+(b j-v j)^2) =
      2*(((j : ℝ)^2-1)*(a j^2+b j^2)) + 2*d j := by dsimp [d]; ring
  have h := Finset.sum_congr (s₁ := Finset.range (N+1)) rfl (fun j _ => identity j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have total : ∑ j ∈ Finset.range (N+1), d j ≤ 0 := by linarith only [h, hp, hm]
  intro j hj hj2
  have single := Finset.single_le_sum (f := d) (fun i _ => nonneg i) hj
  have zero : d j = 0 := le_antisymm (single.trans total) (nonneg j)
  have h2 : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have weight : 0 < (j : ℝ)^2-1 := by nlinarith [sq_nonneg ((j : ℝ)-1)]
  have squares : u j^2+v j^2 = 0 := (mul_eq_zero.mp zero).resolve_left weight.ne'
  have uz : u j^2 = 0 := by nlinarith [sq_nonneg (u j), sq_nonneg (v j)]
  have vz : v j^2 = 0 := by linarith
  exact ⟨by simpa [pow_two, mul_eq_zero] using uz, by simpa [pow_two, mul_eq_zero] using vz⟩

/-- Analytic step. Among the maximizers, it suffices to consider extreme
coefficient vectors: any centered perturbation feasible in both directions
vanishes through the degree cutoff. -/
def H2 : Prop :=
  ∀ (w : ℝ) (N : ℕ),
    let feasible := fun (a b : ℕ → ℝ) =>
      a 0 = w / 2 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
      (∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, 0 ≤ ∑ j ∈ Finset.range (N + 1), (1 - (j : ℝ)^2) *
        (a j * Real.cos ((j : ℝ) * t) + b j * Real.sin ((j : ℝ) * t))
    let energy := fun (a b : ℕ → ℝ) =>
      ∑ j ∈ Finset.range (N + 1), ((j : ℝ)^2 - 1) * (a j ^ 2 + b j ^ 2)
    5 ≤ N → 0 < w → ∀ a b, feasible a b →
      (∀ A B, feasible A B → energy A B ≤ energy a b) →
      (∀ u v : ℕ → ℝ, u 0 = 0 → v 0 = 0 →
        feasible (a+u) (b+v) → feasible (a-u) (b-v) →
        ∀ j ∈ Finset.range (N+1), 2 ≤ j → u j = 0 ∧ v j = 0) →
      ∃ φ : ℝ, ∀ j ∈ Finset.range (N + 1),
        b j * Real.cos ((j : ℝ) * φ) = a j * Real.sin ((j : ℝ) * φ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_136061.main := by
  intro geom phases w N K hw hK hmin
  by_cases hN : N ≤ 4
  · exact symmetry_of_degree_le_four hN hK
  have hn : 5 ≤ N := by omega
  obtain ⟨o, a, b, repr, ha0, hb0, ha1, hb1, even⟩ := centeredSupport hK
  have curv := curvature_nonneg hK.1 (hK.2.2.1.mono interior_subset) N o a b repr
  have hmax := geom w N hn K hw hK hmin o a b repr ha0 hb0 ha1 hb1 even
  obtain ⟨φ, hφ⟩ := phases w N hn hw a b ⟨ha0,hb0,ha1,hb1,even,curv⟩ hmax
    (fun u v hu hv hp hm => no_two_sided_variation N a b u v hu hv
      (hmax (a+u) (b+v) hp) (hmax (a-u) (b-v) hm))
  exact ⟨o, φ, cosineExpansion repr φ hφ⟩

end OMA.R_mo_136061_R1
