import OMAStatements.S_tricyclic_graph_maximal_energy
import Mathlib

/-!
Reduction of `tricyclic-graph-maximal-energy` to statements about determinants, one for each kind of core.

For a graph `G` write `D x = det (x ^ 2 + A ^ 2)`, `A` the adjacency matrix, and `F x` for the value of
`(D x) ^ (1/2)` at `P_n^{6,6,6}`, written with the path polynomials `S`. A graph "beats" (`B`) if `D < F ^ 2` for all
`x > 0`, or if this holds after multiplying by a rational weight whose parameters have the right sums.
* `H1`: a connected graph with `n + 2` edges is a 2-connected core with trees (four shapes), or a theta graph,
  figure-eight or dumbbell with one more cycle hung on it, and trees.
* `H2`: the 2-connected cores beat.
* `H3`: a theta graph with a cycle hung on it beats; also the value of `D` at `P_n^{6,6,6}`.
* `H4`: a figure-eight or dumbbell with a cycle hung on it beats, unless the graph is `P_n^{6,6,6}`.
The proof below has the whole analytic part: beating gives a strictly smaller energy.
-/

namespace OMA.R_tricyclic_graph_maximal_energy_R1

open Filter Topology Finset
open scoped Classical

def H1 : Prop :=
 ∀ n : ℕ, (n = 20 ∨ 22 ≤ n) → ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = n + 2 →
 let Ch := fun (v m : ℕ) (k : Fin m → ℕ) (s t : Fin m → Fin v) => SimpleGraph.fromRel (V := Fin v ⊕ Σ i, Fin (k i)) fun p q =>
 match p, q with
 | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
 | .inl a, .inr w => (s w.1 = a ∧ w.2.val = 0) ∨ (t w.1 = a ∧ w.2.val + 1 = k w.1)
 | .inr w, .inr z => w.1 = z.1 ∧ z.2.val = w.2.val + 1
 | _, _ => False
 let Pl := fun K T : Finset (Fin n) => ∀ Q : Finset (Fin n) → Prop, Q K →
 (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T
 let E := fun (K : Finset (Fin n)) (t : ℕ) =>
 ∃ (ψ : Ch 1 1 (fun _ => t - 1) (fun _ => 0) (fun _ => 0) ↪g G) (u : Fin n) (R : Finset (Fin n)),
 univ.image ψ ∩ R = {u} ∧ (∀ a ∈ univ.image ψ, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧
 Pl K R ∧ Pl (univ.image ψ ∪ R) univ
 (∃ (k : Fin 4 → ℕ) (φ : Ch 2 4 k (fun _ => 0) (fun _ => 1) ↪g G), k 0 ≤ k 1 ∧ k 1 ≤ k 2 ∧ k 2 ≤ k 3 ∧ 1 ≤ k 1 ∧ Pl (univ.image φ) univ) ∨
 (∃ (k : Fin 5 → ℕ) (φ : Ch 3 5 k ![0, 0, 0, 0, 1] ![1, 1, 2, 2, 2] ↪g G), k 0 ≤ k 1 ∧ 1 ≤ k 1 ∧ k 2 ≤ k 3 ∧ 1 ≤ k 3 ∧ Pl (univ.image φ) univ) ∨
 (∃ (k : Fin 6 → ℕ) (φ : Ch 4 6 k ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3] ↪g G), k 0 ≤ k 1 ∧ 1 ≤ k 1 ∧ k 2 ≤ k 3 ∧ 1 ≤ k 3 ∧ Pl (univ.image φ) univ) ∨
 (∃ (k : Fin 6 → ℕ) (φ : Ch 4 6 k ![0, 0, 0, 1, 1, 2] ![1, 2, 3, 2, 3, 3] ↪g G), Pl (univ.image φ) univ) ∨
 (∃ (a b c t : ℕ) (φ : Ch 2 3 ![a - 1, b - 1, c - 1] (fun _ => 0) (fun _ => 1) ↪g G),
 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ 2 ≤ b ∧ 3 ≤ t ∧ E (univ.image φ) t) ∨
 (∃ (r s t : ℕ) (φ : Ch 1 2 ![r - 1, s - 1] (fun _ => 0) (fun _ => 0) ↪g G),
 3 ≤ r ∧ 3 ≤ s ∧ 3 ≤ t ∧ E (univ.image φ) t) ∨
 (∃ (r s d t : ℕ) (φ : Ch 2 3 ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1] ↪g G),
 3 ≤ r ∧ 3 ≤ s ∧ 1 ≤ d ∧ 3 ≤ t ∧ E (univ.image φ) t)

def H2 : Prop :=
 ∀ n : ℕ, (n = 20 ∨ 22 ≤ n) → ∀ G : SimpleGraph (Fin n),
 let Ch := fun (v m : ℕ) (k : Fin m → ℕ) (s t : Fin m → Fin v) => SimpleGraph.fromRel (V := Fin v ⊕ Σ i, Fin (k i)) fun p q =>
 match p, q with
 | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
 | .inl a, .inr w => (s w.1 = a ∧ w.2.val = 0) ∨ (t w.1 = a ∧ w.2.val + 1 = k w.1)
 | .inr w, .inr z => w.1 = z.1 ∧ z.2.val = w.2.val + 1
 | _, _ => False
 let Pl := fun K T : Finset (Fin n) => ∀ Q : Finset (Fin n) → Prop, Q K →
 (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T
 let S : ℝ → ℕ → ℝ := fun x m => (Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m).1
 let F : ℝ → ℝ := fun x => let z := S x 6 + 2
 S x (n + 2) + 3 * z * S x (n - 4) + 3 * z ^ 2 * S x (n - 10) + z ^ 3 * S x (n - 16) -
 S x 7 ^ 2 * (S x (n - 12) + z * S x (n - 18))
 let D : ℝ → ℝ := fun x => (x ^ 2 • (1 : Matrix _ _ ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det
 let B : Prop := (∀ x, 0 < x → D x < F x ^ 2) ∨ ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
 ∀ x, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * D x ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F x ^ 2
 (∀ k : Fin 4 → ℕ, k 0 ≤ k 1 → k 1 ≤ k 2 → k 2 ≤ k 3 → 1 ≤ k 1 → ∀ φ : Ch 2 4 k (fun _ => 0) (fun _ => 1) ↪g G, Pl (univ.image φ) univ → B) ∧
 (∀ k : Fin 5 → ℕ, k 0 ≤ k 1 → 1 ≤ k 1 → k 2 ≤ k 3 → 1 ≤ k 3 → ∀ φ : Ch 3 5 k ![0, 0, 0, 0, 1] ![1, 1, 2, 2, 2] ↪g G, Pl (univ.image φ) univ → B) ∧
 (∀ k : Fin 6 → ℕ, k 0 ≤ k 1 → 1 ≤ k 1 → k 2 ≤ k 3 → 1 ≤ k 3 → ∀ φ : Ch 4 6 k ![0, 0, 2, 2, 0, 1] ![1, 1, 3, 3, 2, 3] ↪g G, Pl (univ.image φ) univ → B) ∧
 (∀ k : Fin 6 → ℕ, ∀ φ : Ch 4 6 k ![0, 0, 0, 1, 1, 2] ![1, 2, 3, 2, 3, 3] ↪g G, Pl (univ.image φ) univ → B)

def H3 : Prop :=
 ∀ n : ℕ, (n = 20 ∨ 22 ≤ n) →
 let S : ℝ → ℕ → ℝ := fun x m => (Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m).1
 let F : ℝ → ℝ := fun x => let z := S x 6 + 2
 S x (n + 2) + 3 * z * S x (n - 4) + 3 * z ^ 2 * S x (n - 10) + z ^ 3 * S x (n - 16) -
 S x 7 ^ 2 * (S x (n - 12) + z * S x (n - 18))
 (∀ x : ℝ, 0 < x → let A := (SimpleGraph.fromRel (fun i j : Fin n => (i.val < 18 ∧ j.val = i.val / 6 * 6 + (i.val % 6 + 1) % 6) ∨ (18 ≤ i.val ∧ j.val = i.val + 1) ∨
 (j.val = 18 ∧ (i.val = 0 ∨ i.val = 6)) ∨ (i.val = 12 ∧ j.val = n - 1))).adjMatrix ℝ
 (x ^ 2 • (1 : Matrix _ _ ℝ) + A * A).det = F x ^ 2) ∧
 ∀ G : SimpleGraph (Fin n),
 let Ch := fun (v m : ℕ) (k : Fin m → ℕ) (s t : Fin m → Fin v) => SimpleGraph.fromRel (V := Fin v ⊕ Σ i, Fin (k i)) fun p q =>
 match p, q with
 | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
 | .inl a, .inr w => (s w.1 = a ∧ w.2.val = 0) ∨ (t w.1 = a ∧ w.2.val + 1 = k w.1)
 | .inr w, .inr z => w.1 = z.1 ∧ z.2.val = w.2.val + 1
 | _, _ => False
 let Pl := fun K T : Finset (Fin n) => ∀ Q : Finset (Fin n) → Prop, Q K →
 (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T
 let E := fun (K : Finset (Fin n)) (t : ℕ) =>
 ∃ (ψ : Ch 1 1 (fun _ => t - 1) (fun _ => 0) (fun _ => 0) ↪g G) (u : Fin n) (R : Finset (Fin n)),
 univ.image ψ ∩ R = {u} ∧ (∀ a ∈ univ.image ψ, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧
 Pl K R ∧ Pl (univ.image ψ ∪ R) univ
 let D : ℝ → ℝ := fun x => (x ^ 2 • (1 : Matrix _ _ ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det
 let B : Prop := (∀ x, 0 < x → D x < F x ^ 2) ∨ ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
 ∀ x, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * D x ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F x ^ 2
 ∀ (a b c t : ℕ), 1 ≤ a → a ≤ b → b ≤ c → 2 ≤ b → 3 ≤ t → ∀ φ : Ch 2 3 ![a - 1, b - 1, c - 1] (fun _ => 0) (fun _ => 1) ↪g G,
 E (univ.image φ) t → B

def H4 : Prop :=
 ∀ n : ℕ, (n = 20 ∨ 22 ≤ n) → ∀ G : SimpleGraph (Fin n),
 let Ch := fun (v m : ℕ) (k : Fin m → ℕ) (s t : Fin m → Fin v) => SimpleGraph.fromRel (V := Fin v ⊕ Σ i, Fin (k i)) fun p q =>
 match p, q with
 | .inl a, .inl b => ∃ i, k i = 0 ∧ s i = a ∧ t i = b
 | .inl a, .inr w => (s w.1 = a ∧ w.2.val = 0) ∨ (t w.1 = a ∧ w.2.val + 1 = k w.1)
 | .inr w, .inr z => w.1 = z.1 ∧ z.2.val = w.2.val + 1
 | _, _ => False
 let Pl := fun K T : Finset (Fin n) => ∀ Q : Finset (Fin n) → Prop, Q K →
 (∀ U w, Q U → w ∉ U → (∀ a ∈ U, ∀ b ∈ U, G.Adj w a → G.Adj w b → a = b) → Q (insert w U)) → Q T
 let E := fun (K : Finset (Fin n)) (t : ℕ) =>
 ∃ (ψ : Ch 1 1 (fun _ => t - 1) (fun _ => 0) (fun _ => 0) ↪g G) (u : Fin n) (R : Finset (Fin n)),
 univ.image ψ ∩ R = {u} ∧ (∀ a ∈ univ.image ψ, ∀ b ∈ R, G.Adj a b → a = u ∨ b = u) ∧
 Pl K R ∧ Pl (univ.image ψ ∪ R) univ
 let S : ℝ → ℕ → ℝ := fun x m => (Nat.rec (motive := fun _ => ℝ × ℝ) (1, 0) (fun _ p => (p.2, x * p.2 + p.1)) m).1
 let F : ℝ → ℝ := fun x => let z := S x 6 + 2
 S x (n + 2) + 3 * z * S x (n - 4) + 3 * z ^ 2 * S x (n - 10) + z ^ 3 * S x (n - 16) -
 S x 7 ^ 2 * (S x (n - 12) + z * S x (n - 18))
 let D : ℝ → ℝ := fun x => (x ^ 2 • (1 : Matrix _ _ ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det
 let B : Prop := (∀ x, 0 < x → D x < F x ^ 2) ∨ ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧
 ∀ x, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * D x ≤ (∏ i, (x ^ 2 + a i ^ 2)) * F x ^ 2
 let R : Prop := B ∨ Nonempty (G ≃g SimpleGraph.fromRel (fun i j : Fin n => (i.val < 18 ∧ j.val = i.val / 6 * 6 + (i.val % 6 + 1) % 6) ∨ (18 ≤ i.val ∧ j.val = i.val + 1) ∨
 (j.val = 18 ∧ (i.val = 0 ∨ i.val = 6)) ∨ (i.val = 12 ∧ j.val = n - 1)))
 ∀ (r s t : ℕ), 3 ≤ r → 3 ≤ s → 3 ≤ t →
 (∀ φ : Ch 1 2 ![r - 1, s - 1] (fun _ => 0) (fun _ => 0) ↪g G, E (univ.image φ) t → R) ∧
 (∀ d, 1 ≤ d → ∀ φ : Ch 2 3 ![r - 1, s - 1, d - 1] ![0, 1, 0] ![0, 1, 1] ↪g G, E (univ.image φ) t → R)

/-! ## A primitive of `log (X ^ 2 + a ^ 2)` -/

theorem prim_deriv (a : ℝ) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (fun X : ℝ => X * Real.log (X ^ 2 + a ^ 2) + 2 * |a| * Real.arctan (X / |a|) - 2 * X)
      (Real.log (X ^ 2 + a ^ 2)) X := by
  have hp : 0 < X ^ 2 + a ^ 2 := by positivity
  have h1 : HasDerivAt (fun X : ℝ => X ^ 2 + a ^ 2) (2 * X) X := by simpa using (hasDerivAt_pow 2 X).add_const (a ^ 2)
  have h2 := (hasDerivAt_id X).mul (h1.log hp.ne')
  have h3 := (((hasDerivAt_id X).div_const |a|).arctan).const_mul (2 * |a|)
  have h4 := (h2.add h3).sub ((hasDerivAt_id X).const_mul 2)
  refine h4.congr_deriv ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp; field_simp; ring
  · have ha' : |a| ≠ 0 := abs_ne_zero.2 ha
    have e : (1 : ℝ) + (X / |a|) ^ 2 = (X ^ 2 + a ^ 2) / a ^ 2 := by
      rw [div_pow, sq_abs]; field_simp; ring
    simp only [id, e]
    field_simp
    ring

theorem prim_cont (a : ℝ) :
    ContinuousOn (fun X : ℝ => X * Real.log (X ^ 2 + a ^ 2) + 2 * |a| * Real.arctan (X / |a|) - 2 * X) (Set.Ici 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : (fun X : ℝ => X * Real.log (X ^ 2 + 0 ^ 2) + 2 * |(0 : ℝ)| * Real.arctan (X / |(0 : ℝ)|) - 2 * X)
        = fun X => 2 * (X * Real.log X) - 2 * X := by
      funext X; simp [Real.log_pow]; ring
    rw [this]
    exact ((Real.continuous_mul_log.const_mul 2).sub (continuous_const.mul continuous_id)).continuousOn
  · have hp : ∀ X : ℝ, X ^ 2 + a ^ 2 ≠ 0 := fun X => by positivity
    refine Continuous.continuousOn ?_
    exact ((continuous_id.mul (Continuous.log (by fun_prop) hp)).add
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const _)))).sub (by fun_prop)

theorem prim_lim (a : ℝ) :
    Tendsto (fun X : ℝ => X * Real.log (1 + a ^ 2 / X ^ 2) + 2 * |a| * Real.arctan (X / |a|)) atTop (𝓝 (Real.pi * |a|)) := by
  have h1 : Tendsto (fun X : ℝ => X * Real.log (1 + a ^ 2 / X ^ 2)) atTop (𝓝 0) := by
    have hu : Tendsto (fun X : ℝ => a ^ 2 / X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with X hX
      exact mul_nonneg hX.le (Real.log_nonneg (by have : 0 ≤ a ^ 2 / X ^ 2 := by positivity
                                                  linarith))
    · filter_upwards [eventually_gt_atTop 0] with X hX
      have : Real.log (1 + a ^ 2 / X ^ 2) ≤ a ^ 2 / X ^ 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + a ^ 2 / X ^ 2 by positivity); linarith
      calc X * Real.log (1 + a ^ 2 / X ^ 2) ≤ X * (a ^ 2 / X ^ 2) := mul_le_mul_of_nonneg_left this hX.le
        _ = a ^ 2 / X := by field_simp
  have h2 : Tendsto (fun X : ℝ => 2 * |a| * Real.arctan (X / |a|)) atTop (𝓝 (Real.pi * |a|)) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have h : Tendsto (fun X : ℝ => Real.arctan (X / |a|)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const (abs_pos.2 ha))
      have := h.const_mul (2 * |a|)
      rwa [show 2 * |a| * (Real.pi / 2) = Real.pi * |a| by ring] at this
  have := h1.add h2
  rwa [zero_add] at this

theorem prim_exists : ∃ hh kk : ℝ → ℝ → ℝ, (∀ a, hh a 0 = 0) ∧
    (∀ a X, 0 < X → HasDerivAt (hh a) (Real.log (X ^ 2 + a ^ 2)) X) ∧ (∀ a, ContinuousOn (hh a) (Set.Ici 0)) ∧
    (∀ a X, 0 < X → hh a X = kk a X + (X * Real.log (X ^ 2) - 2 * X)) ∧
    ∀ a, Tendsto (kk a) atTop (𝓝 (Real.pi * |a|)) := by
  refine ⟨fun a X => X * Real.log (X ^ 2 + a ^ 2) + 2 * |a| * Real.arctan (X / |a|) - 2 * X,
    fun a X => X * Real.log (1 + a ^ 2 / X ^ 2) + 2 * |a| * Real.arctan (X / |a|),
    fun a => by simp, fun a X hX => prim_deriv a hX, prim_cont, fun a X hX => ?_, prim_lim⟩
  have : X ^ 2 + a ^ 2 = X ^ 2 * (1 + a ^ 2 / X ^ 2) := by field_simp
  simp only
  rw [this, Real.log_mul (by positivity) (by positivity)]; ring

/-! ## Comparison of absolute sums from products -/

theorem compare {ι κ : Type} [Fintype ι] [Fintype κ] (s : ι → ℝ) (r : κ → ℝ) (hc : Fintype.card ι = Fintype.card κ)
    (h : ∀ x : ℝ, 0 < x → ∏ i, (x ^ 2 + s i ^ 2) ≤ ∏ i, (x ^ 2 + r i ^ 2)) :
    ∑ i, |s i| ≤ ∑ i, |r i| ∧
      ((∀ x : ℝ, 0 < x → ∏ i, (x ^ 2 + s i ^ 2) < ∏ i, (x ^ 2 + r i ^ 2)) → ∑ i, |s i| < ∑ i, |r i|) := by
  obtain ⟨hh, kk, hh_zero, hh_deriv, hh_cont, hh_eq, kk_lim⟩ := prim_exists
  set g : ℝ → ℝ := fun X => ∑ i, hh (r i) X - ∑ i, hh (s i) X with hg
  have gd : ∀ X, 0 < X → HasDerivAt g (∑ i, Real.log (X ^ 2 + r i ^ 2) - ∑ i, Real.log (X ^ 2 + s i ^ 2)) X := fun X hX =>
    (HasDerivAt.fun_sum fun i _ => hh_deriv (r i) X hX).sub (HasDerivAt.fun_sum fun i _ => hh_deriv (s i) X hX)
  have gl : ∀ X, 0 < X → ∑ i, Real.log (X ^ 2 + r i ^ 2) - ∑ i, Real.log (X ^ 2 + s i ^ 2)
      = Real.log (∏ i, (X ^ 2 + r i ^ 2)) - Real.log (∏ i, (X ^ 2 + s i ^ 2)) := fun X hX => by
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)]
  have gc : ContinuousOn g (Set.Ici 0) :=
    (continuousOn_finsetSum _ fun i _ => hh_cont (r i)).sub (continuousOn_finsetSum _ fun i _ => hh_cont (s i))
  have g0 : g 0 = 0 := by simp [hg, hh_zero]
  have glim : Tendsto g atTop (𝓝 (Real.pi * ∑ i, |r i| - Real.pi * ∑ i, |s i|)) := by
    have : Tendsto (fun X => ∑ i, kk (r i) X - ∑ i, kk (s i) X) atTop
        (𝓝 (∑ i, Real.pi * |r i| - ∑ i, Real.pi * |s i|)) :=
      (tendsto_finsetSum _ fun i _ => kk_lim (r i)).sub (tendsto_finsetSum _ fun i _ => kk_lim (s i))
    rw [← mul_sum, ← mul_sum] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [hg, hh_eq _ X hX, sum_add_distrib, sum_const, card_univ, hc]
    ring
  have hpos : ∀ X, 0 < X → 0 < ∏ i, (X ^ 2 + s i ^ 2) := fun X hX => prod_pos fun i _ => by positivity
  constructor
  · have mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) gc ?_ ?_
      · rw [interior_Ici]; exact fun X hX => (gd X hX).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]; intro X hX
        rw [(gd X hX).deriv, gl X hX, sub_nonneg]
        exact Real.log_le_log (hpos X hX) (h X hX)
    have : 0 ≤ Real.pi * ∑ i, |r i| - Real.pi * ∑ i, |s i| := by
      refine ge_of_tendsto glim ?_
      filter_upwards [eventually_ge_atTop 0] with X hX
      rw [← g0]; exact mono (Set.self_mem_Ici) hX hX
    rw [← mul_sub] at this
    linarith [nonneg_of_mul_nonneg_right this Real.pi_pos]
  · intro hs
    have mono : StrictMonoOn g (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) gc ?_
      rw [interior_Ici]; intro X hX
      rw [(gd X hX).deriv, gl X hX, sub_pos]
      exact Real.log_lt_log (hpos X hX) (hs X hX)
    have h1 : 0 < g 1 := by rw [← g0]; exact mono Set.self_mem_Ici (Set.mem_Ici.2 zero_le_one) zero_lt_one
    have : g 1 ≤ Real.pi * ∑ i, |r i| - Real.pi * ∑ i, |s i| := by
      refine ge_of_tendsto glim ?_
      filter_upwards [eventually_ge_atTop 1] with X hX
      exact mono.monotoneOn (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (zero_le_one.trans hX)) hX
    have h2 : 0 < Real.pi * (∑ i, |r i| - ∑ i, |s i|) := by rw [mul_sub]; linarith
    linarith [(mul_pos_iff_of_pos_left Real.pi_pos).1 h2]

/-! ## Matrices -/

theorem det_lin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : ℝ) (c : ℂ) (hc : c * c = -1) :
    Matrix.det ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + c • A.map (algebraMap ℝ ℂ))
      = ∏ i, ((x : ℂ) + c * (hA.eigenvalues i : ℝ)) := by
  have hp : (A.map (algebraMap ℝ ℂ)).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    simp
  have h1 : (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + c • A.map (algebraMap ℝ ℂ)
      = (-c) • (Matrix.scalar (Fin n) (c * x) - A.map (algebraMap ℝ ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      linear_combination (x : ℂ) * hc
    · simp [h, Matrix.diagonal]
  rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly, hp, Polynomial.eval_prod, Fintype.card_fin,
    show (-c) ^ n = ∏ _i : Fin n, (-c) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination (-(x : ℂ)) * hc

theorem det_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).det = ∏ i, (x ^ 2 + hA.eigenvalues i ^ 2) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI' : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg, hI]
  have key : (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).map (algebraMap ℝ ℂ)
      = ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)) *
        ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (-Complex.I) • A.map (algebraMap ℝ ℂ)) := by
    have e : (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).map (algebraMap ℝ ℂ)
        = ((x : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) + A.map (algebraMap ℝ ℂ) * A.map (algebraMap ℝ ℂ) := by
      rw [← Matrix.map_mul]
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [e, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, one_mul, mul_one, mul_neg, hI, neg_neg, one_smul]
    rw [mul_comm (x : ℂ) Complex.I, neg_smul, sq]
    abel
  have h := congrArg Matrix.det key
  rw [Matrix.det_mul, det_lin A hA x _ hI, det_lin A hA x _ hI', ← prod_mul_distrib] at h
  have h2 : ((x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).map (algebraMap ℝ ℂ)).det
      = (((x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).det : ℝ) : ℂ) :=
    (RingHom.map_det (algebraMap ℝ ℂ) _).symm
  rw [h2] at h
  apply Complex.ofReal_injective
  rw [h, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  push_cast
  linear_combination (-(hA.eigenvalues i : ℂ) ^ 2) * hI

theorem energy_eig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hA : (G.adjMatrix ℝ).IsHermitian) :
    OMA.S_tricyclic_graph_maximal_energy.energy G = ∑ i, |hA.eigenvalues i| := by
  unfold OMA.S_tricyclic_graph_maximal_energy.energy
  have : (G.adjMatrix ℝ).charpoly.roots = univ.val.map hA.eigenvalues := by
    simpa using hA.roots_charpoly_eq_eigenvalues
  convert congrArg (fun m : Multiset ℝ => (m.map fun x => |x|).sum) this using 1
  · congr!
  · rw [Multiset.map_map]; rfl

theorem energy_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    OMA.S_tricyclic_graph_maximal_energy.energy G = OMA.S_tricyclic_graph_maximal_energy.energy H := by
  classical
  have : (G.adjMatrix ℝ) = (H.adjMatrix ℝ).submatrix e.toEquiv e.toEquiv := by
    ext i j
    have h := e.map_rel_iff (a := i) (b := j)
    simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    exact if_congr h.symm rfl rfl
  unfold OMA.S_tricyclic_graph_maximal_energy.energy
  rw [show (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly by
    rw [this]; exact Matrix.charpoly_reindex e.toEquiv.symm (H.adjMatrix ℝ)]

theorem hex (a b : ℕ) : a < 18 ∧ b = a / 6 * 6 + (a % 6 + 1) % 6 ↔ (a < 6 ∧ b = (a + 1) % 6) ∨
    (6 ≤ a ∧ a < 12 ∧ b = (a - 6 + 1) % 6 + 6) ∨ (12 ≤ a ∧ a < 18 ∧ b = (a - 12 + 1) % 6 + 12) := by
  by_cases h1 : a < 6
  · have e : a / 6 * 6 + (a % 6 + 1) % 6 = (a + 1) % 6 := by omega
    rw [e]
    have f : a < 18 := by omega
    have g : ¬ 6 ≤ a := by omega
    have g' : ¬ 12 ≤ a := by omega
    simp [h1, f, g, g']
  by_cases h2 : a < 12
  · have e : a / 6 * 6 + (a % 6 + 1) % 6 = (a - 6 + 1) % 6 + 6 := by omega
    rw [e]
    have f : a < 18 := by omega
    have g : 6 ≤ a := by omega
    have g' : ¬ 12 ≤ a := by omega
    simp [h1, h2, f, g, g']
  by_cases h3 : a < 18
  · have e : a / 6 * 6 + (a % 6 + 1) % 6 = (a - 12 + 1) % 6 + 12 := by omega
    rw [e]
    have g : 12 ≤ a := by omega
    simp [h1, h2, h3, g]
  simp [h1, h2, h3]

/-- the graph written in the hypotheses is `P_n^{6,6,6}` -/
theorem p_eq (n : ℕ) : SimpleGraph.fromRel (fun i j : Fin n => (i.val < 18 ∧ j.val = i.val / 6 * 6 + (i.val % 6 + 1) % 6) ∨
    (18 ≤ i.val ∧ j.val = i.val + 1) ∨ (j.val = 18 ∧ (i.val = 0 ∨ i.val = 6)) ∨ (i.val = 12 ∧ j.val = n - 1)) =
    OMA.S_tricyclic_graph_maximal_energy.P n := by
  have key : ∀ i j : Fin n, ((i.val < 18 ∧ j.val = i.val / 6 * 6 + (i.val % 6 + 1) % 6) ∨
      (18 ≤ i.val ∧ j.val = i.val + 1) ∨ (j.val = 18 ∧ (i.val = 0 ∨ i.val = 6)) ∨ (i.val = 12 ∧ j.val = n - 1)) =
      OMA.S_tricyclic_graph_maximal_energy.rel n i j := fun i j => by
    unfold OMA.S_tricyclic_graph_maximal_energy.rel
    rw [hex, and_or_left, and_comm (a := j.val = 18) (b := i.val = 0), and_comm (a := j.val = 18) (b := i.val = 6)]
    simp only [or_assoc]
  unfold OMA.S_tricyclic_graph_maximal_energy.P
  exact congrArg SimpleGraph.fromRel (funext fun i => funext fun j => key i j)


/-- a smaller weighted determinant, with `sum |a| < sum |b|`, gives a strictly smaller energy -/
theorem weighted {n m : ℕ} (s r : Fin n → ℝ) (a b : Fin m → ℝ) (hab : ∑ i, |a i| < ∑ i, |b i|)
    (h : ∀ x : ℝ, 0 < x → (∏ i, (x ^ 2 + b i ^ 2)) * ∏ i, (x ^ 2 + s i ^ 2) ≤
      (∏ i, (x ^ 2 + a i ^ 2)) * ∏ i, (x ^ 2 + r i ^ 2)) : ∑ i, |s i| < ∑ i, |r i| := by
  have := (compare (Sum.elim s b) (Sum.elim r a) rfl fun x hx => by
    have h1 := h x hx
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    linarith).1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
  linarith

theorem beats {n : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (F : ℝ → ℝ)
    (hF : ∀ x : ℝ, 0 < x → (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + H.adjMatrix ℝ * H.adjMatrix ℝ).det = F x ^ 2)
    (hB : (∀ x, 0 < x → (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det < F x ^ 2) ∨
      ∃ (m : ℕ) (a b : Fin m → ℝ), ∑ i, |a i| < ∑ i, |b i| ∧ ∀ x, 0 < x →
        (∏ i, (x ^ 2 + b i ^ 2)) * (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det ≤
          (∏ i, (x ^ 2 + a i ^ 2)) * F x ^ 2) :
    OMA.S_tricyclic_graph_maximal_energy.energy G < OMA.S_tricyclic_graph_maximal_energy.energy H := by
  have hG : (G.adjMatrix ℝ).IsHermitian := G.isSymm_adjMatrix
  have hH : (H.adjMatrix ℝ).IsHermitian := H.isSymm_adjMatrix
  rw [energy_eig G hG, energy_eig H hH]
  rcases hB with h | ⟨m, a, b, hab, h⟩
  · have h' : ∀ x : ℝ, 0 < x → ∏ i, (x ^ 2 + hG.eigenvalues i ^ 2) < ∏ i, (x ^ 2 + hH.eigenvalues i ^ 2) := fun x hx => by
      rw [← det_eig _ hG, ← det_eig _ hH, hF x hx]; exact h x hx
    exact (compare _ _ rfl fun x hx => (h' x hx).le).2 h'
  · refine weighted _ _ a b hab fun x hx => ?_
    rw [← det_eig _ hG, ← det_eig _ hH, hF x hx]; exact h x hx

/-- the four determinant statements imply the theorem on tricyclic graphs of maximal energy -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_tricyclic_graph_maximal_energy.main := by
  intro h1 h2 h3 h4 n hn G hG hE
  suffices key : OMA.S_tricyclic_graph_maximal_energy.energy G <
        OMA.S_tricyclic_graph_maximal_energy.energy (SimpleGraph.fromRel (fun i j : Fin n => (i.val < 18 ∧ j.val = i.val / 6 * 6 + (i.val % 6 + 1) % 6) ∨
      (18 ≤ i.val ∧ j.val = i.val + 1) ∨ (j.val = 18 ∧ (i.val = 0 ∨ i.val = 6)) ∨ (i.val = 12 ∧ j.val = n - 1))) ∨
      Nonempty (G ≃g (SimpleGraph.fromRel (fun i j : Fin n => (i.val < 18 ∧ j.val = i.val / 6 * 6 + (i.val % 6 + 1) % 6) ∨
      (18 ≤ i.val ∧ j.val = i.val + 1) ∨ (j.val = 18 ∧ (i.val = 0 ∨ i.val = 6)) ∨ (i.val = 12 ∧ j.val = n - 1)))) by
    rw [p_eq] at key
    rcases key with h | ⟨⟨e⟩⟩
    · exact ⟨h.le, fun h' => absurd h' h.ne⟩
    · exact ⟨(energy_iso e).le, fun _ => ⟨e⟩⟩
  have w := (h3 n hn).1
  rcases h1 n hn G hG hE with ⟨k, φ, c1, c2, c3, c4, hp⟩ | ⟨k, φ, c1, c2, c3, c4, hp⟩ | ⟨k, φ, c1, c2, c3, c4, hp⟩ |
    ⟨k, φ, hp⟩ | ⟨a, b, c, t, φ, c1, c2, c3, c4, c5, he⟩ | ⟨r, s, t, φ, c1, c2, c3, he⟩ |
    ⟨r, s, d, t, φ, c1, c2, c3, c4, he⟩
  · exact Or.inl (beats G _ _ w ((h2 n hn G).1 k c1 c2 c3 c4 φ hp))
  · exact Or.inl (beats G _ _ w ((h2 n hn G).2.1 k c1 c2 c3 c4 φ hp))
  · exact Or.inl (beats G _ _ w ((h2 n hn G).2.2.1 k c1 c2 c3 c4 φ hp))
  · exact Or.inl (beats G _ _ w ((h2 n hn G).2.2.2 k φ hp))
  · exact Or.inl (beats G _ _ w ((h3 n hn).2 G a b c t c1 c2 c3 c4 c5 φ he))
  · rcases (h4 n hn G r s t c1 c2 c3).1 φ he with h | h
    · exact Or.inl (beats G _ _ w h)
    · exact Or.inr h
  · rcases (h4 n hn G r s t c1 c2 c4).2 d c3 φ he with h | h
    · exact Or.inl (beats G _ _ w h)
    · exact Or.inr h

end OMA.R_tricyclic_graph_maximal_energy_R1
