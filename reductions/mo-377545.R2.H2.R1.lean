import OMAReductions.R_mo_377545_R2

/-!
For m < n we prove connectivity directly. Smooth approximation of the
straight-line homotopy on the (m+1)-cube, followed by a small translation,
avoids zero in the (n+1)-dimensional ambient space. A cutoff leaves the
ends and the boundary fixed. Radial projection gives a relative homotopy.

The four remaining inputs are degree, stability of the cardinality under
one suspension, the first stable sphere of each positive stem, and the
strictly unstable groups above the diagonal. Each test needs just one
basepoint. Reflection below transfers it to any other point.
-/

namespace OMA.R_mo_377545_R2_H2_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x : Sphere n, Infinite (HomotopyGroup.Pi n (Sphere n) x)

-- The cardinality consequence of the isomorphism range of Freudenthal.
def H2 : Prop :=
  ∀ n s : ℕ, 0 < s → s + 2 ≤ n →
    ∃ (x : Sphere n) (y : Sphere (n + 1)),
      Nat.card (HomotopyGroup.Pi (n + s) (Sphere n) x) =
        Nat.card (HomotopyGroup.Pi ((n + 1) + s) (Sphere (n + 1)) y)

def H3 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ x : Sphere (s + 2), ∀ p : ℕ, p.Prime → 3 < p →
    Nat.card (HomotopyGroup.Pi (2*s + 2) (Sphere (s + 2)) x) ≠ p

def H4 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → n < m → 2*n - 1 ≤ m → ∃ x : Sphere n,
    ∀ p : ℕ, p.Prime → 3 < p → Nat.card (HomotopyGroup.Pi m (Sphere n) x) ≠ p

/-- A relative avoidance lemma. A map from a smaller real vector space
can be pushed off zero without moving any of its unit values. -/
lemma avoid_zero {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] (dim : Module.finrank ℝ A < Module.finrank ℝ B)
    (F : A → B) (hf : Continuous F) :
    ∃ G : A → B, Continuous G ∧ (∀ z, G z ≠ 0) ∧ ∀ z, ‖F z‖ = 1 → G z = F z := by
  obtain ⟨g, hg, close, _⟩ := hf.exists_contDiff_approx 1
    (ε := fun _ => 1/4) continuous_const (fun _ => by norm_num)
  obtain ⟨v, hv, small⟩ := (hg.dense_compl_range_of_finrank_lt_finrank dim).exists_dist_lt
    0 (show (0:ℝ) < 1/4 by norm_num)
  have vn : ‖v‖ < 1/4 := by simpa using small
  let c := fun z => max 0 (min 1 (2 - 2*‖F z‖))
  refine ⟨fun z => F z + c z • ((g z - F z) - v), ?_, ?_, ?_⟩
  · have hc : Continuous c := by unfold c; fun_prop
    have hg' := hg.continuous
    fun_prop
  · intro z hz
    dsimp only at hz
    by_cases h : ‖F z‖ ≤ 1/2
    · have h1 : c z = 1 := by
        unfold c
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [h1, one_smul, show F z + (g z - F z - v) = g z - v by abel] at hz
      exact hv ⟨z, sub_eq_zero.mp hz⟩
    · have hc : ‖c z‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ c z from le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)
      have hd := close z
      rw [dist_eq_norm] at hd
      have ne : ‖F z‖ < 1/2 := calc
        ‖F z‖ = ‖c z • ((g z - F z) - v)‖ := (congrArg norm (eq_neg_of_add_eq_zero_left hz)).trans (norm_neg _)
        _ ≤ ‖(g z - F z) - v‖ := by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hc
        _ ≤ ‖g z - F z‖ + ‖v‖ := norm_sub_le _ _
        _ < 1/2 := by linarith
      exact h ne.le
  · intro z hz
    simp [c, hz]

lemma null_below {m n : ℕ} (hmn : m < n) {x : Sphere n}
    (f : GenLoop (Fin m) (Sphere n) x) : GenLoop.Homotopic f GenLoop.const := by
  let X := I × (Fin m → I)
  let A := ℝ × (Fin m → ℝ)
  let B := EuclideanSpace ℝ (Fin (n+1))
  let F : X → B := fun z => (1 - (z.1:ℝ)) • (f z.2).1 + (z.1:ℝ) • x.1
  have hc : Continuous F := by
    have hfc : Continuous (fun t => (f t).1) := continuous_subtype_val.comp f.1.continuous
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hfc.comp continuous_snd) |>.add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  let inc : X → A := fun z => (z.1, fun i => z.2 i)
  let cut : A → X := fun z => (Set.projIcc 0 1 zero_le_one z.1,
    fun i => Set.projIcc 0 1 zero_le_one (z.2 i))
  have hi : Continuous inc := continuous_fst.subtype_val.prodMk
    (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).subtype_val)
  have hcut : Continuous cut := (continuous_projIcc.comp continuous_fst).prodMk
    (continuous_pi fun i => continuous_projIcc.comp ((continuous_apply i).comp continuous_snd))
  have hd : Module.finrank ℝ A < Module.finrank ℝ B := by
    simp [A, B, Module.finrank_prod]
    omega
  obtain ⟨G, hg, nz, fix⟩ := avoid_zero hd (F ∘ cut) (hc.comp hcut)
  let H : X → Sphere n := fun z => ⟨‖G (inc z)‖⁻¹ • G (inc z), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz _))⟩
  have hH : Continuous H :=
    ((hg.comp hi).norm.inv₀ (fun z => norm_ne_zero_iff.mpr (nz _)) |>.smul (hg.comp hi)).subtype_mk _
  have agrees (z : X) (y : Sphere n) (hy : F z = y.1) : H z = y := by
    have yn : ‖y.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using y.2
    have eq : cut (inc z) = z := by simp [cut, inc]
    have fixed : G (inc z) = y.1 := (fix _ (by rw [Function.comp_apply, eq, hy, yn])).trans
      (by rw [Function.comp_apply, eq, hy])
    apply Subtype.ext
    change ‖G (inc z)‖⁻¹ • G (inc z) = y.1
    rw [fixed, yn, inv_one, one_smul]
  refine ⟨{ toFun := H
            continuous_toFun := hH
            map_zero_left := fun t => agrees (0,t) (f t) (by simp [F])
            map_one_left := fun t => agrees (1,t) x (by simp [F])
            prop' := ?_ }⟩
  intro u t ht
  apply agrees (u,t) (f t)
  simp only [F, GenLoop.boundary f t ht, ← add_smul, sub_add_cancel, one_smul]

theorem below_dimension (m n : ℕ) (x : Sphere n) (h : m < n) :
    Subsingleton (HomotopyGroup.Pi m (Sphere n) x) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with
  | _ f =>
    induction b using Quotient.inductionOn with
    | _ g => exact Quotient.sound ((null_below h f).trans (null_below h g).symm)

lemma sphere_change_point {n : ℕ} (m : ℕ) (x y : Sphere n) :
    Nonempty (HomotopyGroup.Pi m (Sphere n) x ≃ HomotopyGroup.Pi m (Sphere n) y) := by
  let V := (Submodule.span ℝ ({x.1 - y.1} : Set (EuclideanSpace ℝ (Fin (n+1)))))ᗮ
  have hR (z : Sphere n) : V.reflection z.1 ∈ Metric.sphere 0 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using z.2
  let R : C(Sphere n, Sphere n) := ⟨fun z => ⟨V.reflection z.1, hR z⟩,
    (V.reflection.continuous.comp continuous_subtype_val).subtype_mk hR⟩
  have inv (z : Sphere n) : R (R z) = z :=
    Subtype.ext (V.reflection_reflection z.1)
  have fwd : R x = y := by
    apply Subtype.ext
    apply Submodule.reflection_sub
    exact (show ‖x.1‖ = 1 by simp).trans
      (show ‖y.1‖ = 1 by simp).symm
  have rev : R y = x := by rw [← fwd, inv]
  let push {u v : Sphere n} (e : R u = v) (f : GenLoop (Fin m) (Sphere n) u) :
      GenLoop (Fin m) (Sphere n) v :=
    ⟨R.comp f.1, fun t ht => (congrArg R (GenLoop.boundary f t ht)).trans e⟩
  have twice {u v : Sphere n} (e : R u = v) (d : R v = u)
      (f : GenLoop (Fin m) (Sphere n) u) : push d (push e f) = f :=
    GenLoop.ext _ _ fun t => inv (f t)
  let e : GenLoop (Fin m) (Sphere n) x ≃ GenLoop (Fin m) (Sphere n) y :=
    ⟨push fwd, push rev, twice fwd rev, twice rev fwd⟩
  refine ⟨Quotient.congr e ?_⟩
  intro f g
  change GenLoop.Homotopic f g ↔ GenLoop.Homotopic (push fwd f) (push fwd g)
  constructor
  · intro h
    exact ContinuousMap.HomotopicRel.comp_continuousMap h R
  · intro h
    have d : GenLoop.Homotopic (push rev (push fwd f)) (push rev (push fwd g)) :=
      ContinuousMap.HomotopicRel.comp_continuousMap h R
    rwa [twice fwd rev f, twice fwd rev g] at d

lemma same_card {n : ℕ} (m : ℕ) (x y : Sphere n) :
    Nat.card (HomotopyGroup.Pi m (Sphere n) x) =
    Nat.card (HomotopyGroup.Pi m (Sphere n) y) := by
  obtain ⟨e⟩ := sphere_change_point m x y
  exact Nat.card_congr e

lemma stable_range (susp : H2) (first : H3) (s n p : ℕ) (hs : 0 < s)
    (hp : p.Prime) (hp3 : 3 < p) (h : s+2 ≤ n) (x : Sphere n) :
    Nat.card (HomotopyGroup.Pi (n+s) (Sphere n) x) ≠ p := by
  induction n, h using Nat.le_induction with
  | base =>
    obtain ⟨y, test⟩ := first s hs
    rw [same_card _ x y, show s+2+s = 2*s+2 by omega]
    exact test p hp hp3
  | succ n le ih =>
    obtain ⟨a, b, eq⟩ := susp n s hs le
    rw [same_card _ x b, ← eq]
    exact ih a

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_377545_R2.H2 := by
  intro diagonal susp first unstable n k p x hn hp hp3
  rcases lt_trichotomy (k+1) n with lt | eq | gt
  · let _ := below_dimension _ _ x lt
    rw [Nat.card_unique]
    omega
  · obtain ⟨y, inf⟩ := diagonal n hn
    rw [eq, same_card _ x y, Nat.card_eq_zero_of_infinite]
    omega
  · by_cases hi : 2*n - 1 ≤ k+1
    · obtain ⟨y, test⟩ := unstable n (k+1) hn gt hi
      rw [same_card _ x y]
      exact test p hp hp3
    · have h := stable_range susp first (k+1-n) n p (by omega) hp hp3 (by omega) x
      rwa [show n+(k+1-n) = k+1 by omega] at h

end OMA.R_mo_377545_R2_H2_R1
