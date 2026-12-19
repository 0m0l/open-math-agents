import OMAStatements.S_mo_267118

/-!
# Disproof of MathOverflow 267118

For every infinite, connected, locally finite simple graph `G` and every vertex `o`, we prove the
universal diffusive upper bound
`OMA.S_mo_267118.returnProb G o (2 * n) ≤ 8 * (G.degree o : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))`
for all `n ≥ 1`, with no bounded-degree assumption.

Evaluating `OMA.S_mo_267118.main` at `α = 1 / 4` then yields `1 = 0` in both the bipartite and
non-bipartite branches, refuting `OMA.S_mo_267118.main`.
-/

namespace MO267118

open Filter Topology
open scoped Classical

section GraphBasics

variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite]

lemma degree_pos (hinf : Infinite V) (hconn : G.Connected) (x : V) : 0 < G.degree x := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ({x} : Finset V)
  have hne : x ≠ y := by
    intro h
    exact hy (by simp [h])
  obtain ⟨w⟩ := hconn x y
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ z _ h _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset x z).mpr h⟩

lemma degree_pos_real (hinf : Infinite V) (hconn : G.Connected) (x : V) :
    (0 : ℝ) < G.degree x :=
  Nat.cast_pos.mpr (degree_pos G hinf hconn x)

lemma degree_ne_zero_real (hinf : Infinite V) (hconn : G.Connected) (x : V) :
    (G.degree x : ℝ) ≠ 0 :=
  ne_of_gt (degree_pos_real G hinf hconn x)

lemma degree_ge_one_real (hinf : Infinite V) (hconn : G.Connected) (x : V) :
    (1 : ℝ) ≤ G.degree x := by
  exact_mod_cast Nat.succ_le_of_lt (degree_pos G hinf hconn x)

/-- One-step neighborhood expansion of a finite vertex set. -/
noncomputable def expand (S : Finset V) : Finset V :=
  S ∪ S.biUnion fun x ↦ G.neighborFinset x

lemma subset_expand (S : Finset V) : S ⊆ expand G S :=
  Finset.subset_union_left

lemma adj_mem_expand {S : Finset V} {x y : V} (hx : x ∈ S) (hxy : G.Adj x y) :
    y ∈ expand G S :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x y).mpr hxy⟩)

lemma expand_mono {S T : Finset V} (h : S ⊆ T) : expand G S ⊆ expand G T := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · exact Finset.mem_union_left _ (h hv)
  · rcases Finset.mem_biUnion.mp hv with ⟨x, hx, hxv⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, h hx, hxv⟩)

lemma iterate_expand_mono (S : Finset V) {m n : ℕ} (h : m ≤ n) :
    (expand G)^[m] S ⊆ (expand G)^[n] S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (subset_expand G _)

lemma mem_iterate_expand (o : V) (m : ℕ) : o ∈ (expand G)^[m] {o} := by
  have h0 : o ∈ (expand G)^[0] {o} := by simp
  exact iterate_expand_mono G {o} (Nat.zero_le m) h0

lemma sum_neighbors_eq_filter {S : Finset V} (F : V → V → ℝ)
    (hF : ∀ x y, G.Adj x y → x ∉ S → y ∉ S → F x y = 0) (x : V) :
    ∑ y ∈ G.neighborFinset x, F x y =
      ∑ y ∈ expand G S, if G.Adj x y then F x y else 0 := by
  have hsub :
      ∑ y ∈ G.neighborFinset x, F x y =
        ∑ y ∈ (G.neighborFinset x) ∩ (expand G S), F x y := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro y hy hynot
    have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    have hyT : y ∉ expand G S := by
      intro hyT
      exact hynot (Finset.mem_inter.mpr ⟨hy, hyT⟩)
    have hyS : y ∉ S := fun hyS ↦ hyT (subset_expand G S hyS)
    have hxS : x ∉ S := fun hxS ↦ hyT (adj_mem_expand G hxS hxy)
    exact hF x y hxy hxS hyS
  rw [hsub, ← Finset.sum_filter]
  congr 1
  ext y
  simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]

lemma sum_neighbors_swap {S : Finset V} (F : V → V → ℝ)
    (hF : ∀ x y, G.Adj x y → x ∉ S → y ∉ S → F x y = 0) :
    ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, F x y =
      ∑ y ∈ expand G S, ∑ x ∈ G.neighborFinset y, F x y := by
  have hL :
      ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, F x y =
        ∑ x ∈ expand G S, ∑ y ∈ expand G S, if G.Adj x y then F x y else 0 :=
    Finset.sum_congr rfl fun x _ ↦ sum_neighbors_eq_filter G F hF x
  have hF' : ∀ y x, G.Adj y x → y ∉ S → x ∉ S → F x y = 0 :=
    fun y x hyx hy hx ↦ hF x y hyx.symm hx hy
  have hR :
      ∑ y ∈ expand G S, ∑ x ∈ G.neighborFinset y, F x y =
        ∑ y ∈ expand G S, ∑ x ∈ expand G S, if G.Adj y x then F x y else 0 :=
    Finset.sum_congr rfl fun y _ ↦ sum_neighbors_eq_filter G (fun y x ↦ F x y) hF' y
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxy : G.Adj x y
  · simp [hxy, hxy.symm]
  · have hyx : ¬ G.Adj y x := fun h ↦ hxy h.symm
    simp [hxy, hyx]

end GraphBasics

section Operators

variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite]

/-- Markov averaging operator `(P f)(x) = (deg x)⁻¹ ∑_{y ~ x} f(y)`. -/
noncomputable def stepP (f : V → ℝ) (x : V) : ℝ :=
  ((G.degree x : ℝ))⁻¹ * ∑ y ∈ G.neighborFinset x, f y

/-- Lazy Markov operator `(Q f)(x) = (f(x) + (P f)(x)) / 2`. -/
noncomputable def stepQ (f : V → ℝ) (x : V) : ℝ :=
  (f x + stepP G f x) / 2

lemma stepP_nonneg {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ stepP G f x := by
  unfold stepP
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun y _ ↦ hf y)

lemma stepQ_nonneg {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ stepQ G f x := by
  unfold stepQ
  linarith [hf x, stepP_nonneg G hf x]

lemma stepP_support {S : Finset V} {f : V → ℝ} (hf : ∀ x, x ∉ S → f x = 0) :
    ∀ x, x ∉ expand G S → stepP G f x = 0 := by
  intro x hx
  unfold stepP
  have hzero : ∀ y ∈ G.neighborFinset x, f y = 0 := by
    intro y hy
    apply hf
    intro hyS
    have hyx : G.Adj y x := ((G.mem_neighborFinset x y).mp hy).symm
    exact hx (adj_mem_expand G hyS hyx)
  rw [Finset.sum_eq_zero hzero, mul_zero]

lemma stepQ_support {S : Finset V} {f : V → ℝ} (hf : ∀ x, x ∉ S → f x = 0) :
    ∀ x, x ∉ expand G S → stepQ G f x = 0 := by
  intro x hx
  unfold stepQ
  have hxS : x ∉ S := fun hxS ↦ hx (subset_expand G S hxS)
  rw [hf x hxS, stepP_support G hf x hx]
  ring

lemma stepP_smul (c : ℝ) (f : V → ℝ) (x : V) :
    stepP G (fun y ↦ c * f y) x = c * stepP G f x := by
  unfold stepP
  rw [← Finset.mul_sum]
  ring

lemma stepQ_smul (c : ℝ) (f : V → ℝ) (x : V) :
    stepQ G (fun y ↦ c * f y) x = c * stepQ G f x := by
  unfold stepQ
  rw [stepP_smul]
  ring

lemma stepQ_iterate_smul (c : ℝ) (f : V → ℝ) (n : ℕ) :
    (stepQ G)^[n] (fun y ↦ c * f y) = fun y ↦ c * (stepQ G)^[n] f y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    exact stepQ_smul G c ((stepQ G)^[n] f) x

lemma stepP_sum {ι : Type*} (s : Finset ι) (F : ι → V → ℝ) (x : V) :
    stepP G (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, stepP G (F i) x := by
  unfold stepP
  rw [Finset.sum_comm, Finset.mul_sum]

lemma stepQ_iterate_eq_binom (g : V → ℝ) (N : ℕ) :
    ∀ x, (stepQ G)^[N] g x =
      ((2 : ℝ) ^ N)⁻¹ *
        ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (stepP G)^[j] g x := by
  induction N with
  | zero =>
    intro x
    simp
  | succ N ih =>
    intro x
    rw [Function.iterate_succ_apply']
    change ((stepQ G)^[N] g x + stepP G ((stepQ G)^[N] g) x) / 2 = _
    have hP :
        stepP G ((stepQ G)^[N] g) x =
          ((2 : ℝ) ^ N)⁻¹ *
            ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (stepP G)^[j + 1] g x := by
      have hfun :
          (stepQ G)^[N] g = fun y ↦
            ((2 : ℝ) ^ N)⁻¹ *
              ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (stepP G)^[j] g y :=
        funext ih
      rw [hfun, stepP_smul, stepP_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stepP_smul, ← Function.iterate_succ_apply' (stepP G) j g]
    rw [ih x, hP]
    have hsum :
        (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (stepP G)^[j] g x) +
          (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (stepP G)^[j + 1] g x) =
        ∑ j ∈ Finset.range (N + 2), ((N + 1).choose j : ℝ) * (stepP G)^[j] g x := by
      rw [Finset.sum_range_succ' (fun j ↦ (N.choose j : ℝ) * (stepP G)^[j] g x) N]
      rw [Finset.sum_range_succ (fun j ↦ (N.choose j : ℝ) * (stepP G)^[j + 1] g x) N]
      rw [Finset.sum_range_succ' (fun j ↦ ((N + 1).choose j : ℝ) * (stepP G)^[j] g x) (N + 1)]
      rw [Finset.sum_range_succ (fun j ↦ ((N + 1).choose (j + 1) : ℝ) * (stepP G)^[j + 1] g x) N]
      have hmid :
          (∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) * (stepP G)^[j + 1] g x) +
            (∑ j ∈ Finset.range N, (N.choose j : ℝ) * (stepP G)^[j + 1] g x) =
          ∑ j ∈ Finset.range N, ((N + 1).choose (j + 1) : ℝ) * (stepP G)^[j + 1] g x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hch : ((N + 1).choose (j + 1) : ℝ) = (N.choose j : ℝ) + (N.choose (j + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ N j
        rw [hch]
        ring
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
      linarith
    have hpow : ((2 : ℝ) ^ (N + 1))⁻¹ = ((2 : ℝ) ^ N)⁻¹ / 2 := by
      rw [pow_succ]
      ring
    rw [hpow, ← hsum]
    ring

lemma stepP_mass (hinf : Infinite V) (hconn : G.Connected) {S : Finset V} {f : V → ℝ}
    (hf : ∀ x, x ∉ S → f x = 0) :
    ∑ x ∈ expand G S, (G.degree x : ℝ) * stepP G f x =
      ∑ x ∈ S, (G.degree x : ℝ) * f x := by
  have h1 :
      ∑ x ∈ expand G S, (G.degree x : ℝ) * stepP G f x =
        ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, f y := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold stepP
    rw [← mul_assoc, mul_inv_cancel₀ (degree_ne_zero_real G hinf hconn x), one_mul]
  rw [h1, sum_neighbors_swap G (fun _ y ↦ f y) (fun _ y _ _ hy ↦ hf y hy)]
  have h2 :
      ∑ y ∈ expand G S, ∑ _ ∈ G.neighborFinset y, f y =
        ∑ y ∈ expand G S, (G.degree y : ℝ) * f y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  rw [h2]
  symm
  refine Finset.sum_subset (subset_expand G S) ?_
  intro x _ hx
  rw [hf x hx, mul_zero]

lemma stepQ_mass (hinf : Infinite V) (hconn : G.Connected) {S : Finset V} {f : V → ℝ}
    (hf : ∀ x, x ∉ S → f x = 0) :
    ∑ x ∈ expand G S, (G.degree x : ℝ) * stepQ G f x =
      ∑ x ∈ S, (G.degree x : ℝ) * f x := by
  have hsplit :
      ∑ x ∈ expand G S, (G.degree x : ℝ) * stepQ G f x =
        (1 / 2 : ℝ) * (∑ x ∈ expand G S, (G.degree x : ℝ) * f x) +
          (1 / 2 : ℝ) * (∑ x ∈ expand G S, (G.degree x : ℝ) * stepP G f x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold stepQ
    ring
  have hsame :
      ∑ x ∈ expand G S, (G.degree x : ℝ) * f x = ∑ x ∈ S, (G.degree x : ℝ) * f x := by
    symm
    refine Finset.sum_subset (subset_expand G S) ?_
    intro x _ hx
    rw [hf x hx, mul_zero]
  rw [hsplit, hsame, stepP_mass G hinf hconn hf]
  ring

lemma stepP_symm (hinf : Infinite V) (hconn : G.Connected) {S : Finset V} {f g : V → ℝ}
    (hf : ∀ x, x ∉ S → f x = 0) :
    ∑ x ∈ expand G S, (G.degree x : ℝ) * f x * stepP G g x =
      ∑ x ∈ expand G S, (G.degree x : ℝ) * stepP G f x * g x := by
  have hL :
      ∑ x ∈ expand G S, (G.degree x : ℝ) * f x * stepP G g x =
        ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, f x * g y := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold stepP
    have hd : (G.degree x : ℝ) ≠ 0 := degree_ne_zero_real G hinf hconn x
    calc
      (G.degree x : ℝ) * f x * (((G.degree x : ℝ))⁻¹ * ∑ y ∈ G.neighborFinset x, g y)
          = ((G.degree x : ℝ) * ((G.degree x : ℝ))⁻¹) * (f x * ∑ y ∈ G.neighborFinset x, g y) := by
            ring
      _ = f x * ∑ y ∈ G.neighborFinset x, g y := by rw [mul_inv_cancel₀ hd, one_mul]
      _ = ∑ y ∈ G.neighborFinset x, f x * g y := Finset.mul_sum _ _ _
  have hR :
      ∑ y ∈ expand G S, (G.degree y : ℝ) * stepP G f y * g y =
        ∑ y ∈ expand G S, ∑ x ∈ G.neighborFinset y, f x * g y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    unfold stepP
    have hd : (G.degree y : ℝ) ≠ 0 := degree_ne_zero_real G hinf hconn y
    calc
      (G.degree y : ℝ) * (((G.degree y : ℝ))⁻¹ * ∑ x ∈ G.neighborFinset y, f x) * g y
          = ((G.degree y : ℝ) * ((G.degree y : ℝ))⁻¹) * ((∑ x ∈ G.neighborFinset y, f x) * g y) := by
            ring
      _ = (∑ x ∈ G.neighborFinset y, f x) * g y := by rw [mul_inv_cancel₀ hd, one_mul]
      _ = ∑ x ∈ G.neighborFinset y, f x * g y := Finset.sum_mul _ _ _
  rw [hL, hR]
  exact sum_neighbors_swap G (fun x y ↦ f x * g y) (fun x y _ hx _ ↦ by rw [hf x hx, zero_mul])

lemma stepQ_symm (hinf : Infinite V) (hconn : G.Connected) {S : Finset V} {f g : V → ℝ}
    (hf : ∀ x, x ∉ S → f x = 0) :
    ∑ x ∈ expand G S, (G.degree x : ℝ) * f x * stepQ G g x =
      ∑ x ∈ expand G S, (G.degree x : ℝ) * stepQ G f x * g x := by
  have hL :
      ∑ x ∈ expand G S, (G.degree x : ℝ) * f x * stepQ G g x =
        (1 / 2 : ℝ) * (∑ x ∈ expand G S, (G.degree x : ℝ) * f x * g x) +
          (1 / 2 : ℝ) * (∑ x ∈ expand G S, (G.degree x : ℝ) * f x * stepP G g x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold stepQ
    ring
  have hR :
      ∑ x ∈ expand G S, (G.degree x : ℝ) * stepQ G f x * g x =
        (1 / 2 : ℝ) * (∑ x ∈ expand G S, (G.degree x : ℝ) * f x * g x) +
          (1 / 2 : ℝ) * (∑ x ∈ expand G S, (G.degree x : ℝ) * stepP G f x * g x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold stepQ
    ring
  rw [hL, hR, stepP_symm G hinf hconn hf]

lemma stepP_contraction (hinf : Infinite V) (hconn : G.Connected) {S : Finset V} {f : V → ℝ}
    (hf : ∀ x, x ∉ S → f x = 0) :
    ∑ x ∈ expand G S, (G.degree x : ℝ) * (stepP G f x) ^ 2 ≤
      ∑ x ∈ S, (G.degree x : ℝ) * (f x) ^ 2 := by
  have hpt :
      ∀ x : V, (G.degree x : ℝ) * (stepP G f x) ^ 2 ≤ ∑ y ∈ G.neighborFinset x, (f y) ^ 2 := by
    intro x
    have hdpos : (0 : ℝ) < G.degree x := degree_pos_real G hinf hconn x
    have hdne : (G.degree x : ℝ) ≠ 0 := ne_of_gt hdpos
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G.neighborFinset x) (fun _ ↦ (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      G.card_neighborFinset_eq_degree] at hcs
    unfold stepP
    have hrew :
        (G.degree x : ℝ) * (((G.degree x : ℝ))⁻¹ * ∑ y ∈ G.neighborFinset x, f y) ^ 2 =
          ((G.degree x : ℝ))⁻¹ * (∑ y ∈ G.neighborFinset x, f y) ^ 2 := by
      field_simp [hdne]
    rw [hrew]
    calc
      ((G.degree x : ℝ))⁻¹ * (∑ y ∈ G.neighborFinset x, f y) ^ 2
          ≤ ((G.degree x : ℝ))⁻¹ * ((G.degree x : ℝ) * ∑ y ∈ G.neighborFinset x, f y ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hdpos.le)
      _ = ∑ y ∈ G.neighborFinset x, f y ^ 2 := by field_simp [hdne]
  have hsum :
      ∑ x ∈ expand G S, (G.degree x : ℝ) * (stepP G f x) ^ 2 ≤
        ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f y) ^ 2 :=
    Finset.sum_le_sum fun x _ ↦ hpt x
  have hswap :
      ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f y) ^ 2 =
        ∑ y ∈ expand G S, (G.degree y : ℝ) * (f y) ^ 2 := by
    rw [sum_neighbors_swap G (fun _ y ↦ (f y) ^ 2) (fun _ y _ _ hy ↦ by rw [hf y hy]; ring)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hsub :
      ∑ y ∈ expand G S, (G.degree y : ℝ) * (f y) ^ 2 = ∑ y ∈ S, (G.degree y : ℝ) * (f y) ^ 2 := by
    symm
    refine Finset.sum_subset (subset_expand G S) ?_
    intro y _ hy
    rw [hf y hy]
    ring
  linarith

lemma stepQ_energy_drop (hinf : Infinite V) (hconn : G.Connected) {S : Finset V} {f : V → ℝ}
    (hf : ∀ x, x ∉ S → f x = 0) :
    (1 / 4 : ℝ) * (∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2) ≤
      (∑ x ∈ S, (G.degree x : ℝ) * (f x) ^ 2) -
        ∑ x ∈ expand G S, (G.degree x : ℝ) * (stepQ G f x) ^ 2 := by
  have hsame :
      ∑ x ∈ expand G S, (G.degree x : ℝ) * (f x) ^ 2 =
        ∑ x ∈ S, (G.degree x : ℝ) * (f x) ^ 2 := by
    symm
    refine Finset.sum_subset (subset_expand G S) ?_
    intro x _ hx
    rw [hf x hx]
    ring
  have hE :
      ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 =
        2 * (∑ x ∈ expand G S, (G.degree x : ℝ) * (f x) ^ 2) -
          2 * (∑ x ∈ expand G S, (G.degree x : ℝ) * f x * stepP G f x) := by
    have hexp :
        ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 =
          (∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f x) ^ 2) -
            2 * (∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, f x * f y) +
              (∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f y) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    have hA :
        ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f x) ^ 2 =
          ∑ x ∈ expand G S, (G.degree x : ℝ) * (f x) ^ 2 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hB :
        ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f y) ^ 2 =
          ∑ x ∈ expand G S, (G.degree x : ℝ) * (f x) ^ 2 := by
      rw [sum_neighbors_swap G (fun _ y ↦ (f y) ^ 2) (fun _ y _ _ hy ↦ by rw [hf y hy]; ring)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hC :
        ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, f x * f y =
          ∑ x ∈ expand G S, (G.degree x : ℝ) * f x * stepP G f x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold stepP
      have hd : (G.degree x : ℝ) ≠ 0 := degree_ne_zero_real G hinf hconn x
      rw [← Finset.mul_sum]
      field_simp [hd]
    rw [hexp, hA, hB, hC]
    ring
  have hQ :
      (∑ x ∈ expand G S, (G.degree x : ℝ) * (f x) ^ 2) -
          ∑ x ∈ expand G S, (G.degree x : ℝ) * (stepQ G f x) ^ 2 =
        (1 / 2 : ℝ) * ((∑ x ∈ expand G S, (G.degree x : ℝ) * (f x) ^ 2) -
            ∑ x ∈ expand G S, (G.degree x : ℝ) * f x * stepP G f x) +
          (1 / 4 : ℝ) * ((∑ x ∈ expand G S, (G.degree x : ℝ) * (f x) ^ 2) -
            ∑ x ∈ expand G S, (G.degree x : ℝ) * (stepP G f x) ^ 2) := by
    have h1 :
        ∑ x ∈ expand G S, (G.degree x : ℝ) * ((f x) ^ 2 - (stepQ G f x) ^ 2) =
          (∑ x ∈ expand G S, (G.degree x : ℝ) * (f x) ^ 2) -
            ∑ x ∈ expand G S, (G.degree x : ℝ) * (stepQ G f x) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have h2 :
        ∑ x ∈ expand G S, (G.degree x : ℝ) * ((f x) ^ 2 - (stepQ G f x) ^ 2) =
          ∑ x ∈ expand G S,
            ((1 / 2 : ℝ) * ((G.degree x : ℝ) * (f x) ^ 2 - (G.degree x : ℝ) * f x * stepP G f x) +
              (1 / 4 : ℝ) * ((G.degree x : ℝ) * (f x) ^ 2 -
                (G.degree x : ℝ) * (stepP G f x) ^ 2)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold stepQ
      ring
    rw [← h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hcontr := stepP_contraction G hinf hconn hf
  linarith

end Operators

section WalkProb

variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite]

/-- `n`-step transition probability from `u` to `o`. -/
noncomputable def walkProb (o : V) (n : ℕ) (u : V) : ℝ :=
  ∑ w ∈ G.finsetWalkLength n u o, (w.darts.map fun d ↦ ((G.degree d.fst : ℝ))⁻¹).prod

lemma walkProb_zero (o u : V) : walkProb G o 0 u = if u = o then 1 else 0 := by
  unfold walkProb SimpleGraph.finsetWalkLength
  by_cases h : u = o
  · subst h
    simp
  · simp [h]

lemma walkProb_nonneg (o : V) (n : ℕ) (u : V) : 0 ≤ walkProb G o n u := by
  unfold walkProb
  refine Finset.sum_nonneg fun w _ ↦ ?_
  refine List.prod_nonneg ?_
  intro r hr
  rcases List.mem_map.mp hr with ⟨d, _, rfl⟩
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

lemma walkProb_succ (o : V) (n : ℕ) (u : V) :
    walkProb G o (n + 1) u = stepP G (walkProb G o n) u := by
  have hcons :
      ∀ {a b c : V} (h : G.Adj a b) (p : G.Walk b c),
        ((SimpleGraph.Walk.cons h p).darts.map fun d ↦ ((G.degree d.fst : ℝ))⁻¹).prod =
          ((G.degree a : ℝ))⁻¹ * (p.darts.map fun d ↦ ((G.degree d.fst : ℝ))⁻¹).prod := by
    intro a b c h p
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.prod_cons]
  conv_lhs => unfold walkProb SimpleGraph.finsetWalkLength
  unfold stepP
  rw [Finset.sum_biUnion]
  · have hstep :
        ∀ w : G.neighborSet u,
          ∑ x ∈ (G.finsetWalkLength n w o).map
              ⟨fun p ↦ SimpleGraph.Walk.cons ((G.mem_neighborSet u w.1).mp w.property) p,
                fun _ _ h ↦ by cases h; rfl⟩,
              (x.darts.map fun d ↦ ((G.degree d.fst : ℝ))⁻¹).prod =
            ((G.degree u : ℝ))⁻¹ * walkProb G o n w.1 := by
      intro w
      rw [Finset.sum_map, walkProb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact hcons ((G.mem_neighborSet u w.1).mp w.property) p
    have hsum :
        (∑ w : G.neighborSet u,
            ∑ x ∈ (G.finsetWalkLength n w o).map
                ⟨fun p ↦ SimpleGraph.Walk.cons ((G.mem_neighborSet u w.1).mp w.property) p,
                  fun _ _ h ↦ by cases h; rfl⟩,
                (x.darts.map fun d ↦ ((G.degree d.fst : ℝ))⁻¹).prod) =
          ((G.degree u : ℝ))⁻¹ * ∑ w : G.neighborSet u, walkProb G o n w.1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ hstep w
    trans ((G.degree u : ℝ))⁻¹ * ∑ w : G.neighborSet u, walkProb G o n w.1
    · exact hsum
    · congr 1
      rw [← Finset.sum_attach (G.neighborFinset u)]
      refine Fintype.sum_equiv
        ⟨fun w ↦ ⟨w.1, (G.mem_neighborFinset u w.1).mpr w.2⟩,
         fun w ↦ ⟨w.1, (G.mem_neighborFinset u w.1).mp w.2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩ _ _ (fun _ ↦ rfl)
  · intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨q₂, _, hEq⟩
    rcases w₁ with ⟨v₁, hv₁⟩
    rcases w₂ with ⟨v₂, hv₂⟩
    cases hEq
    exact hne rfl

lemma walkProb_eq_iterate (o : V) (n : ℕ) :
    walkProb G o n = (stepP G)^[n] (fun u ↦ if u = o then 1 else 0) := by
  induction n with
  | zero =>
    funext u
    exact walkProb_zero G o u
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext u
    exact walkProb_succ G o n u

/-- Support `Finset` after `m` steps starting at `o`. -/
noncomputable def suppSeq (o : V) (m : ℕ) : Finset V :=
  (expand G)^[m] {o}

/-- `m`-th iterate of `stepP` on the Dirac indicator at `o`. -/
noncomputable def gSeq (o : V) (m : ℕ) : V → ℝ :=
  (stepP G)^[m] (fun u ↦ if u = o then 1 else 0)

/-- `m`-th iterate of `stepQ` on the normalized Dirac function at `o`. -/
noncomputable def fSeq (o : V) (m : ℕ) : V → ℝ :=
  (stepQ G)^[m] (fun u ↦ if u = o then ((G.degree o : ℝ))⁻¹ else 0)

lemma gSeq_support (o : V) (m : ℕ) : ∀ x, x ∉ suppSeq G o m → gSeq G o m x = 0 := by
  induction m with
  | zero =>
    intro x hx
    simp only [suppSeq, Function.iterate_zero, id_eq, Finset.mem_singleton] at hx
    simp [gSeq, hx]
  | succ m ih =>
    intro x hx
    rw [suppSeq, Function.iterate_succ_apply'] at hx
    rw [gSeq, Function.iterate_succ_apply']
    exact stepP_support G ih x hx

lemma fSeq_support (o : V) (m : ℕ) : ∀ x, x ∉ suppSeq G o m → fSeq G o m x = 0 := by
  induction m with
  | zero =>
    intro x hx
    simp only [suppSeq, Function.iterate_zero, id_eq, Finset.mem_singleton] at hx
    simp [fSeq, hx]
  | succ m ih =>
    intro x hx
    rw [suppSeq, Function.iterate_succ_apply'] at hx
    rw [fSeq, Function.iterate_succ_apply']
    exact stepQ_support G ih x hx

lemma fSeq_nonneg (o : V) (m : ℕ) : ∀ x, 0 ≤ fSeq G o m x := by
  induction m with
  | zero =>
    intro x
    unfold fSeq
    simp only [Function.iterate_zero, id_eq]
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_refl 0
  | succ m ih =>
    intro x
    rw [fSeq, Function.iterate_succ_apply']
    exact stepQ_nonneg G ih x

lemma fSeq_mass (hinf : Infinite V) (hconn : G.Connected) (o : V) (m : ℕ) :
    ∑ x ∈ suppSeq G o m, (G.degree x : ℝ) * fSeq G o m x = 1 := by
  induction m with
  | zero =>
    simp [suppSeq, fSeq, mul_inv_cancel₀ (degree_ne_zero_real G hinf hconn o)]
  | succ m ih =>
    have hs : suppSeq G o (m + 1) = expand G (suppSeq G o m) :=
      Function.iterate_succ_apply' (expand G) m {o}
    have hf : fSeq G o (m + 1) = stepQ G (fSeq G o m) :=
      Function.iterate_succ_apply' (stepQ G) m _
    rw [hs, hf, stepQ_mass G hinf hconn (fSeq_support G o m)]
    exact ih

lemma gSeq_inner_eq (hinf : Infinite V) (hconn : G.Connected) (o : V) :
    ∀ a b : ℕ,
      ∑ x ∈ suppSeq G o (a + b), (G.degree x : ℝ) * gSeq G o a x * gSeq G o b x =
        (G.degree o : ℝ) * gSeq G o (a + b) o := by
  intro a
  induction a with
  | zero =>
    intro b
    have ho : o ∈ suppSeq G o (0 + b) := mem_iterate_expand G o (0 + b)
    rw [Finset.sum_eq_single o]
    · simp [gSeq]
    · intro x _ hxo
      simp [gSeq, hxo]
    · intro hno
      exact (hno ho).elim
  | succ a ih =>
    intro b
    have hsuppA : ∀ x, x ∉ suppSeq G o (a + b) → gSeq G o a x = 0 := fun x hx ↦
      gSeq_support G o a x fun hxa ↦
        hx (iterate_expand_mono G {o} (Nat.le_add_right a b) hxa)
    have hEq1 : a + 1 + b = (a + b) + 1 := by omega
    have hEq2 : a + (b + 1) = (a + b) + 1 := by omega
    have hstep := stepP_symm G hinf hconn (g := gSeq G o b) hsuppA
    have hsuppEq : suppSeq G o (a + 1 + b) = expand G (suppSeq G o (a + b)) := by
      rw [hEq1, suppSeq, Function.iterate_succ_apply']
      rfl
    have hsuppEq2 : suppSeq G o (a + (b + 1)) = expand G (suppSeq G o (a + b)) := by
      rw [hEq2, suppSeq, Function.iterate_succ_apply']
      rfl
    have hgA : gSeq G o (a + 1) = stepP G (gSeq G o a) := by
      rw [gSeq, Function.iterate_succ_apply']
      rfl
    have hgB : gSeq G o (b + 1) = stepP G (gSeq G o b) := by
      rw [gSeq, Function.iterate_succ_apply']
      rfl
    rw [hsuppEq, hgA, ← hstep, ← hgB, ← hsuppEq2, ih (b + 1)]
    congr 2
    omega

lemma fSeq_inner_eq (hinf : Infinite V) (hconn : G.Connected) (o : V) :
    ∀ a b : ℕ,
      ∑ x ∈ suppSeq G o (a + b), (G.degree x : ℝ) * fSeq G o a x * fSeq G o b x =
        fSeq G o (a + b) o := by
  intro a
  induction a with
  | zero =>
    intro b
    have ho : o ∈ suppSeq G o (0 + b) := mem_iterate_expand G o (0 + b)
    rw [Finset.sum_eq_single o]
    · simp only [fSeq, Function.iterate_zero, id_eq, ↓reduceIte, Nat.zero_add]
      rw [mul_inv_cancel₀ (degree_ne_zero_real G hinf hconn o), one_mul]
    · intro x _ hxo
      simp [fSeq, hxo]
    · intro hno
      exact (hno ho).elim
  | succ a ih =>
    intro b
    have hsuppA : ∀ x, x ∉ suppSeq G o (a + b) → fSeq G o a x = 0 := fun x hx ↦
      fSeq_support G o a x fun hxa ↦
        hx (iterate_expand_mono G {o} (Nat.le_add_right a b) hxa)
    have hEq1 : a + 1 + b = (a + b) + 1 := by omega
    have hEq2 : a + (b + 1) = (a + b) + 1 := by omega
    have hstep := stepQ_symm G hinf hconn (g := fSeq G o b) hsuppA
    have hsuppEq : suppSeq G o (a + 1 + b) = expand G (suppSeq G o (a + b)) := by
      rw [hEq1, suppSeq, Function.iterate_succ_apply']
      rfl
    have hsuppEq2 : suppSeq G o (a + (b + 1)) = expand G (suppSeq G o (a + b)) := by
      rw [hEq2, suppSeq, Function.iterate_succ_apply']
      rfl
    have hfA : fSeq G o (a + 1) = stepQ G (fSeq G o a) := by
      rw [fSeq, Function.iterate_succ_apply']
      rfl
    have hfB : fSeq G o (b + 1) = stepQ G (fSeq G o b) := by
      rw [fSeq, Function.iterate_succ_apply']
      rfl
    rw [hsuppEq, hfA, ← hstep, ← hfB, ← hsuppEq2, ih (b + 1)]
    congr 1
    omega

lemma gSeq_even_antitone (hinf : Infinite V) (hconn : G.Connected) (o : V) :
    Antitone (fun m : ℕ ↦ gSeq G o (2 * m) o) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hd : (0 : ℝ) < G.degree o := degree_pos_real G hinf hconn o
  have hnorm :
      ∀ k : ℕ,
        ∑ x ∈ suppSeq G o k, (G.degree x : ℝ) * (gSeq G o k x) ^ 2 =
          (G.degree o : ℝ) * gSeq G o (2 * k) o := by
    intro k
    have h1 := gSeq_inner_eq G hinf hconn o k k
    have hsub :
        ∑ x ∈ suppSeq G o (k + k), (G.degree x : ℝ) * gSeq G o k x * gSeq G o k x =
          ∑ x ∈ suppSeq G o k, (G.degree x : ℝ) * (gSeq G o k x) ^ 2 := by
      symm
      calc
        ∑ x ∈ suppSeq G o k, (G.degree x : ℝ) * (gSeq G o k x) ^ 2
            = ∑ x ∈ suppSeq G o k, (G.degree x : ℝ) * gSeq G o k x * gSeq G o k x :=
              Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ x ∈ suppSeq G o (k + k), (G.degree x : ℝ) * gSeq G o k x * gSeq G o k x := by
              refine Finset.sum_subset (iterate_expand_mono G {o} (Nat.le_add_right k k)) ?_
              intro x _ hx
              rw [gSeq_support G o k x hx]
              ring
    rw [← hsub, h1, two_mul]
  have hcontr := stepP_contraction G hinf hconn (gSeq_support G o m)
  have hstep :
      ∑ x ∈ suppSeq G o (m + 1), (G.degree x : ℝ) * (gSeq G o (m + 1) x) ^ 2 ≤
        ∑ x ∈ suppSeq G o m, (G.degree x : ℝ) * (gSeq G o m x) ^ 2 := by
    simpa only [suppSeq, gSeq, Function.iterate_succ_apply'] using hcontr
  rw [hnorm (m + 1), hnorm m] at hstep
  exact le_of_mul_le_mul_left hstep hd

lemma fSeq_norm_eq (hinf : Infinite V) (hconn : G.Connected) (o : V) (m : ℕ) :
    ∑ x ∈ suppSeq G o m, (G.degree x : ℝ) * (fSeq G o m x) ^ 2 = fSeq G o (2 * m) o := by
  have h1 := fSeq_inner_eq G hinf hconn o m m
  have hsub :
      ∑ x ∈ suppSeq G o (m + m), (G.degree x : ℝ) * fSeq G o m x * fSeq G o m x =
        ∑ x ∈ suppSeq G o m, (G.degree x : ℝ) * (fSeq G o m x) ^ 2 := by
    symm
    calc
      ∑ x ∈ suppSeq G o m, (G.degree x : ℝ) * (fSeq G o m x) ^ 2
          = ∑ x ∈ suppSeq G o m, (G.degree x : ℝ) * fSeq G o m x * fSeq G o m x :=
            Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x ∈ suppSeq G o (m + m), (G.degree x : ℝ) * fSeq G o m x * fSeq G o m x := by
            refine Finset.sum_subset (iterate_expand_mono G {o} (Nat.le_add_right m m)) ?_
            intro x _ hx
            rw [fSeq_support G o m x hx]
            ring
  rw [← hsub, h1, two_mul]

lemma returnProb_le_two_mul_lazy (hinf : Infinite V) (hconn : G.Connected) (o : V)
    {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_mo_267118.returnProb G o (2 * n) ≤ 2 * (G.degree o : ℝ) * fSeq G o (2 * n) o := by
  have hret : OMA.S_mo_267118.returnProb G o (2 * n) = gSeq G o (2 * n) o := by
    change walkProb G o (2 * n) o = gSeq G o (2 * n) o
    rw [walkProb_eq_iterate]
    rfl
  have hf_scale :
      fSeq G o (2 * n) o =
        ((G.degree o : ℝ))⁻¹ * (stepQ G)^[2 * n] (fun u ↦ if u = o then 1 else 0) o := by
    have hfun :
        (fun u ↦ if u = o then ((G.degree o : ℝ))⁻¹ else 0) =
          fun u ↦ ((G.degree o : ℝ))⁻¹ * (if u = o then (1 : ℝ) else 0) := by
      funext u
      split_ifs <;> ring
    unfold fSeq
    rw [hfun, stepQ_iterate_smul]
  have hd : (G.degree o : ℝ) ≠ 0 := degree_ne_zero_real G hinf hconn o
  rw [hret, hf_scale]
  have hcancel :
      2 * (G.degree o : ℝ) *
          (((G.degree o : ℝ))⁻¹ * (stepQ G)^[2 * n] (fun u ↦ if u = o then 1 else 0) o) =
        2 * (stepQ G)^[2 * n] (fun u ↦ if u = o then 1 else 0) o := by
    field_simp [hd]
  rw [hcancel, stepQ_iterate_eq_binom]
  have hant := gSeq_even_antitone G hinf hconn o
  have hterm :
      ∀ j ∈ Finset.range (2 * n + 1),
        ((2 * n).choose j : ℝ) * (1 + (-1 : ℝ) ^ j) * gSeq G o (2 * n) o ≤
          2 * (((2 * n).choose j : ℝ) * gSeq G o j o) := by
    intro j hj
    have hch : (0 : ℝ) ≤ ((2 * n).choose j : ℝ) := Nat.cast_nonneg _
    have hle : (1 + (-1 : ℝ) ^ j) * gSeq G o (2 * n) o ≤ 2 * gSeq G o j o := by
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hsign : (-1 : ℝ) ^ j = 1 := by
          rw [hk, ← two_mul, pow_mul]
          norm_num
        have hkn : k ≤ n := by
          have hjlt : j < 2 * n + 1 := Finset.mem_range.mp hj
          omega
        have hgk : gSeq G o (2 * n) o ≤ gSeq G o j o := by
          rw [hk, ← two_mul]
          exact hant hkn
        rw [hsign]
        linarith
      · have hsign : (-1 : ℝ) ^ j = -1 := by
          rw [hk, pow_succ, pow_mul]
          norm_num
        have hgnn : 0 ≤ gSeq G o j o := by
          have := walkProb_nonneg G o j o
          rwa [walkProb_eq_iterate] at this
        rw [hsign]
        linarith
    have := mul_le_mul_of_nonneg_left hle hch
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hL :
      ∑ j ∈ Finset.range (2 * n + 1),
          ((2 * n).choose j : ℝ) * (1 + (-1 : ℝ) ^ j) * gSeq G o (2 * n) o =
        (2 : ℝ) ^ (2 * n) * gSeq G o (2 * n) o := by
    rw [← Finset.sum_mul]
    congr 1
    have h1 :
        ∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ) = (2 : ℝ) ^ (2 * n) := by
      have := add_pow (1 : ℝ) (1 : ℝ) (2 * n)
      norm_num at this
      rw [← this]
    have h2 :
        ∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ) * (-1 : ℝ) ^ j = 0 := by
      have := add_pow (-1 : ℝ) (1 : ℝ) (2 * n)
      have hne : 2 * n ≠ 0 := by omega
      simp only [neg_add_cancel, zero_pow hne, one_pow, mul_one] at this
      rw [this]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      ∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ) * (1 + (-1 : ℝ) ^ j)
          = (∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ)) +
              ∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ) * (-1 : ℝ) ^ j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (2 : ℝ) ^ (2 * n) := by rw [h1, h2, add_zero]
  rw [hL, ← Finset.mul_sum] at hsum
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpow.le)
  have hsimpL : ((2 : ℝ) ^ (2 * n))⁻¹ * ((2 : ℝ) ^ (2 * n) * gSeq G o (2 * n) o) =
      gSeq G o (2 * n) o := by
    field_simp [ne_of_gt hpow]
  have hsimpR :
      ((2 : ℝ) ^ (2 * n))⁻¹ *
          (2 * ∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ) * gSeq G o j o) =
        2 * (((2 : ℝ) ^ (2 * n))⁻¹ *
          ∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ) * gSeq G o j o) := by
    ring
  rw [hsimpL, hsimpR] at hmul
  exact hmul

end WalkProb

section PathNash

variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite]

lemma sum_toFinset_of_nodup {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) (f : α → ℝ) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1), List.map_cons, List.sum_cons,
      ih h.2]

omit [G.LocallyFinite] in
lemma walk_sum_darts_sq_sub {u v : V} (p : G.Walk u v) (f : V → ℝ) :
    (p.darts.map fun d ↦ (f d.fst - f d.snd) * (f d.fst + f d.snd)).sum =
      f u ^ 2 - f v ^ 2 := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma walk_sum_darts_diff_sq_le {u v : V} (p : G.Walk u v) (hnd : p.support.Nodup) (f : V → ℝ) :
    (p.darts.map fun d ↦ (f d.fst - f d.snd) ^ 2).sum ≤
      ∑ x ∈ p.support.toFinset, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil]
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _
  | @cons a b c h q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons,
      SimpleGraph.Walk.support_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1)]
    have hsingle :
        (f a - f b) ^ 2 ≤ ∑ y ∈ G.neighborFinset a, (f a - f y) ^ 2 :=
      Finset.single_le_sum (f := fun y ↦ (f a - f y) ^ 2)
        (fun y _ ↦ sq_nonneg _) ((G.mem_neighborFinset a b).mpr h)
    linarith [ih hnd.2]

omit [G.LocallyFinite] in
lemma walk_sum_darts_add_sq_le {u v : V} (p : G.Walk u v) (hnd : p.support.Nodup) (f : V → ℝ) :
    (p.darts.map fun d ↦ (f d.fst + f d.snd) ^ 2).sum + 2 * f u ^ 2 ≤
      4 * ∑ x ∈ p.support.toFinset, f x ^ 2 := by
  induction p with
  | @nil a =>
    simp only [SimpleGraph.Walk.darts_nil, List.map_nil, List.sum_nil,
      SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.sum_insert, Finset.notMem_empty, not_false_eq_true, Finset.sum_empty, add_zero]
    nlinarith [sq_nonneg (f a)]
  | @cons a b c h q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons,
      SimpleGraph.Walk.support_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1)]
    have hsq : (f a + f b) ^ 2 ≤ 2 * f a ^ 2 + 2 * f b ^ 2 := by
      nlinarith [sq_nonneg (f a - f b)]
    linarith [ih hnd.2]

lemma nash_step (hinf : Infinite V) (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty)
    {f : V → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_supp : ∀ x, x ∉ S → f x = 0)
    (hf_mass : ∑ x ∈ S, (G.degree x : ℝ) * f x = 1) :
    let u := ∑ x ∈ S, (G.degree x : ℝ) * (f x) ^ 2
    let u' := ∑ x ∈ expand G S, (G.degree x : ℝ) * (stepQ G f x) ^ 2
    0 < u ∧ u ^ 3 / 16 ≤ u - u' := by
  intro u u'
  have hu_pos : 0 < u := by
    by_contra hle
    have hle' : u ≤ 0 := not_lt.mp hle
    have hzero : ∀ x ∈ S, (G.degree x : ℝ) * (f x) ^ 2 = 0 := by
      have hge : 0 ≤ u :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      have heq : u = 0 := le_antisymm hle' hge
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).mp heq
    have hmass0 : ∑ x ∈ S, (G.degree x : ℝ) * f x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hdx : (G.degree x : ℝ) ≠ 0 := degree_ne_zero_real G hinf hconn x
      have hfx2 : (f x) ^ 2 = 0 := (mul_eq_zero.mp (hzero x hx)).resolve_left hdx
      have hfx : f x = 0 := sq_eq_zero_iff.mp hfx2
      rw [hfx, mul_zero]
    linarith
  refine ⟨hu_pos, ?_⟩
  obtain ⟨v₀, hv₀S, hv₀max⟩ := S.exists_max_image f hS
  have hu_le_M : u ≤ f v₀ := by
    calc
      u = ∑ x ∈ S, (G.degree x : ℝ) * f x * f x :=
          Finset.sum_congr rfl fun x _ ↦ by ring
      _ ≤ ∑ x ∈ S, (G.degree x : ℝ) * f x * f v₀ := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          exact mul_le_mul_of_nonneg_left (hv₀max x hx)
            (mul_nonneg (Nat.cast_nonneg _) (hf_nn x))
      _ = (∑ x ∈ S, (G.degree x : ℝ) * f x) * f v₀ := (Finset.sum_mul _ _ _).symm
      _ = f v₀ := by rw [hf_mass, one_mul]
  obtain ⟨w, hwS⟩ := Infinite.exists_notMem_finset S
  have hfw : f w = 0 := hf_supp w hwS
  obtain ⟨walk⟩ := hconn v₀ w
  let p : G.Walk v₀ w := walk.toPath.1
  have hnd : p.support.Nodup := walk.toPath.2.support_nodup
  have hd_nd : p.darts.Nodup := SimpleGraph.Walk.darts_nodup_of_support_nodup hnd
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq p.darts.toFinset
    (fun d ↦ f d.fst - f d.snd) (fun d ↦ f d.fst + f d.snd)
  rw [sum_toFinset_of_nodup hd_nd, sum_toFinset_of_nodup hd_nd, sum_toFinset_of_nodup hd_nd,
    walk_sum_darts_sq_sub G p f, hfw] at hcs
  have hdiff_le :
      (p.darts.map fun d ↦ (f d.fst - f d.snd) ^ 2).sum ≤
        ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
    have h1 := walk_sum_darts_diff_sq_le G p hnd f
    have h2 :
        ∑ x ∈ p.support.toFinset, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 ≤
          ∑ x ∈ expand G S ∪ p.support.toFinset, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun x _ _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _
    have h3 :
        ∑ x ∈ expand G S ∪ p.support.toFinset, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 =
          ∑ x ∈ expand G S, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
      symm
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro x _ hx
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hxS : x ∉ S := fun hxS ↦ hx (subset_expand G S hxS)
      have hyS : y ∉ S := fun hyS ↦
        hx (adj_mem_expand G hyS ((G.mem_neighborFinset x y).mp hy).symm)
      rw [hf_supp x hxS, hf_supp y hyS]
      ring
    linarith
  have hadd_le : (p.darts.map fun d ↦ (f d.fst + f d.snd) ^ 2).sum ≤ 4 * u := by
    have h1 := walk_sum_darts_add_sq_le G p hnd f
    have h2 :
        ∑ x ∈ p.support.toFinset, f x ^ 2 ≤
          ∑ x ∈ p.support.toFinset, (G.degree x : ℝ) * f x ^ 2 := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      nlinarith [degree_ge_one_real G hinf hconn x, sq_nonneg (f x)]
    have h3 :
        ∑ x ∈ p.support.toFinset, (G.degree x : ℝ) * f x ^ 2 ≤
          ∑ x ∈ S ∪ p.support.toFinset, (G.degree x : ℝ) * f x ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun x _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have h4 :
        ∑ x ∈ S ∪ p.support.toFinset, (G.degree x : ℝ) * f x ^ 2 = u := by
      symm
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro x _ hx
      rw [hf_supp x hx]
      ring
    nlinarith [sq_nonneg (f v₀)]
  have hdrop := stepQ_energy_drop G hinf hconn hf_supp
  have hE_le :
      (p.darts.map fun d ↦ (f d.fst - f d.snd) ^ 2).sum ≤ 4 * (u - u') := by
    linarith
  have hE_nn : 0 ≤ (p.darts.map fun d ↦ (f d.fst - f d.snd) ^ 2).sum :=
    List.sum_nonneg (by simp [sq_nonneg])
  have hadd_nn : 0 ≤ (p.darts.map fun d ↦ (f d.fst + f d.snd) ^ 2).sum :=
    List.sum_nonneg (by simp [sq_nonneg])
  have hprod :
      (f v₀ ^ 2 - 0 ^ 2) ^ 2 ≤ 4 * (u - u') * (4 * u) :=
    hcs.trans (mul_le_mul hE_le hadd_le hadd_nn (by linarith))
  have hu4 : u ^ 4 ≤ (f v₀ ^ 2 - 0 ^ 2) ^ 2 := by
    have hsq : u ^ 2 ≤ f v₀ ^ 2 := by nlinarith
    nlinarith
  have hfin : u ^ 4 ≤ 16 * u * (u - u') := by linarith
  have hdiv : u ^ 3 ≤ 16 * (u - u') := by nlinarith
  linarith

end PathNash

section DecayBound

variable {V : Type} (G : SimpleGraph V) [G.LocallyFinite]

lemma inv_sq_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hdiff : a ^ 3 / 16 ≤ a - b) :
    (a ^ 2)⁻¹ + 1 / 16 ≤ (b ^ 2)⁻¹ := by
  have hba : b ≤ a := by nlinarith [pow_pos ha 3]
  have hab : 0 < a ^ 2 * b ^ 2 := by positivity
  have hpoly : a ^ 2 * b ^ 2 ≤ 16 * (a ^ 2 - b ^ 2) := by
    have h1 : a ^ 4 ≤ 16 * (a - b) * a := by nlinarith
    have hsq : b ^ 2 ≤ a ^ 2 := by nlinarith
    have h2 : a ^ 2 * b ^ 2 ≤ a ^ 4 := by nlinarith [sq_nonneg a]
    have h3 : 16 * (a - b) * a ≤ 16 * (a - b) * (a + b) := by nlinarith
    nlinarith
  have hfrac : (1 : ℝ) / 16 ≤ (a ^ 2 - b ^ 2) / (a ^ 2 * b ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hab]
    linarith
  have hrew : (b ^ 2)⁻¹ - (a ^ 2)⁻¹ = (a ^ 2 - b ^ 2) / (a ^ 2 * b ^ 2) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
  linarith

lemma lazy_decay_bound (hinf : Infinite V) (hconn : G.Connected) (o : V) :
    ∀ n : ℕ, 0 < fSeq G o (2 * n) o ∧ (n : ℝ) / 16 ≤ ((fSeq G o (2 * n) o) ^ 2)⁻¹ := by
  intro n
  induction n with
  | zero =>
    have h0 := nash_step G hinf hconn (S := suppSeq G o 0) ⟨o, mem_iterate_expand G o 0⟩
      (fSeq_nonneg G o 0) (fSeq_support G o 0) (fSeq_mass G hinf hconn o 0)
    rw [fSeq_norm_eq G hinf hconn o 0] at h0
    refine ⟨h0.1, ?_⟩
    simp only [Nat.cast_zero, zero_div]
    exact inv_nonneg.mpr (sq_nonneg _)
  | succ n ih =>
    have hstep := nash_step G hinf hconn (S := suppSeq G o n) ⟨o, mem_iterate_expand G o n⟩
      (fSeq_nonneg G o n) (fSeq_support G o n) (fSeq_mass G hinf hconn o n)
    have hnext := nash_step G hinf hconn (S := suppSeq G o (n + 1))
      ⟨o, mem_iterate_expand G o (n + 1)⟩
      (fSeq_nonneg G o (n + 1)) (fSeq_support G o (n + 1)) (fSeq_mass G hinf hconn o (n + 1))
    have hu : ∑ x ∈ suppSeq G o n, (G.degree x : ℝ) * (fSeq G o n x) ^ 2 =
        fSeq G o (2 * n) o := fSeq_norm_eq G hinf hconn o n
    have hu' :
        ∑ x ∈ expand G (suppSeq G o n), (G.degree x : ℝ) * (stepQ G (fSeq G o n) x) ^ 2 =
          fSeq G o (2 * (n + 1)) o := by
      simpa only [suppSeq, fSeq, Function.iterate_succ_apply'] using
        fSeq_norm_eq G hinf hconn o (n + 1)
    rw [hu, hu'] at hstep
    rw [fSeq_norm_eq G hinf hconn o (n + 1)] at hnext
    refine ⟨hnext.1, ?_⟩
    have hinv := inv_sq_step hstep.1 hnext.1 hstep.2
    push_cast
    linarith

lemma returnProb_even_le (hinf : Infinite V) (hconn : G.Connected) (o : V)
    {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_mo_267118.returnProb G o (2 * n) ≤
      8 * (G.degree o : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hdec := lazy_decay_bound G hinf hconn o n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : 0 < fSeq G o (2 * n) o := hdec.1
  have hsq : (fSeq G o (2 * n) o) ^ 2 ≤ 16 / (n : ℝ) := by
    have h1 : (n : ℝ) / 16 ≤ 1 / (fSeq G o (2 * n) o) ^ 2 := by
      simpa [one_div] using hdec.2
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (pow_pos hpos 2)] at h1
    rw [le_div_iff₀ hn_pos]
    linarith
  have hrpow_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = ((n : ℝ))⁻¹ := by
    rw [sq, ← Real.rpow_add hn_pos]
    norm_num
    exact Real.rpow_neg_one (n : ℝ)
  have hf_le : fSeq G o (2 * n) o ≤ 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hbound_sq : (fSeq G o (2 * n) o) ^ 2 ≤ (4 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [mul_pow, hrpow_sq]
      linarith [show (16 : ℝ) / (n : ℝ) = 4 ^ 2 * ((n : ℝ))⁻¹ by ring]
    have hnonneg : 0 ≤ 4 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  have hret := returnProb_le_two_mul_lazy G hinf hconn o hn
  have hd_nn : (0 : ℝ) ≤ G.degree o := Nat.cast_nonneg _
  nlinarith

lemma not_tendsto_one_of_le_rpow {a : ℕ → ℝ} {C c : ℝ} (hc : 0 < c)
    (h0 : ∀ n, 0 ≤ a n)
    (hle : ∀ n, 1 ≤ n → a n ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    ¬ Tendsto (fun n : ℕ ↦ a n / (c * (n : ℝ) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 1) := by
  intro ht
  have hzero : Tendsto (fun n : ℕ ↦ a n / (c * (n : ℝ) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (C / c) * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop
      simpa [mul_zero] using h1.const_mul (C / c)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact div_nonneg (h0 n) (mul_nonneg hc.le (Real.rpow_nonneg hn_pos.le _))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hpow_pos : 0 < (n : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      have hsplit :
          (n : ℝ) ^ (-(1 / 2 : ℝ)) =
            (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      have hbound := hle n hn
      rw [hsplit] at hbound
      calc
        a n / (c * (n : ℝ) ^ (-(1 / 4 : ℝ)))
            ≤ (C * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)))) /
                (c * (n : ℝ) ^ (-(1 / 4 : ℝ))) :=
              div_le_div_of_nonneg_right hbound (mul_nonneg hc.le hpow_pos.le)
        _ = (C / c) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
              field_simp [ne_of_gt hc, ne_of_gt hpow_pos]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique ht hzero
  norm_num at h10

end DecayBound

end MO267118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267118.main) := by
  intro hmain
  obtain ⟨V, G, hlf, o, hinf, hconn, c, hc, ht⟩ :=
    hmain (1 / 4) (by norm_num) (by norm_num)
  have h0 : ∀ n : ℕ, 0 ≤ OMA.S_mo_267118.returnProb G o (2 * n) := fun n ↦
    MO267118.walkProb_nonneg G o (2 * n) o
  have hle :
      ∀ n : ℕ, 1 ≤ n →
        OMA.S_mo_267118.returnProb G o (2 * n) ≤
          (8 * (G.degree o : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    fun n hn ↦ MO267118.returnProb_even_le G hinf hconn o hn
  by_cases hb : G.IsBipartite
  · simp only [hb, ↓reduceIte] at ht
    exact MO267118.not_tendsto_one_of_le_rpow hc h0 hle ht
  · simp only [hb, ↓reduceIte] at ht
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have ht2 := ht.comp h2
    have hc' : 0 < c * (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
      mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
    have ht2' :
        Filter.Tendsto
          (fun n : ℕ ↦
            OMA.S_mo_267118.returnProb G o (2 * n) /
              ((c * (2 : ℝ) ^ (-(1 / 4 : ℝ))) * (n : ℝ) ^ (-(1 / 4 : ℝ))))
          Filter.atTop (nhds 1) := by
      refine ht2.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n), mul_assoc]
    exact MO267118.not_tendsto_one_of_le_rpow hc' h0 hle ht2'
