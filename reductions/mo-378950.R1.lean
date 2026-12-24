import OMAStatements.S_mo_378950

/- Credit: @bigdegenenergy. -/

open Filter
open scoped Topology BigOperators

namespace OMA.R_mo_378950_R1

open OMA.S_mo_378950 (HasCompleteMinor hadwiger expected scale)

/-- The uniform vertex bound is sharp. -/
def H1 : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)), hadwiger G ≤ n) ∧
    ∀ n : ℕ, hadwiger (⊤ : SimpleGraph (Fin n)) = n

/-- At each fixed relative tolerance, the uniform exceptional fraction is
little-oh of the reciprocal square root of the logarithm. -/
def H2 : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ =>
      letI := Fintype.ofFinite (SimpleGraph (Fin n))
      let r := Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))
      let a := (n : ℝ) / r
      (r + 1) * ((∑ G : SimpleGraph (Fin n),
        if ε < |(hadwiger G : ℝ) / a - 1| then (1 : ℝ) else 0) /
          (Fintype.card (SimpleGraph (Fin n)) : ℝ))) atTop (𝓝 0)

/-- The elementary comparison between the real scale, the integer scale,
and the linear scale. -/
def H3 : Prop :=
  let a := fun n : ℕ => (n : ℝ) / Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))
  Monotone scale ∧ Tendsto (fun n : ℕ => (scale n : ℝ) / a n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 0)

lemma minor_le {n k : ℕ} {G : SimpleGraph (Fin n)}
    (h : HasCompleteMinor G k) : k ≤ n := by
  classical
  obtain ⟨bags, hc, hd⟩ := h
  have hh (i : Fin k) : ∃ v, v ∈ bags i := by
    obtain ⟨⟨v, hv⟩⟩ := (hc i).nonempty
    exact ⟨v, hv⟩
  choose v hv using hh
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    exact (Finset.disjoint_left.mp (hd i j hne).1) (hv i) (hij ▸ hv j)
  simpa using Fintype.card_le_of_injective v hinj

lemma sharp_vertex_bound : H1 := by
  classical
  have upper (n : ℕ) (G : SimpleGraph (Fin n)) : hadwiger G ≤ n := by
    unfold hadwiger
    apply csSup_le
    · exact ⟨0, ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
    · exact fun _ hm => minor_le hm
  refine ⟨upper, fun n => le_antisymm (upper n _) ?_⟩
  unfold hadwiger
  apply le_csSup (show BddAbove {k | HasCompleteMinor (⊤ : SimpleGraph (Fin n)) k} from
    ⟨n, fun _ hm => minor_le hm⟩)
  change HasCompleteMinor (⊤ : SimpleGraph (Fin n)) n
  refine ⟨fun i => {i}, ?_, ?_⟩
  · intro i
    haveI : Nonempty {v : Fin n // v ∈ (({i} : Finset (Fin n)) : Set (Fin n))} :=
      ⟨⟨i, by simp⟩⟩
    haveI : Subsingleton {v : Fin n // v ∈ (({i} : Finset (Fin n)) : Set (Fin n))} :=
      ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.property).trans
        (Finset.mem_singleton.mp y.property).symm)⟩
    exact SimpleGraph.Connected.of_subsingleton
  · intro i j hij
    refine ⟨?_, i, by simp, j, by simp, ?_⟩
    · simpa using hij
    · exact hij

/-- A bound on the error of a finite uniform average using the fraction
outside a fixed tolerance and a worst-case bound. -/
private lemma avg_error {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℝ) (r ε : ℝ) (hε : 0 ≤ ε)
    (hx0 : ∀ i, 0 ≤ X i) (hxr : ∀ i, X i ≤ r) :
    |(∑ i, X i) / (Fintype.card ι : ℝ) - 1| ≤
      ε + (r + 1) * ((∑ i, if ε < |X i - 1| then (1 : ℝ) else 0) /
        (Fintype.card ι : ℝ)) := by
  classical
  let c : ℝ := Fintype.card ι
  have hc : 0 < c := by dsimp [c]; exact_mod_cast Fintype.card_pos
  let b : ι → ℝ := fun i => if ε < |X i - 1| then 1 else 0
  change |(∑ i, X i) / c - 1| ≤ ε + (r + 1) * ((∑ i, b i) / c)
  have hp (i : ι) : |X i - 1| ≤ ε + (r + 1) * b i := by
    by_cases hi : ε < |X i - 1|
    · have hr := hxr i
      have hz := hx0 i
      rw [show b i = 1 by simp [b, hi], mul_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa [b, hi] using le_of_not_gt hi
  have hconst (x : ℝ) : (∑ _ : ι, x) = c * x := by simp [c, nsmul_eq_mul]
  calc
    |(∑ i, X i) / c - 1| = |∑ i, (X i - 1)| / c := by
      have hsub : (∑ i, X i) / c - 1 = ((∑ i, X i) - c) / c := by
        rw [sub_div, div_self hc.ne']
      rw [hsub, Finset.sum_sub_distrib, hconst, mul_one, abs_div, abs_of_pos hc]
    _ ≤ (∑ i, |X i - 1|) / c :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc.le
    _ ≤ (∑ i, (ε + (r + 1) * b i)) / c :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hp i) hc.le
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hconst, add_div]
      field_simp

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_378950.main := by
  classical
  intro h₁ h₂ h₃
  let r := fun n : ℕ => Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))
  let a := fun n : ℕ => (n : ℝ) / r n
  have hr (n : ℕ) : 0 < r n := by
    apply Real.sqrt_pos_of_pos
    exact Real.logb_pos (by norm_num : (1 : ℝ) < 2)
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) (le_max_left _ _))
  have ha (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
    apply div_pos _ (hr n)
    exact_mod_cast (show 0 < n by omega)
  have ht : Tendsto (fun n : ℕ => expected n / a n) atTop (𝓝 1) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hb := h₂ (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb (ε / 2) (by positivity)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn₁ : 1 ≤ n := (le_max_right N 1).trans hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    letI := Fintype.ofFinite (SimpleGraph (Fin n))
    let X := fun G : SimpleGraph (Fin n) => (hadwiger G : ℝ) / a n
    let c : ℝ := Fintype.card (SimpleGraph (Fin n))
    let err := (r n + 1) * ((∑ G, if ε / 2 < |X G - 1| then (1 : ℝ) else 0) / c)
    have he : err < ε / 2 := by
      have hh := hN n hnN
      rw [Real.dist_eq, sub_zero] at hh
      exact (le_abs_self err).trans_lt hh
    have hmax (G : SimpleGraph (Fin n)) : X G ≤ r n := by
      have hG : (hadwiger G : ℝ) ≤ n := by exact_mod_cast h₁.1 n G
      apply (div_le_iff₀ (ha n hn₁)).2
      have hid : r n * a n = (n : ℝ) := by
        dsimp [a]
        field_simp [(hr n).ne']
      rwa [hid]
    have hav := avg_error X (r n) (ε / 2) (by positivity)
      (fun G => div_nonneg (Nat.cast_nonneg _) (ha n hn₁).le) hmax
    have hav_eq : (∑ G, X G) / c = expected n / a n := by
      dsimp [X, c, expected]
      rw [← Finset.sum_div, div_right_comm]
    rw [Real.dist_eq, ← hav_eq]
    exact hav.trans_lt (by dsimp [err] at he; linarith)
  have hm : Monotone scale := h₃.1
  have hs : Tendsto (fun n : ℕ => (scale n : ℝ) / a n) atTop (𝓝 1) := h₃.2.1
  have hl : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 0) := h₃.2.2
  have hpos : ∀ᶠ n : ℕ in atTop, a n ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn => (ha n hn).ne'
  refine ⟨?_, hm, ?_⟩
  · have h := ht.mul hl
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hpos] with n hn
    exact div_mul_div_cancel₀ hn
  · have h := ht.div hs one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hpos] with n hn
    dsimp
    rw [div_div_div_cancel_right₀ hn]

end OMA.R_mo_378950_R1
