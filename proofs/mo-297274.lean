import OMAStatements.S_mo_297274
import Mathlib

open Filter Topology Real

theorem mo297274_bounds (L T : ℝ) (hL : 0 ≤ L) (hT : |T| = 2 * cosh (L / 2)) :
    L ≤ 2 * log (|T| + 2) ∧ 2 * log (|T| + 2) ≤ L + 2 * log 4 := by
  rw [hT, cosh_eq]
  have h1 : 0 < exp (L / 2) := exp_pos _
  have h2 : 0 < exp (-(L / 2)) := exp_pos _
  have h3 : exp (-(L / 2)) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have h4 : 1 ≤ exp (L / 2) := by rw [one_le_exp_iff]; linarith
  have hpos : 0 < 2 * ((exp (L / 2) + exp (-(L / 2))) / 2) + 2 := by positivity
  constructor
  · have : exp (L / 2) ≤ 2 * ((exp (L / 2) + exp (-(L / 2))) / 2) + 2 := by linarith
    have := log_le_log h1 this
    rw [log_exp] at this
    linarith
  · have : 2 * ((exp (L / 2) + exp (-(L / 2))) / 2) + 2 ≤ 4 * exp (L / 2) := by linarith
    have := log_le_log hpos this
    rw [log_mul (by norm_num) h1.ne', log_exp] at this
    linarith

theorem mo297274_r {A I : Type*} (p : Filter A) (L X : A → I → ℝ) (F : Finset I) (r : A → ℝ)
    (hr : ∀ s, 0 < r s) (hL0 : ∀ s i, 0 ≤ L s i) (hLX : ∀ s i, L s i ≤ X s i)
    (hsum : Tendsto (fun s => ∑ i ∈ F, L s i) p atTop) (v : I → ℝ)
    (hX : ∀ i, Tendsto (fun s => X s i / r s) p (𝓝 (v i))) : Tendsto r p atTop := by
  have hS : Tendsto (fun s => ∑ i ∈ F, X s i / r s) p (𝓝 (∑ i ∈ F, v i)) :=
    tendsto_finsetSum _ fun i _ => hX i
  set V := ∑ i ∈ F, v i
  rcases p.eq_or_neBot with hp | hp
  · subst hp; exact tendsto_bot
  have hV : 0 ≤ V := by
    apply ge_of_tendsto hS
    exact Eventually.of_forall fun s => Finset.sum_nonneg fun i _ =>
      div_nonneg ((hL0 s i).trans (hLX s i)) (hr s).le
  have hev : ∀ᶠ s in p, ∑ i ∈ F, X s i / r s < V + 1 :=
    hS.eventually (gt_mem_nhds (by linarith))
  have hlow : Tendsto (fun s => (∑ i ∈ F, L s i) / (V + 1)) p atTop :=
    hsum.atTop_div_const (by linarith)
  apply tendsto_atTop_mono' p _ hlow
  filter_upwards [hev] with s hs
  rw [← Finset.sum_div] at hs
  rw [div_le_iff₀ (by linarith)]
  have h1 : ∑ i ∈ F, L s i ≤ ∑ i ∈ F, X s i := Finset.sum_le_sum fun i _ => hLX s i
  have h2 := (div_lt_iff₀ (hr s)).mp hs
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_297274.main := by
  intro A I p L T F hL0 hT hsum r hr v _
  set G : A → I → ℝ := fun s i => 2 * log (|T s i| + 2) with hG
  have hb : ∀ s i, L s i ≤ G s i ∧ G s i ≤ L s i + 2 * log 4 :=
    fun s i => mo297274_bounds _ _ (hL0 s i) (hT s i)
  have hdiff : Tendsto r p atTop → ∀ i, Tendsto (fun s => (G s i - L s i) / r s) p (𝓝 0) := by
    intro hrt i
    have hK : Tendsto (fun s => 2 * log 4 / r s) p (𝓝 0) := tendsto_const_nhds.div_atTop hrt
    apply squeeze_zero (fun s => div_nonneg (by linarith [(hb s i).1]) (hr s).le) _ hK
    intro s
    apply div_le_div_of_nonneg_right _ (hr s).le
    linarith [(hb s i).2]
  constructor
  · intro h i
    have hrt := mo297274_r p L L F r hr hL0 (fun _ _ => le_rfl) hsum v h
    have := (h i).add (hdiff hrt i)
    rw [add_zero] at this
    refine this.congr fun s => ?_
    simp only [hG]
    rw [← add_div]; ring_nf
  · intro h i
    have hrt := mo297274_r p L G F r hr hL0 (fun s i => (hb s i).1) hsum v h
    have := (h i).sub (hdiff hrt i)
    rw [sub_zero] at this
    refine this.congr fun s => ?_
    simp only [hG]
    rw [← sub_div]; ring_nf
