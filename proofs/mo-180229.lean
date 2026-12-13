import OMAStatements.S_mo_180229
import Mathlib

/-! Construct the operator using ultrafilter limits and bound each coordinate. -/
open Filter in
open Set in
open Function in
open scoped Topology ENNReal in
open OMA.S_mo_180229 in
theorem OMA.solution : type_of% @OMA.S_mo_180229.main := by
  intro 𝕜 _
  let a := ℕ → ℕ
  have b : Uncountable a := by
    constructor
    intro h
    obtain ⟨f, hf⟩ := exists_surjective_nat a
    obtain ⟨n, hn⟩ := hf (fun n => f n n + 1)
    have hc := congrFun hn n
    omega
  let d (i : a) (n k : ℕ) : ℕ := i (Nat.pair n k)
  have e : Surjective d := by
    intro f
    refine ⟨fun i => f (Nat.unpair i).1 (Nat.unpair i).2, ?_⟩
    funext n k
    simp [d, Nat.unpair_pair]
  let l
      (x : B a 𝕜) (f : ℕ → a) : 𝕜 :=
    limUnder (Filter.hyperfilter ℕ : Filter ℕ) (fun n => x (f n))
  have m
      (x : B a 𝕜) (f : ℕ → a) :
      Tendsto (fun n => x (f n)) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (l x f)) ∧
        ‖l x f‖ ≤ ‖x‖ := by
    let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
    let g : ℕ → 𝕜 := fun n => x (f n)
    let K := Metric.closedBall (0 : 𝕜) ‖x‖
    have hK : IsCompact K := isCompact_closedBall _ _
    have hU : K ∈ U.map g := by
      change g ⁻¹' K ∈ (U : Filter ℕ)
      apply Filter.Eventually.of_forall
      intro n
      simpa only [g, K, Metric.mem_closedBall, dist_zero_right] using
        lp.norm_apply_le_norm (p := ∞) ENNReal.top_ne_zero x (f n)
    obtain ⟨y, hy, hlim⟩ := hK.ultrafilter_le_nhds' (U.map g) hU
    change Tendsto g (U : Filter ℕ) (𝓝 y) at hlim
    have he : l x f = y := hlim.limUnder_eq
    rw [he]
    exact ⟨hlim, by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hy⟩
  let o
      (x : B a 𝕜) (i : a) : 𝕜 := by
    classical
    exact if Injective (d i) then l x (d i) else 0
  have q
      (x : B a 𝕜) (i : a) : ‖o x i‖ ≤ ‖x‖ := by
    classical
    unfold o
    split_ifs
    · exact (m x _).2
    · exact norm_zero.trans_le (norm_nonneg x)
  let r :
      B a 𝕜 →L[𝕜] B a 𝕜 := by
    classical
    let T : B a 𝕜 →ₗ[𝕜] B a 𝕜 :=
      { toFun := fun x => ⟨o x, memℓp_infty ⟨‖x‖, by
          rintro _ ⟨i, rfl⟩
          exact q x i⟩⟩
        map_add' := by
          intro x y
          apply lp.ext
          funext i
          change o (x+y) i = o x i + o y i
          unfold o
          split_ifs with hi
          · exact tendsto_nhds_unique (m (x+y) (d i)).1
              ((m x (d i)).1.add (m y (d i)).1)
          · simp
        map_smul' := by
          intro c x
          apply lp.ext
          funext i
          change o (c • x) i = c • o x i
          unfold o
          split_ifs with hi
          · exact tendsto_nhds_unique (m (c • x) (d i)).1
              (tendsto_const_nhds.smul (m x (d i)).1)
          · simp }
    apply T.mkContinuous 1
    intro x
    rw [one_mul]
    apply lp.norm_le_of_forall_le (norm_nonneg x)
    exact q x
  have s (x : B a 𝕜) (i : a) :
      r x i = o x i := rfl

  classical
  refine ⟨a, b, r, ?_, ?_⟩
  · intro x hx
    apply lp.ext
    funext i
    change r x i = 0
    rw [s]
    unfold o
    split_ifs with hi
    · have H := hx.comp
        (hi.tendsto_cofinite.mono_left (Filter.hyperfilter_le_cofinite (α := ℕ)))
      exact H.limUnder_eq
    · rfl
  · rintro ⟨M, hM, hzero⟩
    have hInf : M.Infinite := fun hf => hM hf.countable
    let g : ℕ ↪ M := hInf.natEmbedding M
    let f : ℕ → a := fun n => (g n).val
    have hfi : Injective f := Subtype.val_injective.comp g.injective
    obtain ⟨i, hi⟩ := e f
    have hdec : Injective (d i) := hi.symm ▸ hfi
    let F : a → 𝕜 := fun j => if j ∈ M then 1 else 0
    let x : B a 𝕜 := ⟨F, memℓp_infty ⟨1, by
      rintro _ ⟨j, rfl⟩
      simp only [F]
      split_ifs <;> simp⟩⟩
    have hx : ∀ j ∉ M, x j = 0 := fun j hj => by
      change F j = 0
      simp [F, hj]
    have hread : l x f = 1 := by
      have hc : (fun n => x (f n)) = fun _ => (1 : 𝕜) := by
        funext n
        change F (f n) = 1
        exact if_pos (g n).property
      simpa only [l,hc] using
        (tendsto_const_nhds (x := (1 : 𝕜))
          (f := (Filter.hyperfilter ℕ : Filter ℕ))).limUnder_eq
    have hval : r x i = 1 := by
      rw [s]
      unfold o; rw [if_pos hdec, hi, hread]
    have hz : r x i = 0 := by
      rw [hzero x hx]
      rfl
    exact one_ne_zero (hval.symm.trans hz)
