import OMAStatements.S_mo_180229
open Filter Function OMA.S_mo_180229
theorem OMA.solution : type_of% @OMA.S_mo_180229.main := by
  classical
  intro 𝕜 _
  let a := ℕ → Bool
  let U : Filter ℕ := hyperfilter ℕ
  let d (i : a) (n k : ℕ) := i (n.pair k)
  let l (x : B a 𝕜) f := limUnder U (x ∘ f)
  have m (x : B a 𝕜) f : Tendsto (x ∘ f) U (nhds (l x f)) ∧ ‖l x f‖ ≤ ‖x‖ := by
    have ⟨y, hy, hl⟩ := (isCompact_closedBall (0 : 𝕜) ‖x‖).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map (x ∘ f)) (mem_map.2 <| Eventually.of_forall fun n => by
        simpa using lp.norm_apply_le_norm (p := ⊤) (by simp) x (f n))
    have he : l x f = y := Tendsto.limUnder_eq hl
    exact ⟨he ▸ hl, by rwa [he, ← dist_zero_right]⟩
  let o (x : B a 𝕜) i := if Injective (d i) then l x (d i) else 0
  have q x i : ‖o x i‖ ≤ ‖x‖ := by
    dsimp [o]; split_ifs
    · exact (m x _).2
    · simp
  refine ⟨a, ⟨fun _ => let ⟨f, hf⟩ := exists_surjective_nat a
      let ⟨n, hn⟩ := hf fun k => !(f k k); by simpa using congrFun hn n⟩,
    LinearMap.mkContinuous
      { toFun := fun x => ⟨o x, memℓp_infty ⟨‖x‖, by rintro _ ⟨i, rfl⟩; exact q x i⟩⟩
        map_add' := fun x y => by
          ext i; change o (x + y) i = o x i + o y i
          dsimp [o]; split_ifs
          · exact tendsto_nhds_unique (m (x + y) _).1 ((m x _).1.add (m y _).1)
          · simp
        map_smul' := fun c x => by
          ext i; change o (c • x) i = c • o x i
          dsimp [o]; split_ifs
          · exact tendsto_nhds_unique (m (c • x) _).1 ((m x _).1.const_smul c)
          · simp }
      1 fun x => by simpa using lp.norm_le_of_forall_le (norm_nonneg x) (q x), ?_, ?_⟩
  · intro x hx; ext i; change o x i = 0; dsimp [o]; split_ifs with hi
    · exact (hx.comp (hi.tendsto_cofinite.mono_left hyperfilter_le_cofinite)).limUnder_eq
    · rfl
  · rintro ⟨M, hM, hz⟩
    let g := Set.Infinite.natEmbedding M (hM <| ·.countable)
    let f n := (g n).1
    let i (k : ℕ) := f k.unpair.1 k.unpair.2
    have hi : d i = f := funext fun n => funext fun k => by simp [d, i]
    let x : B a 𝕜 := ⟨fun j => if j ∈ M then 1 else 0,
      memℓp_infty ⟨1, by rintro _ ⟨j, rfl⟩; dsimp; split_ifs <;> simp⟩⟩
    have h1 : o x i = 1 := by
      dsimp [o]; rw [if_pos (hi ▸ Subtype.val_injective.comp g.2), hi]
      change limUnder U (x ∘ f) = 1
      rw [show x ∘ f = fun _ => 1 from funext fun n => if_pos (g n).2]
      exact tendsto_const_nhds.limUnder_eq
    exact one_ne_zero (h1.symm.trans (congrArg (· i) (hz x fun j hj => if_neg hj)))
