import OMAStatements.S_mo_336246

open Set Manifold

private lemma pathELength_eq_riemannianEDist_of_subinterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
    [∀ x : M, ENorm (TangentSpace I x)]
    [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p q : M} {γ : ℝ → M} {a b s s' : ℝ}
    (hp : γ a = p) (hq : γ b = q)
    (hγ : CMDiff[Icc a b] ⊤ γ)
    (hlen : pathELength I γ a b = riemannianEDist I p q)
    (hfin : riemannianEDist I p q ≠ ⊤)
    (has : a ≤ s) (hss' : s ≤ s') (hs'b : s' ≤ b) :
    pathELength I γ s s' = riemannianEDist I (γ s) (γ s') := by
  have hd1 : riemannianEDist I (γ a) (γ s) ≤ pathELength I γ a s :=
    riemannianEDist_le_pathELength
      ((hγ.mono (Icc_subset_Icc le_rfl (hss'.trans hs'b))).of_le le_top) rfl rfl has
  have hd2 : riemannianEDist I (γ s) (γ s') ≤ pathELength I γ s s' :=
    riemannianEDist_le_pathELength
      ((hγ.mono (Icc_subset_Icc has hs'b)).of_le le_top) rfl rfl hss'
  have hd3 : riemannianEDist I (γ s') (γ b) ≤ pathELength I γ s' b :=
    riemannianEDist_le_pathELength
      ((hγ.mono (Icc_subset_Icc (has.trans hss') le_rfl)).of_le le_top) rfl rfl hs'b
  have hl : pathELength I γ a s + pathELength I γ s s' + pathELength I γ s' b =
      riemannianEDist I p q := by
    rw [pathELength_add has hss', pathELength_add (has.trans hss') hs'b, hlen]
  have htri : riemannianEDist I p q ≤
      riemannianEDist I (γ a) (γ s) + riemannianEDist I (γ s) (γ s') +
        riemannianEDist I (γ s') (γ b) := by
    rw [← hp, ← hq]
    exact riemannianEDist_triangle.trans (add_le_add_left riemannianEDist_triangle _)
  have hfin13 : pathELength I γ a s + pathELength I γ s' b ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (hl ▸ add_le_add le_self_add le_rfl)
  have hle : (pathELength I γ a s + pathELength I γ s' b) + pathELength I γ s s' ≤
      (pathELength I γ a s + pathELength I γ s' b) + riemannianEDist I (γ s) (γ s') := by
    rw [add_right_comm (pathELength I γ a s) (pathELength I γ s' b), hl,
      add_right_comm (pathELength I γ a s) (pathELength I γ s' b)]
    exact htri.trans (add_le_add (add_le_add hd1 le_rfl) hd3)
  exact le_antisymm ((ENNReal.add_le_add_iff_left hfin13).mp hle) hd2

theorem OMA.solution : type_of% @OMA.S_mo_336246.main := by
  intro E _ _ H _ I M _ _ _ _ _ _ _ p q γ a b hab hp hq hγ hlen hfin r hr
  let t : Fin (r + 1) → ℝ := fun k => if (k : ℕ) < r then a else b
  have h0 : t 0 = a := by simp [t, hr]
  have hb : t ⟨r, r.lt_succ_self⟩ = b := by simp [t]
  have h1 k : a ≤ t k := by dsimp [t]; split_ifs <;> linarith
  have h2 k : t k ≤ b := by dsimp [t]; split_ifs <;> linarith
  have hm : Monotone t := fun i j h => by
    have := Fin.le_def.1 h; dsimp [t]; split_ifs <;> first | omega | linarith
  refine ⟨t, h0, hb, fun i => hm (Nat.le_succ i), fun i => ⟨hγ.mono (Icc_subset_Icc (h1 _) (h2 _)),
    fun s hs s' hs' hss' => pathELength_eq_riemannianEDist_of_subinterval I hp hq hγ hlen hfin
      ((h1 _).trans hs.1) hss' (hs'.2.trans (h2 _))⟩,
    fun i _ => ⟨⟨_, ⟨hm (Nat.le_succ i), le_rfl⟩, rfl⟩, ⟨_, ⟨le_rfl, hm (Nat.le_succ (i + 1))⟩, rfl⟩⟩,
    fun _ => ⟨_, ⟨le_rfl, hm (Nat.zero_le 1)⟩, by rw [h0, hp]⟩,
    fun _ => ⟨_, ⟨hm (Nat.sub_le r 1), le_rfl⟩, by rw [hb, hq]⟩, ?_⟩
  rw [← image_iUnion]
  exact congrArg _ (Subset.antisymm (iUnion_subset fun i => Icc_subset_Icc (h1 _) (h2 _))
    fun x hx => mem_iUnion.2 ⟨⟨r - 1, by omega⟩, by
      show x ∈ Icc (if r - 1 < r then a else b) (if r - 1 + 1 < r then a else b)
      rwa [if_pos (by omega), if_neg (by omega)]⟩)
