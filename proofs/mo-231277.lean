import OMAStatements.S_mo_231277

open OMA.S_mo_231277
open scoped CompactConvergenceCLM BigOperators
open Filter Topology

namespace OMA.P_mo_231277

lemma tr_apply (g : G) (T : D) (f : Tests) :
    (OMA.S_mo_231277.translate g T).val f = T.val (fun x => f (g + x)) := rfl

lemma tr_zero (T : D) : OMA.S_mo_231277.translate 0 T = T := by
  apply Subtype.ext
  ext f i
  simp [tr_apply]

lemma tr_add (g h : G) (T : D) : OMA.S_mo_231277.translate (g+h) T = OMA.S_mo_231277.translate g (OMA.S_mo_231277.translate h T) := by
  apply Subtype.ext
  ext f i
  simp only [tr_apply]
  simp only [add_assoc]

noncomputable def tst (n : ℕ) : Tests := fun x _ => if x n = 0 then 0 else 1

noncomputable def phi (n : ℕ) : D →L[ℝ] ℝ where
  toFun T := T.val (tst n) n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply n).comp ((continuous_eval_const (tst n)).comp continuous_subtype_val)

lemma phi_inv (g : G) (n : ℕ) (hg : g n = 0) (T : D) :
    phi n (OMA.S_mo_231277.translate g T) = phi n T := by
  change (OMA.S_mo_231277.translate g T).val (tst n) n = T.val (tst n) n
  rw [tr_apply]
  have HH : (fun x => tst n (g + x)) = tst n := by
    funext x i
    simp [tst, Finsupp.add_apply, hg]
  rw [HH]

noncomputable def coc (g : G) : D →L[ℝ] ℝ :=
  ∑ n ∈ g.support, ((phi n).comp (OMA.S_mo_231277.translate g) - phi n)

lemma coc_eval (g : G) (T : D) :
    coc g T = ∑ n ∈ g.support, (phi n (OMA.S_mo_231277.translate g T) - phi n T) := by
  simp [coc, ContinuousLinearMap.sum_apply]

lemma coc_zero (T : D) : coc 0 T = 0 := by simp [coc]

lemma coc_add (g h : G) (T : D) :
    coc (g+h) T = coc g (OMA.S_mo_231277.translate h T) + coc h T := by
  classical
  let S := g.support ∪ h.support
  have H (k : G) (hk : k.support ⊆ S) (U : D) :
      coc k U = ∑ n ∈ S, (phi n (OMA.S_mo_231277.translate k U) - phi n U) := by
    rw [coc_eval]
    apply Finset.sum_subset hk
    intro n _ hn
    rw [phi_inv k n (Finsupp.notMem_support_iff.mp hn), sub_self]
  rw [H (g+h) Finsupp.support_add, H g (Finset.subset_union_left), H h (Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [tr_add]
  ring

noncomputable def act (g : G) : (D × ℝ) →L[ℝ] (D × ℝ) :=
  ((OMA.S_mo_231277.translate g).comp (ContinuousLinearMap.fst ℝ D ℝ)).prod
    ((coc g).comp (ContinuousLinearMap.fst ℝ D ℝ) + ContinuousLinearMap.snd ℝ D ℝ)

noncomputable def atomOp (n : ℕ) (x : G) : Operators :=
  ContinuousLinearMap.pi (fun i : ℕ =>
    if i = n then (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => V) x) else 0)

lemma atomOp_apply (n : ℕ) (x : G) (f : Tests) (i : ℕ) :
    atomOp n x f i = if i = n then f x 0 else 0 := by
  classical
  change (if i = n then (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => V) x) else 0) f = _
  split <;> simp_all

noncomputable def atom (n : ℕ) (x : G) : D :=
  ⟨atomOp n x, by
    refine ⟨{x}, ?_⟩
    intro f hf
    funext i
    simp [atomOp_apply, hf x (Finset.mem_singleton_self x)]⟩

lemma atom_tr (g : G) (n : ℕ) (x : G) :
    OMA.S_mo_231277.translate g (atom n x) = atom n (g+x) := by
  apply Subtype.ext
  ext f i
  exact (atomOp_apply n x _ i).trans (atomOp_apply n (g+x) f i).symm

lemma atom_lim (x : ℕ → G) : Tendsto (fun n => atom n (x n)) atTop (𝓝 0) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun n => atomOp n (x n)) atTop (𝓝 (0 : Operators))
  let E := CompactConvergenceCLM.piEquivL ℝ Tests (fun _ : ℕ => ℝ)
  have H : Tendsto (fun n => E.symm (atomOp n (x n))) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    ext f
    change (0 : ℝ) = atomOp n (x n) f i
    simp [atomOp_apply, ne_of_lt hn]
  have HH := E.continuous.continuousAt.tendsto.comp H
  simpa [Function.comp_def] using HH

lemma coc_atom (n : ℕ) : coc (Finsupp.single n 1) (atom n 0) = 1 := by
  rw [coc_eval, Finsupp.support_single_ne_zero n one_ne_zero, Finset.sum_singleton, atom_tr]
  change atomOp n (Finsupp.single n 1 + 0) (tst n) n - atomOp n 0 (tst n) n = 1
  simp [atomOp_apply, tst]

end OMA.P_mo_231277

open OMA.P_mo_231277

theorem OMA.solution : type_of% @OMA.S_mo_231277.main := by
  refine ⟨⟨inferInstance, tr_zero, tr_add, continuous_pi fun g => (OMA.S_mo_231277.translate g).continuous⟩,
    act, ?_, ?_, ?_, ?_⟩
  · refine ⟨inferInstance, ?_, ?_, continuous_pi fun g => (act g).continuous⟩
    · intro x
      apply Prod.ext
      · exact tr_zero x.1
      · change coc 0 x.1 + x.2 = x.2
        rw [coc_zero, zero_add]
    · intro g h x
      apply Prod.ext
      · exact tr_add g h x.1
      · change coc (g+h) x.1 + x.2 = coc g (OMA.S_mo_231277.translate h x.1) + (coc h x.1 + x.2)
        rw [coc_add, add_assoc]
  · intros; rfl
  · exact ⟨ContinuousLinearMap.inl ℝ D ℝ, fun _ => rfl⟩
  · rintro ⟨s, hs, he⟩
    let l := (ContinuousLinearMap.snd ℝ D ℝ).comp s
    have H (n : ℕ) : l (atom n (Finsupp.single n 1)) - l (atom n 0) = 1 := by
      have Hn := congrArg Prod.snd (he (Finsupp.single n 1) (atom n 0))
      change l (OMA.S_mo_231277.translate (Finsupp.single n 1) (atom n 0)) =
        coc (Finsupp.single n 1) (s (atom n 0)).1 + l (atom n 0) at Hn
      rw [hs, coc_atom, atom_tr, add_zero] at Hn
      linarith
    have Ha := l.continuous.continuousAt.tendsto.comp (atom_lim (fun n => Finsupp.single n 1))
    have Hb := l.continuous.continuousAt.tendsto.comp (atom_lim (fun _ => 0))
    have HC := Ha.sub Hb
    simp only [Function.comp_def, map_zero, sub_zero, H] at HC
    exact one_ne_zero (tendsto_nhds_unique HC tendsto_const_nhds).symm
