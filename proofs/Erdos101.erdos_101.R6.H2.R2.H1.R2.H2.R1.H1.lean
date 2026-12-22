import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1

private lemma exists_nonzero_orth_span {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin (Fintype.card I) ≃ I) (k : Fin (Fintype.card I))
    (u : Fin k.val → (I → ℝ)) :
    ∃ c : I → ℝ, c ≠ 0 ∧ ∀ w ∈ Submodule.span ℝ (Set.range u), ∑ j : I, c j * w j = 0 := by
  classical
  let M : Matrix I I ℝ := Matrix.of (fun i j =>
    if h : (e.symm i).val < k.val then u ⟨(e.symm i).val, h⟩ j else 0)
  have hrow0 : ∀ j : I, M (e k) j = 0 := by
    intro j
    simp [M]
  have hdet0 : M.det = 0 := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm (e k))) (by simp [hrow0]), smul_zero]
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨c, hc0, ?_⟩
  intro w hw
  have hlin : ∀ r : Fin k.val, ∑ j : I, c j * u r j = 0 := by
    intro r
    let i := e ⟨r.val, r.isLt.trans k.isLt⟩
    have hi : (e.symm i).val = r.val := by simp [i]
    have hMc_i : Matrix.mulVec M c i = 0 := congrFun hMc i
    have hr_lt : (e.symm i).val < k.val := by rw [hi]; exact r.isLt
    have hsum : ∑ j : I, c j * u r j = Matrix.mulVec M c i := by
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, dif_pos hr_lt]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : (⟨(e.symm i).val, hr_lt⟩ : Fin k.val) = r := Fin.ext hi
      rw [heq, mul_comm]
    exact hsum.trans hMc_i
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact hlin r
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ j : I, c j * (a * x j) = a * ∑ j : I, c j * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hx, mul_zero]

private lemma not_linearIndependent_exists_mem_prefix_span {V : Type*}
    [AddCommGroup V] [Module ℝ V] {n : ℕ} (f : Fin n → V)
    (hnot : ¬ LinearIndependent ℝ f) :
    ∃ k : Fin n, f k ∈ Submodule.span ℝ (Set.range (fun j : Fin k.val =>
      f ⟨j.val, j.isLt.trans k.isLt⟩)) := by
  by_contra! hmiss
  apply hnot
  have hind : ∀ (m : ℕ) (hm : m ≤ n),
      LinearIndependent ℝ (fun j : Fin m => f ⟨j.val, j.isLt.trans_le hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact linearIndependent_empty_type
    | succ m ih =>
      intro hm
      let g : Fin (m + 1) → V := fun j => f ⟨j.val, j.isLt.trans_le hm⟩
      let gp : Fin m → V := fun j => f ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hm)⟩
      have hli_p : LinearIndependent ℝ gp := ih (Nat.le_of_succ_le hm)
      have hnot_mem : f ⟨m, hm⟩ ∉ Submodule.span ℝ (Set.range gp) := hmiss ⟨m, hm⟩
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have hsplit : ∑ j : Fin m, a j.castSucc • gp j + a (Fin.last m) • f ⟨m, hm⟩ = 0 := by
        rw [Fin.sum_univ_castSucc] at ha
        simpa [g, gp, Fin.last] using ha
      have hlast : a (Fin.last m) = 0 := by
        by_contra hnz
        apply hnot_mem
        have hmem_sum : -(a (Fin.last m))⁻¹ • ∑ j : Fin m, a j.castSucc • gp j ∈
            Submodule.span ℝ (Set.range gp) := by
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have heq : f ⟨m, hm⟩ = -(a (Fin.last m))⁻¹ • ∑ j : Fin m, a j.castSucc • gp j := by
          have h1 : a (Fin.last m) • f ⟨m, hm⟩ = -∑ j : Fin m, a j.castSucc • gp j :=
            eq_neg_of_add_eq_zero_right hsplit
          calc
            f ⟨m, hm⟩ = (a (Fin.last m))⁻¹ • (a (Fin.last m) • f ⟨m, hm⟩) := by
              rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
            _ = (a (Fin.last m))⁻¹ • (-∑ j : Fin m, a j.castSucc • gp j) := by rw [h1]
            _ = -(a (Fin.last m))⁻¹ • ∑ j : Fin m, a j.castSucc • gp j := by
              rw [smul_neg, neg_smul]
        rwa [heq]
      rw [hlast, zero_smul, add_zero] at hsplit
      have ha_p : ∀ j : Fin m, a j.castSucc = 0 :=
        (Fintype.linearIndependent_iff.mp hli_p) _ hsplit
      intro i
      refine Fin.lastCases hlast (fun j => ha_p j) i
  simpa using hind n le_rfl

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H2_R1.H1 := by
  classical
  intro I A _ _ _ _ v δ hδ hcount
  let n : ℕ := Fintype.card I
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  by_cases hA_empty : IsEmpty A
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h0
      have i0 : I := Classical.arbitrary I
      have : (1 : ℝ) = 0 := congrFun h0 i0
      norm_num at this
    · simp
  rw [not_isEmpty_iff] at hA_empty
  have hA_pos : 0 < Fintype.card A := Fintype.card_pos
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let Bad : Finset (I → A) :=
    Finset.univ.filter (fun t : I → A => (Matrix.of (fun i j => v (t i) j)).det = 0)
  let Hit : Fin n → Finset (I → A) := fun k =>
    Finset.univ.filter (fun t : I → A =>
      v (t (e k)) ∈ Submodule.span ℝ (Set.range (fun j : Fin k.val =>
        v (t (e ⟨j.val, j.isLt.trans k.isLt⟩)))))
  have hBad_sub : Bad ⊆ Finset.univ.biUnion Hit := by
    intro t ht
    have hdet : (Matrix.of (fun i j => v (t i) j)).det = 0 := (Finset.mem_filter.mp ht).2
    obtain ⟨w, hw0, hMw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hnot_li : ¬ LinearIndependent ℝ (fun k : Fin n => v (t (e k))) := by
      intro hli
      apply hw0
      funext i
      have hsum_v : ∑ k : Fin n, w (e k) • v (t (e k)) = 0 := by
        ext j
        have h1 : (∑ k : Fin n, w (e k) • v (t (e k))) j =
            ∑ k : Fin n, w (e k) * v (t (e k)) j := by simp
        rw [h1, Fintype.sum_equiv e _ (fun i => w i * v (t i) j) (fun _ => rfl)]
        exact congrFun hMw j
      have hz := (Fintype.linearIndependent_iff.mp hli) (fun k => w (e k)) hsum_v (e.symm i)
      simpa using hz
    obtain ⟨k, hk⟩ := not_linearIndependent_exists_mem_prefix_span
      (fun k : Fin n => v (t (e k))) hnot_li
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hk⟩⟩
  have hBad_le : (Bad.card : ℝ) ≤ ∑ k : Fin n, ((Hit k).card : ℝ) := by
    have hnat : Bad.card ≤ ∑ k : Fin n, (Hit k).card :=
      (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hk_ex : ∃ k : Fin n, δ / n * (Fintype.card A : ℝ) ^ n ≤ ((Hit k).card : ℝ) := by
    by_contra! hall
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun k _ => hall k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hsum_eq : (n : ℝ) * (δ / (n : ℝ) * (Fintype.card A : ℝ) ^ n) =
        δ * (Fintype.card A : ℝ) ^ n := by
      field_simp [hn_real.ne']
    rw [hsum_eq] at hlt
    have hbad_ge : δ * (Fintype.card A : ℝ) ^ n ≤ (Bad.card : ℝ) := by
      simpa [n, Bad] using hcount
    linarith
  obtain ⟨k, hk_bound⟩ := hk_ex
  let U := {i : I // i ≠ e k} → A
  let prefixVec : U → Fin k.val → (I → ℝ) := fun u j =>
    v (u ⟨e ⟨j.val, j.isLt.trans k.isLt⟩,
      fun h => Nat.ne_of_lt j.isLt (Fin.ext_iff.mp (e.injective h))⟩)
  let W : U → Submodule ℝ (I → ℝ) := fun u => Submodule.span ℝ (Set.range (prefixVec u))
  let GoodA : U → Finset A := fun u => Finset.univ.filter (fun a : A => v a ∈ W u)
  have hHit_eq : (Hit k).card = ∑ u : U, (GoodA u).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun t _ => ⟨fun x => t x.1, t (e k)⟩) ?_ ?_ ?_
    · intro t ht
      have ht_mem : v (t (e k)) ∈ Submodule.span ℝ (Set.range (fun j : Fin k.val =>
          v (t (e ⟨j.val, j.isLt.trans k.isLt⟩)))) := (Finset.mem_filter.mp ht).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [W, prefixVec] using ht_mem
    · intro t1 _ t2 _ heq
      have h1 : (fun x : {i : I // i ≠ e k} => t1 x.1) = (fun x => t2 x.1) :=
        congrArg Sigma.fst heq
      have h2 : t1 (e k) = t2 (e k) := by
        have := eq_of_heq (Sigma.ext_iff.mp heq).2
        exact this
      funext i
      by_cases hi : i = e k
      · rw [hi, h2]
      · exact congrFun h1 ⟨i, hi⟩
    · rintro ⟨u, a⟩ hua
      obtain ⟨_, haW⟩ := Finset.mem_sigma.mp hua
      have ha_mem : v a ∈ W u := (Finset.mem_filter.mp haW).2
      let t : I → A := fun i => if h : i = e k then a else u ⟨i, h⟩
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hpref : (fun j : Fin k.val => v (t (e ⟨j.val, j.isLt.trans k.isLt⟩))) =
            prefixVec u := by
          funext j
          have hne : e ⟨j.val, j.isLt.trans k.isLt⟩ ≠ e k :=
            fun h => Nat.ne_of_lt j.isLt (Fin.ext_iff.mp (e.injective h))
          simp [t, prefixVec, dif_neg hne]
        rw [hpref]
        simpa [t, W] using ha_mem
      · refine Sigma.ext (by funext ⟨i, hi⟩; simp [t, dif_neg hi]) ?_
        apply heq_of_eq
        simp [t]
  have hU_card : Fintype.card U = Fintype.card A ^ (n - 1) := by
    rw [Fintype.card_fun]
    congr 1
    have hc := Fintype.card_subtype_compl (fun i : I => i = e k)
    have h1 : Fintype.card {x : I // x = e k} = 1 := Fintype.card_unique
    rw [h1] at hc
    exact hc
  have hU_ne : (Finset.univ : Finset U).Nonempty := ⟨fun _ => Classical.arbitrary A, Finset.mem_univ _⟩
  have hu_ex : ∃ u : U, δ / n * Fintype.card A ≤ ((GoodA u).card : ℝ) := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty hU_ne fun u _ => hall u
    rw [Finset.sum_const, Finset.card_univ, hU_card, nsmul_eq_mul] at hlt
    have hpow : ((Fintype.card A : ℝ) ^ (n - 1)) * (δ / (n : ℝ) * (Fintype.card A : ℝ)) =
        δ / (n : ℝ) * (Fintype.card A : ℝ) ^ n := by
      have hpow_add : (Fintype.card A : ℝ) ^ (n - 1) * (Fintype.card A : ℝ) =
          (Fintype.card A : ℝ) ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn_pos]
      calc
        ((Fintype.card A : ℝ) ^ (n - 1)) * (δ / (n : ℝ) * (Fintype.card A : ℝ))
            = (δ / (n : ℝ)) * ((Fintype.card A : ℝ) ^ (n - 1) * (Fintype.card A : ℝ)) := by ring
        _ = δ / (n : ℝ) * (Fintype.card A : ℝ) ^ n := by rw [hpow_add]
    have hsum_real : (∑ u : U, ((GoodA u).card : ℝ)) = ((Hit k).card : ℝ) := by
      exact_mod_cast hHit_eq.symm
    rw [hsum_real] at hlt
    push_cast at hlt
    rw [hpow] at hlt
    linarith
  obtain ⟨u, hu_bound⟩ := hu_ex
  obtain ⟨c, hc0, hc_orth⟩ := exists_nonzero_orth_span e k (prefixVec u)
  refine ⟨c, hc0, ?_⟩
  have hsub : GoodA u ⊆ Finset.univ.filter (fun a => ∑ j, c j * v a j = 0) := by
    intro a ha
    have haW : v a ∈ W u := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hc_orth (v a) haW⟩
  exact hu_bound.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
