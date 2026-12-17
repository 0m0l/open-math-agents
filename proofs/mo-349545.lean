import OMAStatements.S_mo_349545

open Finset

lemma OMA.mo349545_degree (v k : ℕ) (B : Finset (Finset (Fin v)))
    (hP : OMA.S_mo_349545.IsPacking v k B) (x : Fin v) :
    (B.filter (fun b => x ∈ b)).card * (k - 1) ≤ v - 1 := by
  classical
  set S := B.filter (fun b => x ∈ b) with hS
  have hdisj : (S : Set (Finset (Fin v))).PairwiseDisjoint (fun b => b.erase x) := by
    intro b hb c hc hbc
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyb hyc
    have hb' : b ∈ B ∧ x ∈ b := by
      have := Finset.mem_coe.1 hb
      rw [hS, Finset.mem_filter] at this
      exact this
    have hc' : c ∈ B ∧ x ∈ c := by
      have := Finset.mem_coe.1 hc
      rw [hS, Finset.mem_filter] at this
      exact this
    rw [Finset.mem_erase] at hyb hyc
    exact hbc (hP.2 x y (Ne.symm hyb.1) b hb'.1 c hc'.1 hb'.2 hyb.2 hc'.2 hyc.2)
  have hsub : S.biUnion (fun b => b.erase x) ⊆ (Finset.univ : Finset (Fin v)).erase x := by
    intro y hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨b, _, hy⟩ := hy
    rw [Finset.mem_erase] at hy ⊢
    exact ⟨hy.1, Finset.mem_univ _⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at hcard
  have hk : ∀ b ∈ S, (b.erase x).card = k - 1 := by
    intro b hb
    rw [hS, Finset.mem_filter] at hb
    rw [Finset.card_erase_of_mem hb.2, hP.1 b hb.1]
  rw [Finset.sum_congr rfl hk, Finset.sum_const, smul_eq_mul] at hcard
  exact hcard

lemma OMA.mo349545_johnson (v k : ℕ) (hk : 2 ≤ k) (B : Finset (Finset (Fin v)))
    (hP : OMA.S_mo_349545.IsPacking v k B) :
    B.card ≤ v * ((v - 1) / (k - 1)) / k := by
  classical
  have hk1 : 0 < k - 1 := by omega
  have h1 : ∀ x : Fin v, (B.filter (fun b => x ∈ b)).card ≤ (v - 1) / (k - 1) :=
    fun x => (Nat.le_div_iff_mul_le hk1).2 (OMA.mo349545_degree v k B hP x)
  have h2 := Finset.sum_card_le (B := B) h1
  rw [Finset.sum_congr rfl hP.1, Finset.sum_const, smul_eq_mul, Fintype.card_fin] at h2
  exact (Nat.le_div_iff_mul_le (by omega)).2 h2

theorem OMA.solution : type_of% @OMA.S_mo_349545.main := by
  refine ⟨fun v k hk B hP => OMA.mo349545_johnson v k hk B hP, ?_⟩
  intro v hv B hP
  have hJ := OMA.mo349545_johnson v 6 (by norm_num) B hP
  have h5 : (v - 1) / (6 - 1) ≤ 10 := by omega
  have hm : v * ((v - 1) / (6 - 1)) ≤ 55 * 10 := Nat.mul_le_mul hv h5
  generalize v * ((v - 1) / (6 - 1)) = t at hJ hm
  omega
