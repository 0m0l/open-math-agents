import OMAStatements.S_mo_389701

open OMA.S_mo_389701
open SimpleGraph Filter
open scoped BigOperators

private theorem graphs_card (V : Type*) [Finite V] :
    Nat.card (SimpleGraph V) = 2 ^ (Nat.card V).choose 2 := by
  classical
  letI := Fintype.ofFinite V
  let E := {e : Sym2 V // ¬ e.IsDiag}
  let f : SimpleGraph V ≃ Set E :=
    { toFun := fun G => {e | e.val ∈ G.edgeSet}
      invFun := fun s => SimpleGraph.fromEdgeSet (Subtype.val '' s)
      left_inv := by
        intro G
        ext a b
        by_cases h : a = b
        · subst b; simp
        · simp [SimpleGraph.fromEdgeSet_adj, h, Sym2.mk_isDiag_iff, Set.mem_setOf_eq] <;> rfl
      right_inv := by
        intro s
        ext e
        change e.val ∈ (SimpleGraph.fromEdgeSet (Subtype.val '' s)).edgeSet ↔ e ∈ s
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        simp [Set.mem_diff, e.property, Sym2.diagSet] }
  rw [Nat.card_congr f]
  simp only [Nat.card_eq_fintype_card, Fintype.card_set, E, Sym2.card_subtype_not_diag]

private theorem pair_bound (n : ℕ) (a b : Fin n) :
    Nat.card {G : SimpleGraph (Fin n) // ¬ G.Reachable a b} ≤
      2 ^ ((n-2).choose 2) * 3 ^ (n-2) := by
  classical
  by_cases hab : a = b
  · subst b
    haveI : IsEmpty {G : SimpleGraph (Fin n) // ¬ G.Reachable a a} :=
      ⟨fun G => G.property SimpleGraph.Reachable.rfl⟩
    simp
  let S : Set (Fin n) := ({a,b} : Set (Fin n))ᶜ
  have hs : Nat.card S = n-2 := by
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_pair hab]
    simp
  let B := {G : SimpleGraph (Fin n) // ¬ G.Reachable a b}
  let code (G : B) (x : S) : Fin 3 :=
    if G.val.Adj a x.val then 0 else if G.val.Adj b x.val then 1 else 2
  have ha (G : B) (x : S) : code G x = 0 ↔ G.val.Adj a x.val := by
    by_cases h : G.val.Adj a x.val <;> by_cases k : G.val.Adj b x.val <;> simp [code,h,k]
  have hb (G : B) (x : S) : code G x = 1 ↔ G.val.Adj b x.val := by
    by_cases h : G.val.Adj a x.val <;> by_cases k : G.val.Adj b x.val
    · exact (G.property (h.reachable.trans k.symm.reachable)).elim
    all_goals simp [code,h,k]
  let f : B → SimpleGraph S × (S → Fin 3) := fun G => (G.val.induce S, code G)
  have hinj : Function.Injective f := by
    intro G H h
    have hi : G.val.induce S = H.val.induce S := congrArg Prod.fst h
    have hc : code G = code H := congrArg Prod.snd h
    have hA (x : S) : G.val.Adj a x.val ↔ H.val.Adj a x.val := by
      rw [← ha, ← ha, hc]
    have hB (x : S) : G.val.Adj b x.val ↔ H.val.Adj b x.val := by
      rw [← hb, ← hb, hc]
    have hg : ¬ G.val.Adj a b := fun h => G.property h.reachable
    have hh : ¬ H.val.Adj a b := fun h => H.property h.reachable
    apply Subtype.ext
    ext u v
    have hu : u = a ∨ u = b ∨ u ∈ S := by simp [S]; tauto
    have hv : v = a ∨ v = b ∨ v ∈ S := by simp [S]; tauto
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · rw [hu,hv]; simp
    · rw [hu,hv]; simp [hg,hh]
    · rw [hu]; exact hA ⟨_,hv⟩
    · rw [hu,hv, G.val.adj_comm, H.val.adj_comm]; simp [hg,hh]
    · rw [hu,hv]; simp
    · rw [hu]; exact hB ⟨_,hv⟩
    · rw [hv, G.val.adj_comm, H.val.adj_comm]; exact hA ⟨_,hu⟩
    · rw [hv, G.val.adj_comm, H.val.adj_comm]; exact hB ⟨_,hu⟩
    · exact Iff.of_eq (congrArg (fun K : SimpleGraph S => K.Adj ⟨u,hu⟩ ⟨v,hv⟩) hi)
  calc
    Nat.card B ≤ Nat.card (SimpleGraph S × (S → Fin 3)) :=
      Nat.card_le_card_of_injective f hinj
    _ = _ := by rw [Nat.card_prod, graphs_card, Nat.card_fun, Nat.card_fin, hs]

private theorem disconnected_bound (n : ℕ) (hn : 0 < n) :
    ({G : SimpleGraph (Fin n) | ¬ G.Connected} : Set _).ncard ≤
      n^2 * (2 ^ ((n-2).choose 2) * 3 ^ (n-2)) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let s : Fin n × Fin n → Set (SimpleGraph (Fin n)) :=
    fun p => {G | ¬ G.Reachable p.1 p.2}
  have hsub : {G : SimpleGraph (Fin n) | ¬ G.Connected} ⊆ ⋃ p, s p := by
    intro G h
    simp only [Set.mem_setOf_eq] at h
    rw [Set.mem_iUnion]
    by_contra h'
    apply h
    constructor
    intro a b
    by_contra hab
    exact h' ⟨(a,b), hab⟩
  calc
    _ ≤ (⋃ p, s p).ncard := Set.ncard_le_ncard hsub
    _ ≤ ∑ p, (s p).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _p : Fin n × Fin n, 2 ^ ((n-2).choose 2) * 3 ^ (n-2) :=
      Finset.sum_le_sum fun p _ => pair_bound n p.1 p.2
    _ = _ := by simp [pow_two]

theorem OMA.solution : type_of% @OMA.S_mo_389701.main := by
  classical
  let good (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | G.Connected ∧ Gᶜ.Connected}
  let bad (n : ℕ) : Set (SimpleGraph (Fin n)) := {G | ¬ G.Connected}
  have hcomp (n : ℕ) : (good n)ᶜ = bad n ∪ (fun G : SimpleGraph (Fin n) => Gᶜ) '' bad n := by
    ext G
    change ¬ (G.Connected ∧ Gᶜ.Connected) ↔ ¬ G.Connected ∨ G ∈ (fun H : SimpleGraph (Fin n) => Hᶜ) '' bad n
    rw [not_and_or]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨Gᶜ,h,compl_compl G⟩
    · rintro (h | ⟨H,h,rfl⟩)
      · exact Or.inl h
      · exact Or.inr (by simpa [bad] using h)
  have hbad (n : ℕ) (hn : 0 < n) :
      (good n)ᶜ.ncard ≤ 2 * (n^2 * (2 ^ ((n-2).choose 2) * 3 ^ (n-2))) := by
    rw [hcomp]
    have h := Set.ncard_union_le (bad n) ((fun G : SimpleGraph (Fin n) => Gᶜ) '' bad n)
    rw [Set.ncard_image_of_injective _ (compl_injective)] at h
    have h' := disconnected_bound n hn
    change (bad n).ncard ≤ _ at h'
    omega
  have hsum (n : ℕ) : (good n).ncard + (good n)ᶜ.ncard = 2 ^ n.choose 2 := by
    rw [Set.ncard_add_ncard_compl, graphs_card, Nat.card_fin]
  have hlim : Tendsto (fun n : ℕ => 2 * (n : ℝ)^2 * (3/4 : ℝ)^(n-2)) atTop (nhds 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (3/4 : ℝ)) (by norm_num) (by norm_num)
    have h' := h.const_mul (2 * (4/3 : ℝ)^2)
    rw [mul_zero] at h'
    apply h'.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have he : (3/4 : ℝ)^n = (3/4 : ℝ)^(n-2) * (3/4 : ℝ)^2 := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    rw [he]
    ring
  change Tendsto (fun n => ((good n).ncard : ℝ) / (2 : ℝ)^n.choose 2) atTop (nhds 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => 1 - 2 * (n : ℝ)^2 * (3/4 : ℝ)^(n-2)) (h := fun _ => 1)
  · simpa using tendsto_const_nhds.sub hlim
  · exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hs := hsum n
    have hb := hbad n (by omega)
    have he : n.choose 2 = (n-2).choose 2 + 2*(n-2) + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [show (n-2+2) = ((n-2)+1)+1 by omega, Nat.choose_succ_succ', Nat.choose_one_right,
        Nat.choose_succ_succ', Nat.choose_one_right]
      norm_num
      omega
    have hr : ((good n).ncard : ℝ) + ((good n)ᶜ.ncard : ℝ) = (2 : ℝ)^n.choose 2 := by exact_mod_cast hs
    have hb' : ((good n)ᶜ.ncard : ℝ) ≤ 2 * ((n : ℝ)^2 * (2 ^ ((n-2).choose 2) * 3 ^ (n-2))) := by exact_mod_cast hb
    apply (le_div_iff₀ (by positivity)).mpr
    have hp : (2 : ℝ)^n.choose 2 * (3/4 : ℝ)^(n-2) = 2 * (2 : ℝ)^((n-2).choose 2) * 3^(n-2) := by
      calc
        _ = (2 : ℝ)^((n-2).choose 2) * 2 * ((4 : ℝ)^(n-2) * (3/4 : ℝ)^(n-2)) := by
          rw [he, pow_add, pow_add, pow_mul]
          norm_num
          ring
        _ = _ := by rw [← mul_pow]; norm_num; ring
    have hp' := congrArg (fun x : ℝ => 2 * (n : ℝ)^2 * x) hp
    change 2 * (n : ℝ)^2 * ((2 : ℝ)^n.choose 2 * (3/4 : ℝ)^(n-2)) = _ at hp'
    nlinarith [show 0 ≤ (n : ℝ)^2 * (2 : ℝ)^((n-2).choose 2) * 3^(n-2) by positivity]
  · filter_upwards [] with n
    apply (div_le_iff₀ (by positivity)).mpr
    have hs := hsum n
    rw [one_mul]
    exact_mod_cast (show (good n).ncard ≤ 2 ^ n.choose 2 by omega)
