import OMAStatements.S_mo_292217

namespace OMA.MO292217H

open Set

abbrev α : ℕ → Type
  | 0 => Bool
  | h+1 => Fin 3 × α h

instance instFiniteα : ∀ h, Finite (α h)
  | 0 => (inferInstance : Finite Bool)
  | h+1 => have := instFiniteα h; (inferInstance : Finite (Fin 3 × α h))

def cap (h : ℕ) : ℕ := (3 ^ h + 1) / 2

def trunc {β : Type} [Finite β] (N : Matroid β) (k : ℕ) : Matroid β :=
  (IndepMatroid.ofFinite (Set.toFinite N.E) (fun I => N.Indep I ∧ I.ncard ≤ k)
    ⟨N.empty_indep, by simp⟩
    (fun _ _ hJ hIJ => ⟨hJ.1.subset hIJ, le_trans (Set.ncard_le_ncard hIJ) hJ.2⟩)
    (fun I J hI hJ hlt => by
      obtain ⟨e, he, hins⟩ := hI.1.augment hJ.1 (by
        rw [← (Set.toFinite I).cast_ncard_eq, ← (Set.toFinite J).cast_ncard_eq]
        exact_mod_cast hlt)
      refine ⟨e, he.1, he.2, hins, ?_⟩
      rw [Set.ncard_insert_of_notMem he.2 (Set.toFinite I)]
      have := hJ.2
      omega)
    (fun _ hI => hI.1.subset_ground)).matroid

lemma trunc_indep {β : Type} [Finite β] (N : Matroid β) (k : ℕ) (I : Set β) :
    (trunc N k).Indep I ↔ N.Indep I ∧ I.ncard ≤ k := by
  simp [trunc, IndepMatroid.ofFinite_indep]

def M : (h : ℕ) → Matroid (α h)
  | 0 => trunc (Matroid.freeOn (Set.univ : Set Bool)) 1
  | h+1 => trunc (Matroid.sum' fun _ : Fin 3 => M h) (cap (h+1))

lemma M_zero_indep (S : Set Bool) : (M 0).Indep S ↔ S.ncard ≤ 1 := by
  show (trunc (Matroid.freeOn (Set.univ : Set Bool)) 1).Indep S ↔ _
  rw [trunc_indep, Matroid.freeOn_indep_iff]; simp only [Set.subset_univ, true_and]

lemma M_succ_indep (h : ℕ) (S : Set (Fin 3 × α h)) :
    (M (h+1)).Indep S ↔ (∀ i, (M h).Indep (Prod.mk i ⁻¹' S)) ∧ S.ncard ≤ cap (h+1) := by
  show (trunc (Matroid.sum' fun _ : Fin 3 => M h) (cap (h+1))).Indep S ↔ _
  rw [trunc_indep, Matroid.sum'_indep_iff]

lemma indep_le (h : ℕ) (S : Set (α h)) (hS : (M h).Indep S) : S.ncard ≤ cap h := by
  cases h with
  | zero => exact ((M_zero_indep S).1 hS).trans (by simp [cap])
  | succ h => exact ((M_succ_indep h S).1 hS).2

lemma pow3 (h : ℕ) : ∃ k, 3 ^ h = 2 * k + 1 := by
  have : Odd (3 ^ h) := Odd.pow (by decide)
  obtain ⟨k, hk⟩ := this
  exact ⟨k, hk⟩

lemma ncard_prod {β : Type} [Finite β] (S : Set (Fin 3 × β)) :
    S.ncard = (Prod.mk 0 ⁻¹' S).ncard + (Prod.mk 1 ⁻¹' S).ncard + (Prod.mk 2 ⁻¹' S).ncard := by
  have hS : S = (Prod.mk 0 '' (Prod.mk 0 ⁻¹' S) ∪ Prod.mk 1 '' (Prod.mk 1 ⁻¹' S)) ∪
      Prod.mk 2 '' (Prod.mk 2 ⁻¹' S) := by
    ext ⟨i, b⟩; fin_cases i <;> simp
  conv_lhs => rw [hS]
  rw [Set.ncard_union_eq, Set.ncard_union_eq, Set.ncard_image_of_injective _ (Prod.mk_right_injective 0),
    Set.ncard_image_of_injective _ (Prod.mk_right_injective 1),
    Set.ncard_image_of_injective _ (Prod.mk_right_injective 2)]
  · rw [Set.disjoint_left]; rintro ⟨i, b⟩ h1 h2; simp at h1 h2; omega
  · rw [Set.disjoint_left]; rintro ⟨i, b⟩ h1 h2; simp at h1 h2; omega

def glue {β : Type} (F : Fin 3 → Set β) : Set (Fin 3 × β) := {p | p.2 ∈ F p.1}

def Valid (h : ℕ) (X S : Set (α h)) : Prop :=
  (M h).Indep S ∧ (M h).Indep (X \ S) ∧ S ⊆ X

lemma valid_succ (h : ℕ) (X S : Set (Fin 3 × α h)) :
    Valid (h+1) X S ↔ (∀ i, Valid h (Prod.mk i ⁻¹' X) (Prod.mk i ⁻¹' S)) ∧
      S.ncard ≤ cap (h+1) ∧ (X \ S).ncard ≤ cap (h+1) := by
  unfold Valid
  rw [M_succ_indep h S, M_succ_indep h (X \ S)]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    refine ⟨fun i => ⟨h1 i, ?_, fun a ha => h5 ha⟩, h2, h4⟩
    rw [← Set.preimage_sdiff]; exact h3 i
  · rintro ⟨hi, h2, h4⟩
    refine ⟨⟨fun i => (hi i).1, h2⟩, ⟨fun i => ?_, h4⟩, ?_⟩
    · rw [Set.preimage_sdiff]; exact (hi i).2.1
    · rintro ⟨i, a⟩ ha; exact (hi i).2.2 ha

lemma valid_card {h : ℕ} {X S : Set (α h)} (hv : Valid h X S) :
    S.ncard + (X \ S).ncard = X.ncard ∧ S.ncard ≤ cap h ∧ (X \ S).ncard ≤ cap h := by
  refine ⟨?_, indep_le h _ hv.1, indep_le h _ hv.2.1⟩
  rw [add_comm]; exact Set.ncard_sdiff_add_ncard_of_subset hv.2.2

lemma valid_compl {h : ℕ} {X S : Set (α h)} (hv : Valid h X S) : Valid h X (X \ S) := by
  refine ⟨hv.2.1, ?_, Set.sdiff_subset⟩
  rw [Set.sdiff_sdiff_cancel_left hv.2.2]; exact hv.1

lemma valid_glue {h : ℕ} (X F : Fin 3 → Set (α h)) (hv : ∀ i, Valid h (X i) (F i))
    (h1 : (F 0).ncard + (F 1).ncard + (F 2).ncard ≤ cap (h+1))
    (h2 : (X 0 \ F 0).ncard + (X 1 \ F 1).ncard + (X 2 \ F 2).ncard ≤ cap (h+1)) :
    Valid (h+1) (glue X) (glue F) := by
  rw [valid_succ]
  refine ⟨fun i => hv i, ?_, ?_⟩
  · rw [ncard_prod]; exact h1
  · rw [ncard_prod]; exact h2

def A : (h : ℕ) → Set (α h)
  | 0 => ({false} : Set Bool)
  | h+1 => ({p : Fin 3 × α h | p.2 ∈ A h})

lemma mem_A_succ (h : ℕ) (p : Fin 3 × α h) : p ∈ (A (h+1) : Set (Fin 3 × α h)) ↔ p.2 ∈ A h :=
  Iff.rfl

lemma ncard_A (h : ℕ) : (A h).ncard = 3 ^ h := by
  induction h with
  | zero => show ({false} : Set Bool).ncard = 1; simp
  | succ h ih =>
    show ({p : Fin 3 × α h | p.2 ∈ A h}).ncard = _
    rw [ncard_prod]
    show (A h).ncard + (A h).ncard + (A h).ncard = _
    rw [ih, pow_succ]; ring


lemma slice_A (h : ℕ) (i : Fin 3) : Prod.mk i ⁻¹' (A (h+1) : Set (Fin 3 × α h)) = A h := rfl

lemma slice_insert {β : Type} (i j : Fin 3) (y : β) (X : Set (Fin 3 × β)) :
    Prod.mk i ⁻¹' insert (j, y) X = if i = j then insert y (Prod.mk i ⁻¹' X) else Prod.mk i ⁻¹' X := by
  split_ifs with hij
  · subst hij; ext b; simp
  · ext b; simp [hij]

lemma sd_le {β : Type} [Finite β] (S T : Set β) :
    S.ncard ≤ T.ncard + (symmDiff S T).ncard := by
  calc S.ncard ≤ (S \ T).ncard + T.ncard := Set.ncard_le_ncard_sdiff_add_ncard S T
    _ ≤ (symmDiff S T).ncard + T.ncard := Nat.add_le_add_right (Set.ncard_le_ncard
          (show S \ T ⊆ symmDiff S T by rw [Set.symmDiff_def]; exact Set.subset_union_left)
          (Set.toFinite _)) _
    _ = _ := by ring

lemma key (h : ℕ) : ∀ S, Valid h (A h) S → ∃ x, x ∉ A h ∧
    ∀ T, Valid h (insert x (A h)) T → h ≤ (symmDiff S T).ncard := by
  induction h with
  | zero =>
    intro S _
    exact ⟨(true : Bool), by simp [A], fun _ _ => Nat.zero_le _⟩
  | succ h ih =>
    intro S hS
    obtain ⟨k, hk⟩ := pow3 h
    have hcap : cap h = k + 1 := by unfold cap; omega
    have hcap1 : cap (h+1) = 3 * k + 2 := by unfold cap; rw [pow_succ]; omega
    have hS' := (valid_succ h _ _).1 hS
    have hsl : ∀ i, Valid h (A h) (Prod.mk i ⁻¹' S) := fun i => hS'.1 i
    have hsc : ∀ i, k ≤ (Prod.mk i ⁻¹' S).ncard ∧ (Prod.mk i ⁻¹' S).ncard ≤ k + 1 := by
      intro i
      have := valid_card (hsl i)
      rw [ncard_A] at this; omega
    have hScard := valid_card hS
    rw [ncard_A, pow_succ, hcap1] at hScard
    have hSsum := ncard_prod (S : Set (Fin 3 × α h))
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 3, S.ncard - (Prod.mk i0 ⁻¹' S).ncard ≠ 2 * k + 1 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have := hcon 0; have := hcon 1; have := hcon 2
      have := hsc 0; have := hsc 1; have := hsc 2
      omega
    obtain ⟨y, hy, hT⟩ := ih _ (hsl i0)
    refine ⟨((i0, y) : Fin 3 × α h), fun hm => hy hm, ?_⟩
    intro T hTv
    have hT' := (valid_succ h _ _).1 hTv
    have hTi0 := hT'.1 i0
    rw [slice_insert, if_pos rfl, slice_A] at hTi0
    have hd0 := hT _ hTi0
    have hc0 := valid_card hTi0
    rw [Set.ncard_insert_of_notMem hy (Set.toFinite _), ncard_A] at hc0
    have hTcard := valid_card hTv
    have hxA : ((i0, y) : Fin 3 × α h) ∉ (A (h+1) : Set (Fin 3 × α h)) := fun hm => hy hm
    rw [Set.ncard_insert_of_notMem hxA (Set.toFinite _), ncard_A, pow_succ, hcap1] at hTcard
    have hTsum := ncard_prod (T : Set (Fin 3 × α h))
    have hDsum := ncard_prod (symmDiff S T : Set (Fin 3 × α h))
    simp only [Set.preimage_symmDiff] at hDsum
    have hd : ∀ i, (Prod.mk i ⁻¹' S).ncard ≤ (Prod.mk i ⁻¹' T).ncard +
        (symmDiff (Prod.mk i ⁻¹' S) (Prod.mk i ⁻¹' T)).ncard ∧
        (Prod.mk i ⁻¹' T).ncard ≤ (Prod.mk i ⁻¹' S).ncard +
        (symmDiff (Prod.mk i ⁻¹' S) (Prod.mk i ⁻¹' T)).ncard := by
      intro i
      refine ⟨sd_le _ _, ?_⟩
      rw [symmDiff_comm]; exact sd_le _ _
    have := hd 0; have := hd 1; have := hd 2
    show h + 1 ≤ (symmDiff S T : Set (Fin 3 × α h)).ncard
    fin_cases i0 <;> simp at hi0 hd0 hc0 <;> omega

lemma exists_valid_A (h : ℕ) : ∃ S, Valid h (A h) S ∧ S.ncard = cap h := by
  induction h with
  | zero =>
    refine ⟨A 0, ⟨?_, ?_, subset_rfl⟩, ?_⟩
    · show (M 0).Indep ({false} : Set Bool)
      rw [M_zero_indep]; simp
    · rw [Set.sdiff_self]; exact (M 0).empty_indep
    · show ({false} : Set Bool).ncard = cap 0
      simp [cap]
  | succ h ih =>
    obtain ⟨S0, hv, hc⟩ := ih
    obtain ⟨k, hk⟩ := pow3 h
    have hcap : cap h = k + 1 := by unfold cap; omega
    have hcap1 : cap (h+1) = 3 * k + 2 := by unfold cap; rw [pow_succ]; omega
    have hvc := valid_compl hv
    have h1 := valid_card hv
    rw [ncard_A] at h1
    have h2 := valid_card hvc
    rw [Set.sdiff_sdiff_cancel_left hv.2.2] at h2
    have hdi : A h ∩ S0 = S0 := Set.inter_eq_right.mpr hv.2.2
    refine ⟨glue ![S0, S0, A h \ S0], ?_, ?_⟩
    · have := valid_glue (fun _ => A h) ![S0, S0, A h \ S0]
        (fun i => by fin_cases i <;> simpa using (by assumption)) ?_ ?_
      · exact this
      · simp; omega
      · simp [hdi]; omega
    · rw [ncard_prod]
      show S0.ncard + S0.ncard + (A h \ S0).ncard = _
      omega

lemma exists_valid_insert (h : ℕ) : ∀ x, x ∉ A h → ∃ T, Valid h (insert x (A h)) T := by
  induction h with
  | zero =>
    intro x hx
    have hx' : x = true := by
      revert hx; cases x <;> simp [A]
    subst hx'
    refine ⟨A 0, ⟨?_, ?_, Set.subset_insert _ _⟩⟩
    · show (M 0).Indep ({false} : Set Bool)
      rw [M_zero_indep]; simp
    · rw [M_zero_indep]
      apply (Set.ncard_le_ncard (t := ({true} : Set Bool)) ?_).trans (by simp)
      intro z hz; cases z <;> simp_all [A]
  | succ h ih =>
    rintro ⟨j, y⟩ hx
    have hy : y ∉ A h := hx
    obtain ⟨T0, hT0⟩ := ih y hy
    obtain ⟨S0, hv, hc⟩ := exists_valid_A h
    obtain ⟨k, hk⟩ := pow3 h
    have hcap : cap h = k + 1 := by unfold cap; omega
    have hcap1 : cap (h+1) = 3 * k + 2 := by unfold cap; rw [pow_succ]; omega
    have hvc := valid_compl hv
    have h1 := valid_card hv
    rw [ncard_A] at h1
    have h3 := valid_card hT0
    rw [Set.ncard_insert_of_notMem hy (Set.toFinite _), ncard_A] at h3
    have hdi : A h ∩ S0 = S0 := Set.inter_eq_right.mpr hv.2.2
    fin_cases j
    · have hX : insert ((0 : Fin 3), y) (A (h+1) : Set (Fin 3 × α h)) =
          glue ![insert y (A h), A h, A h] := by
        ext ⟨i, b⟩; fin_cases i <;> simp [glue, A]
      refine ⟨glue ![T0, S0, A h \ S0], ?_⟩
      show Valid (h+1) (insert ((0 : Fin 3), y) (A (h+1) : Set (Fin 3 × α h))) _
      rw [hX]
      refine valid_glue _ _ (fun i => by fin_cases i <;> simpa using (by assumption)) ?_ ?_
      · simp; omega
      · simp [hdi]; omega
    · have hX : insert ((1 : Fin 3), y) (A (h+1) : Set (Fin 3 × α h)) =
          glue ![A h, insert y (A h), A h] := by
        ext ⟨i, b⟩; fin_cases i <;> simp [glue, A]
      refine ⟨glue ![S0, T0, A h \ S0], ?_⟩
      show Valid (h+1) (insert ((1 : Fin 3), y) (A (h+1) : Set (Fin 3 × α h))) _
      rw [hX]
      refine valid_glue _ _ (fun i => by fin_cases i <;> simpa using (by assumption)) ?_ ?_
      · simp; omega
      · simp [hdi]; omega
    · have hX : insert ((2 : Fin 3), y) (A (h+1) : Set (Fin 3 × α h)) =
          glue ![A h, A h, insert y (A h)] := by
        ext ⟨i, b⟩; fin_cases i <;> simp [glue, A]
      refine ⟨glue ![S0, A h \ S0, T0], ?_⟩
      show Valid (h+1) (insert ((2 : Fin 3), y) (A (h+1) : Set (Fin 3 × α h))) _
      rw [hX]
      refine valid_glue _ _ (fun i => by fin_cases i <;> simpa using (by assumption)) ?_ ?_
      · simp; omega
      · simp [hdi]; omega

lemma valid_of_split {h : ℕ} {X I₁ I₂ : Set (α h)} (h1 : (M h).Indep I₁) (h2 : (M h).Indep I₂)
    (hd : Disjoint I₁ I₂) (hu : I₁ ∪ I₂ = X) : Valid h X I₁ := by
  refine ⟨h1, ?_, hu ▸ Set.subset_union_left⟩
  rw [← hu, Set.union_sdiff_left, hd.symm.sdiff_eq_left]; exact h2

lemma unionIndep_of_valid {h : ℕ} {X S : Set (α h)} (hv : Valid h X S) :
    OMA.S_mo_292217.IsUnionIndep (M h) X :=
  ⟨S, X \ S, hv.1, hv.2.1, Set.disjoint_sdiff_right, (Set.union_sdiff_cancel hv.2.2).symm⟩

end OMA.MO292217H

open OMA.MO292217H in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292217.main) := by
  rintro ⟨c, hc⟩
  obtain ⟨P, hP1, hP2⟩ := hc (α (c+1)) (M (c+1))
  obtain ⟨S0, hS0, -⟩ := exists_valid_A (c+1)
  have hA := unionIndep_of_valid hS0
  obtain ⟨p1, p2, pd, pu⟩ := hP1 _ hA
  obtain ⟨x, hx, hT⟩ := key (c+1) _ (valid_of_split p1 p2 pd pu)
  obtain ⟨T0, hT0⟩ := exists_valid_insert (c+1) x hx
  have hI := unionIndep_of_valid hT0
  obtain ⟨q1, q2, qd, qu⟩ := hP1 _ hI
  have hlow := hT _ (valid_of_split q1 q2 qd qu)
  have hsd : (symmDiff (A (c+1)) (insert x (A (c+1)))).ncard ≤ 2 := by
    calc _ ≤ ({x} : Set (α (c+1))).ncard := by
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          intro z hz
          rcases hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
          · exact absurd (Set.mem_insert_of_mem _ hz1) hz2
          · rcases hz1 with rfl | hz1
            · rfl
            · exact absurd hz1 hz2
      _ ≤ 2 := by simp
  have := (hP2 _ _ hA hI hsd).1
  omega
