import OMAStatements.S_mo_79646

open Set Filter Topology OMA.S_mo_79646

private theorem activeFace {ι : Type} [Fintype ι] [PartialOrder ι]
    {x : ι → ℝ} (hx : x ∈ frontier (polytope ι)) :
    (∃ i, x i = 0 ∨ x i = 1) ∨ ∃ i j, i < j ∧ x i = x j := by
  classical
  by_contra! h
  have hc : x ∈ closure (polytope ι) := hx.1
  have bounds (i : ι) : x i ∈ Icc 0 1 :=
    closure_minimal (fun y hy => hy.1 i)
      (isClosed_Icc.preimage (continuous_apply i)) hc
  have ordered (i j : ι) (hij : i ≤ j) : x i ≤ x j :=
    closure_minimal (t := {y : ι → ℝ | y i ≤ y j}) (fun y hy => hy.2 i j hij)
      (isClosed_le (continuous_apply i) (continuous_apply j)) hc
  have box : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i ∧ y i < 1 := by
    apply eventually_all.mpr
    intro i
    have hl : ∀ᶠ y in 𝓝 x, 0 < y i := (isOpen_lt continuous_const (continuous_apply i)).mem_nhds
      (lt_of_le_of_ne (bounds i).1 (Ne.symm (h.1 i).1))
    have hu : ∀ᶠ y in 𝓝 x, y i < 1 := (isOpen_lt (continuous_apply i) continuous_const).mem_nhds
      (lt_of_le_of_ne (bounds i).2 (h.1 i).2)
    exact hl.and hu
  have ord : ∀ᶠ y in 𝓝 x, ∀ i j, i < j → y i < y j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i < j
    · have ht : ∀ᶠ y in 𝓝 x, y i < y j :=
        (isOpen_lt (continuous_apply i) (continuous_apply j)).mem_nhds
          (lt_of_le_of_ne (ordered i j hij.le) (h.2 i j hij))
      exact ht.mono fun _ hy _ => hy
    · exact Filter.Eventually.of_forall fun _ ht => (hij ht).elim
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [box, ord] with y hy ho
  refine ⟨fun i => ⟨(hy i).1.le, (hy i).2.le⟩, fun i j hij => ?_⟩
  rcases hij.eq_or_lt with rfl | ht
  · rfl
  · exact (ho i j ht).le

/-- Two cube faces, or a second coordinate and one of three possible grid offsets. -/
private abbrev FaceCode (ι : Type) := Fin 2 ⊕ (ι × Fin 3)

private def recover {ι : Type} [DecidableEq ι] {k : ℕ} [NeZero k]
    (i : ι) (t : FaceCode ι) (rest : {j : ι // j ≠ i} → Fin k) (j : ι) : Fin k :=
  if h : j = i then
    Fin.ofNat k (match t with
      | .inl v => if v = 0 then 0 else k - 1
      | .inr (l,v) => if hl : l = i then 0 else (rest ⟨l,hl⟩).val + v.val - 1)
  else rest ⟨j,h⟩

private theorem upperBound {ι : Type} [Fintype ι] [PartialOrder ι]
    (d k : ℕ) (hd : Fintype.card ι = d + 1) (hk : 0 < k) :
    ({a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty}).ncard
      ≤ (2 * (d + 1) + 3 * (d + 1) ^ 2) * k ^ d := by
  classical
  let _ : NeZero k := ⟨hk.ne'⟩
  let Code := Σ i : ι, FaceCode ι × ({j : ι // j ≠ i} → Fin k)
  let decode : Code → (ι → Fin k) := fun ⟨i,t,b⟩ => recover i t b
  have cover : {a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty}
      ⊆ range decode := by
    rintro a ⟨x, hcell, hx⟩
    have pos : (0 : ℝ) < k := by exact_mod_cast hk
    have lo (i : ι) := (div_le_iff₀ pos).mp (hcell i).1
    have hi (i : ι) := (le_div_iff₀ pos).mp (hcell i).2
    have build (i : ι) (t : FaceCode ι)
        (v : recover i t (fun j => a j.val) i = a i) : a ∈ range decode := by
      refine ⟨⟨i,t, fun j => a j.val⟩, ?_⟩
      funext j
      by_cases hj : j = i
      · subst j; exact v
      · simp [decode, recover, hj]
    rcases activeFace hx with ⟨i, h | h⟩ | ⟨i,j,hij,he⟩
    · have hz := lo i
      rw [h, zero_mul] at hz
      have hz' : (a i).val = 0 := by exact_mod_cast (le_antisymm hz (Nat.cast_nonneg _))
      apply build i (.inl 0)
      apply Fin.ext
      simp [recover, hz']
    · have hz := hi i
      rw [h, one_mul] at hz
      have hle : k ≤ (a i).val + 1 := by exact_mod_cast hz
      have heq : k - 1 = (a i).val := by have := (a i).isLt; omega
      apply build i (.inl 1)
      apply Fin.ext
      simp [recover, heq]
    · have h1 : (a i).val ≤ (a j).val + 1 := by
        exact_mod_cast ((lo i).trans (he ▸ hi j))
      have h2 : (a j).val ≤ (a i).val + 1 := by
        exact_mod_cast ((lo j).trans (he ▸ hi i))
      let v : Fin 3 := ⟨(a i).val + 1 - (a j).val, by omega⟩
      apply build i (.inr (j,v))
      apply Fin.ext
      have recVal : (a j).val + v.val - 1 = (a i).val := by dsimp [v]; omega
      simp [recover, hij.ne', recVal]
  have restCard (i : ι) : Fintype.card {j : ι // j ≠ i} = d := by
    rw [Fintype.card_subtype_compl (fun j : ι => j = i), Fintype.card_subtype_eq, hd]
    omega
  calc
    _ ≤ (range decode).ncard := ncard_le_ncard cover
    _ ≤ Nat.card Code := by simpa using (ncard_image_le (f := decode) (s := univ))
    _ = _ := by
      rw [Nat.card_eq_fintype_card]
      simp [Code, FaceCode, Fintype.card_sigma, restCard, hd]
      ring

private theorem lowerBound {ι : Type} [Fintype ι] [PartialOrder ι]
    (d k : ℕ) (hd : Fintype.card ι = d + 1) (hk : 0 < k) :
    (k / (d + 1)) ^ (d + 1) ≤ ({a : ι → Fin k | cell a ⊆ polytope ι}).ncard := by
  classical
  let q := k / (d + 1)
  let below (i : ι) := Finset.univ.filter (fun j => j < i)
  let rank (i : ι) := (below i).card
  have rankLt (i : ι) : rank i < d + 1 := by
    rw [← hd, ← Finset.card_univ]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_of_subset (Finset.filter_subset _ _ ) |>.mpr
    exact ⟨i, by simp, by simp [below]⟩
  have rankMono {i j : ι} (h : i < j) : rank i < rank j := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_of_subset (show below i ⊆ below j from
      fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hz).2 h⟩) |>.mpr
    exact ⟨i, by simp [below,h], by simp [below]⟩
  have hq : (d+1) * q ≤ k := Nat.mul_div_le k (d+1)
  let pack (b : ι → Fin q) (i : ι) : Fin k :=
    ⟨rank i * q + (b i).val, by
      calc
        _ < (rank i + 1) * q := by rw [Nat.add_mul]; simpa using (b i).isLt
        _ ≤ (d+1)*q := Nat.mul_le_mul_right q (rankLt i)
        _ ≤ k := hq⟩
  have good (b : ι → Fin q) : cell (pack b) ⊆ polytope ι := by
    intro x hx
    have hpos : (0 : ℝ) < k := by exact_mod_cast hk
    constructor
    · intro i
      refine ⟨le_trans (by positivity) (hx i).1, (hx i).2.trans ?_⟩
      apply (div_le_iff₀ hpos).mpr
      rw [one_mul]
      exact_mod_cast (pack b i).isLt
    · intro i j hij
      rcases hij.eq_or_lt with rfl | h
      · rfl
      apply (hx i).2.trans (le_trans ?_ (hx j).1)
      apply div_le_div_of_nonneg_right _ hpos.le
      have sep : (pack b i).val + 1 ≤ (pack b j).val := by
        calc
          _ ≤ (rank i + 1)*q := by dsimp [pack]; rw [Nat.add_mul]; have := (b i).isLt; omega
          _ ≤ rank j * q := Nat.mul_le_mul_right q (rankMono h)
          _ ≤ _ := Nat.le_add_right _ _
      exact_mod_cast sep
  have inj : Function.Injective pack := by
    intro b c h
    funext i
    apply Fin.ext
    have he := congrArg Fin.val (congrFun h i)
    exact Nat.add_left_cancel he
  calc
    _ = Nat.card (ι → Fin q) := by simp [Nat.card_eq_fintype_card, hd, q]
    _ = (range pack).ncard := by
      simpa [← Set.image_univ] using (Set.ncard_image_of_injective univ inj).symm
    _ ≤ _ := ncard_le_ncard (by rintro _ ⟨b,rfl⟩; exact good b)

theorem OMA.solution : type_of% @OMA.S_mo_79646.main := by
  intro ι _ _ d k hd hk
  exact ⟨upperBound d k hd hk, lowerBound d k hd hk⟩
