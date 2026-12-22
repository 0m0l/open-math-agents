import OMAStatements.S_mo_236098

open Set Filter Cardinal
namespace OMA

lemma oma_thin {A : Set ℕ} (hA : A.Infinite) (f : ℕ → ℕ) :
    ∃ B ⊆ A, B.Infinite ∧ ((∃ k, ∀ x ∈ B, f x = k) ∨ Set.InjOn f B) := by
  classical
  by_cases h : ∃ k, (A ∩ f ⁻¹' {k}).Infinite
  · obtain ⟨k, hk⟩ := h
    exact ⟨_, inter_subset_left, hk, Or.inl ⟨k, fun x hx => hx.2⟩⟩
  · have hfin (k : ℕ) : (A ∩ f ⁻¹' {k}).Finite := not_infinite.mp (fun H => h ⟨k, H⟩)
    have hi : (f '' A).Infinite := by
      intro hf
      apply hA
      refine (hf.biUnion (fun k _ => hfin k)).subset ?_
      intro x hx
      exact mem_iUnion₂.mpr ⟨f x, mem_image_of_mem f hx, hx, rfl⟩
    have hex (y : f '' A) : ∃ x ∈ A, f x = y.val := y.property
    choose g hg he using hex
    refine ⟨range g, range_subset_iff.mpr hg, ?_, Or.inr ?_⟩
    · have : Infinite (f '' A) := hi.to_subtype
      exact infinite_range_of_injective (fun a b hab => Subtype.ext (by rw [← he a, ← he b, hab]))
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      exact congrArg g (Subtype.ext ((he a).symm.trans (hab.trans (he b))))

def oma_almost (A B : Set ℕ) : Prop := (A \ B).Finite

lemma oma_almost_trans {A B C : Set ℕ} (h : oma_almost A B) (k : oma_almost B C) : oma_almost A C := by
  classical
  refine (h.union k).subset ?_
  intro x hx
  exact if H : x ∈ B then Or.inr ⟨H, hx.2⟩ else Or.inl ⟨hx.1, H⟩

lemma oma_diag {ι : Type*} [LinearOrder ι] [Countable ι] (A : ι → Set ℕ)
    (hi : ∀ j, (A j).Infinite) (hd : ∀ i j, i < j → oma_almost (A j) (A i)) :
    ∃ B : Set ℕ, B.Infinite ∧ ∀ i, oma_almost B (A i) := by
  classical
  by_cases he : Nonempty ι
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    have hbound (n : ℕ) : ∃ j, ∀ k ≤ n, e k ≤ j := by
      induction n with
      | zero => exact ⟨e 0, fun k hk => by rw [Nat.le_zero.mp hk]⟩
      | succ n ih =>
        obtain ⟨j, hj⟩ := ih
        refine ⟨max j (e (n+1)), fun k hk => ?_⟩
        rcases eq_or_lt_of_le hk with rfl | hkn
        · exact le_max_right _ _
        · exact (hj k (Nat.lt_succ_iff.mp hkn)).trans (le_max_left _ _)
    have hx (n : ℕ) : ∃ x > n, ∀ k ≤ n, x ∈ A (e k) := by
      obtain ⟨j, hj⟩ := hbound n
      have hfin : (⋃ k ∈ Iic n, (A j \ A (e k))).Finite := by
        refine (finite_Iic n).biUnion ?_
        intro k hk
        rcases eq_or_lt_of_le (hj k hk) with hh | hh
        · simp [hh]
        · exact hd _ _ hh
      obtain ⟨x, hxx, hxn⟩ := ((hi j).sdiff hfin).exists_gt n
      refine ⟨x, hxn, fun k hk => ?_⟩
      by_contra hn
      exact hxx.2 (mem_iUnion₂.mpr ⟨k, hk, hxx.1, hn⟩)
    choose x hxn hx using hx
    refine ⟨range x, ?_, ?_⟩
    · intro hf
      obtain ⟨n, hn⟩ := hf.bddAbove
      exact (not_lt_of_ge (hn (mem_range_self n))) (hxn n)
    · intro i
      obtain ⟨k, rfl⟩ := he i
      refine ((finite_Iio k).image x).subset ?_
      rintro _ ⟨⟨n, rfl⟩, hn⟩
      exact ⟨n, lt_of_not_ge (fun H => hn (hx n k H)), rfl⟩
  · exact ⟨univ, infinite_univ, fun i => (he ⟨i⟩).elim⟩

abbrev OmaIndex := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType

lemma oma_index_countable (i : OmaIndex) : Countable (Iio i) :=
  ((Cardinal.countable_iff_lt_aleph_one _).mpr (Cardinal.mk_Iio_toType_ord_lt i)).to_subtype

lemma oma_functions (h : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ e : OmaIndex → (ℕ → ℕ), Function.Surjective e := by
  classical
  let g : (ℕ → ℕ) → Set ℕ := fun f => range (fun n => Nat.pair n (f n))
  have hg : Function.Injective g := by
    intro f f' hff
    funext n
    have hh : Nat.pair n (f n) ∈ g f' := hff ▸ mem_range_self n
    obtain ⟨m, hm⟩ := hh
    have hpair := congrArg Nat.unpair hm
    rw [Nat.unpair_pair, Nat.unpair_pair] at hpair
    obtain rfl : m = n := congrArg Prod.fst hpair
    exact (congrArg Prod.snd hpair).symm
  have hm : #(ℕ → ℕ) ≤ #OmaIndex := by
    calc
      _ ≤ #(Set ℕ) := Cardinal.mk_le_of_injective hg
      _ = Cardinal.continuum := Cardinal.mk_set_nat
      _ = Cardinal.aleph 1 := h
      _ = _ := by simp
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp hm
  exact ⟨Function.invFun emb, Function.invFun_surjective emb.injective⟩

def oma_sel (U : Ultrafilter ℕ) : Prop := ∀ f : ℕ → ℕ,
  ∃ B ∈ U, (∃ k, ∀ x ∈ B, f x = k) ∨ Set.InjOn f B

lemma oma_tower_filter {ι : Type*} [LinearOrder ι] [Nonempty ι] (e : ι → (ℕ → ℕ))
    (he : Function.Surjective e) (A : ι → Set ℕ)
    (hi : ∀ i, (A i).Infinite) (hd : ∀ i j, i < j → oma_almost (A j) (A i))
    (hs : ∀ i, (∃ k, ∀ x ∈ A i, e i x = k) ∨ Set.InjOn (e i) (A i)) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧ oma_sel U := by
  classical
  let F : Filter ℕ := {
    sets := {s | ∃ i, oma_almost (A i) s}
    univ_sets := ⟨Classical.arbitrary ι, by simp [oma_almost]⟩
    sets_of_superset := by
      rintro s t ⟨i, hi⟩ hst
      exact ⟨i, hi.subset (fun x hx => ⟨hx.1, fun h => hx.2 (hst h)⟩)⟩
    inter_sets := by
      rintro s t ⟨i, hi⟩ ⟨j, hj⟩
      have H (k l : ι) (hkl : k ≤ l) (u : Set ℕ) (hh : oma_almost (A k) u) : oma_almost (A l) u := by
        rcases eq_or_lt_of_le hkl with rfl | hlt
        · exact hh
        · exact oma_almost_trans (hd k l hlt) hh
      refine ⟨max i j, ((H i (max i j) (le_max_left i j) s hi).union (H j (max i j) (le_max_right i j) t hj)).subset ?_⟩
      intro x hx
      by_cases hxs : x ∈ s
      · exact Or.inr ⟨hx.1, fun hxt => hx.2 ⟨hxs, hxt⟩⟩
      · exact Or.inl ⟨hx.1, hxs⟩ }
  have hnot : ∅ ∉ F := by
    rintro ⟨i, h⟩
    exact hi i (by simpa [oma_almost] using h)
  have hlarge (i : ι) : A i ∈ F := ⟨i, by simp [oma_almost]⟩
  have hdec (s : Set ℕ) : s ∈ F ∨ sᶜ ∈ F := by
    let f : ℕ → ℕ := fun x => if x ∈ s then 1 else 0
    obtain ⟨i, hif⟩ := he f
    have hh := hs i
    rw [hif] at hh
    have hconst : ∃ k, ∀ x ∈ A i, f x = k := by
      rcases hh with hh | hh
      · exact hh
      · exfalso
        have hr : f '' A i ⊆ ({0,1} : Set ℕ) := by
          rintro _ ⟨x, hx, rfl⟩
          by_cases H : x ∈ s <;> simp [f, H]
        have hfin : ({0,1} : Set ℕ).Finite := (finite_singleton 1).insert 0
        exact hi i ((hfin.subset hr).of_finite_image hh)
    obtain ⟨k, hk⟩ := hconst
    by_cases h0 : k = 0
    · right
      refine mem_of_superset (hlarge i) (fun x hx => ?_)
      simpa [f, h0] using hk x hx
    · left
      refine mem_of_superset (hlarge i) (fun x hx => ?_)
      by_contra hn
      exact h0 ((hk x hx).symm.trans (by simp [f, hn]))
  let U := Ultrafilter.ofComplNotMemIff F (fun s => ⟨fun h => (hdec s).resolve_right h,
    fun hs hc => hnot (by simpa using inter_mem hs hc)⟩)
  refine ⟨U, ?_, ?_⟩
  · intro s h
    exact ⟨Classical.arbitrary ι, (Filter.mem_cofinite.mp h).subset (fun x hx => hx.2)⟩
  · intro f
    obtain ⟨i, rfl⟩ := he f
    exact ⟨A i, hlarge i, hs i⟩

lemma oma_tower (e : OmaIndex → (ℕ → ℕ)) :
    ∃ A : OmaIndex → Set ℕ, (∀ i, (A i).Infinite) ∧
      (∀ i j, i < j → oma_almost (A j) (A i)) ∧
      ∀ i, (∃ k, ∀ x ∈ A i, e i x = k) ∨ Set.InjOn (e i) (A i) := by
  classical
  let P (i : OmaIndex) (a : Iio i → Set ℕ) (B : Set ℕ) :=
    (B.Infinite ∧ (∀ j, oma_almost B (a j))) ∧
      ((∃ k, ∀ x ∈ B, e i x = k) ∨ Set.InjOn (e i) B)
  have step (i : OmaIndex) (a : Iio i → Set ℕ) (hi : ∀ j, (a j).Infinite)
      (hd : ∀ j k, j < k → oma_almost (a k) (a j)) : ∃ B, P i a B := by
    have := oma_index_countable i
    obtain ⟨B, hB, hBd⟩ := oma_diag a hi hd
    obtain ⟨C, hCB, hC, hc⟩ := oma_thin hB (e i)
    exact ⟨C, ⟨hC, fun j => (hBd j).subset (fun x hx => ⟨hCB hx.1, hx.2⟩)⟩, hc⟩
  let F (i : OmaIndex) (a : ∀ j : OmaIndex, j < i → Set ℕ) : Set ℕ :=
    if h : ∃ B, P i (fun j => a j.val j.property) B then Classical.choose h else ∅
  let hw : WellFounded ((· < ·) : OmaIndex → OmaIndex → Prop) := wellFounded_lt
  let A : OmaIndex → Set ℕ := hw.fix F
  have H (i : OmaIndex) : P i (fun j => A j.val) (A i) := by
    induction i using hw.induction with
    | _ i ih =>
      have H' : ∃ B, P i (fun j => A j.val) B := step i _
        (fun j => (ih j.val j.property).1.1)
        (fun j k hjk => (ih k.val k.property).1.2 ⟨j.val, hjk⟩)
      have ha : A i = F i (fun j _ => A j) := hw.fix_eq F i
      rw [ha]
      simpa only [F, dif_pos H'] using Classical.choose_spec H'
  exact ⟨A, fun i => (H i).1.1, fun i j hij => (H j).1.2 ⟨i,hij⟩, fun i => (H i).2⟩

lemma oma_ch_sel (h : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧ oma_sel U := by
  obtain ⟨e, he⟩ := oma_functions h
  have : Nonempty OmaIndex := by
    obtain ⟨i, _⟩ := he id
    exact ⟨i⟩
  obtain ⟨A, hi, hd, hs⟩ := oma_tower e
  exact oma_tower_filter e he A hi hd hs

lemma oma_sel_any {β : Type*} {U : Ultrafilter ℕ} (h : oma_sel U) (f : ℕ → β) :
    ∃ B ∈ U, (∃ k, ∀ x ∈ B, f x = k) ∨ Set.InjOn f B := by
  let g : ℕ → ℕ := Function.invFun f ∘ f
  have hg (n : ℕ) : f (g n) = f n := Function.invFun_eq ⟨n, rfl⟩
  obtain ⟨B, hB, hh | hh⟩ := h g
  · obtain ⟨k, hk⟩ := hh
    exact ⟨B, hB, Or.inl ⟨f k, fun x hx => (hg x).symm.trans (congrArg f (hk x hx))⟩⟩
  · exact ⟨B, hB, Or.inr (fun x hx y hy hxy => hh hx hy (congrArg (Function.invFun f) hxy))⟩

lemma oma_pseudo {U : Ultrafilter ℕ} (hU : oma_sel U) (A : ℕ → Set ℕ)
    (hA : ∀ n, A n ∈ U) : ∃ B ∈ U, ∀ n, oma_almost B (A n) := by
  classical
  let T : Set ℕ := {x | ∀ n, x ∈ A n}
  by_cases hT : T ∈ U
  · exact ⟨T, hT, fun n => (finite_empty : (∅ : Set ℕ).Finite).subset (fun x hx => (hx.2 (hx.1 n)).elim)⟩
  · let f (x : ℕ) := if h : ∃ n, x ∉ A n then Nat.find h else 0
    have hx (x : ℕ) (hx : x ∈ Tᶜ) : ∃ n, x ∉ A n := not_forall.mp hx
    obtain ⟨B, hB, hh⟩ := hU f
    have hBT : B ∩ Tᶜ ∈ U := inter_mem hB (Ultrafilter.compl_mem_iff_notMem.mpr hT)
    rcases hh with ⟨k, hk⟩ | hinj
    · obtain ⟨x, hxb, hxa⟩ := Ultrafilter.nonempty_of_mem (inter_mem hBT (hA k))
      have hbad : x ∉ A (f x) := by simpa only [f, dif_pos (hx x hxb.2)] using Nat.find_spec (hx x hxb.2)
      exact (hbad ((hk x hxb.1).symm ▸ hxa)).elim
    · refine ⟨B ∩ Tᶜ, hBT, fun n => ?_⟩
      have hfin : (f '' ((B ∩ Tᶜ) \ A n)).Finite := by
        refine (finite_Iic n).subset ?_
        rintro _ ⟨x, hxs, rfl⟩
        simpa only [f, dif_pos (hx x hxs.1.2), mem_Iic] using Nat.find_min' (hx x hxs.1.2) hxs.2
      exact hfin.of_finite_image (hinj.mono (fun x hx => hx.1.1))

lemma oma_image_pseudo {U : Ultrafilter ℕ} (hU : oma_sel U) (f : ℕ → ℕ)
    (A : ℕ → Set ℕ) (hA : ∀ n, A n ∈ U.map f) : ∃ B ∈ U.map f, ∀ n, oma_almost B (A n) := by
  obtain ⟨B, hB, h⟩ := oma_pseudo hU (fun n => f ⁻¹' A n) (fun n => Ultrafilter.mem_map.mp (hA n))
  refine ⟨f '' B, Ultrafilter.mem_map.mpr (mem_of_superset hB (fun x hx => mem_image_of_mem f hx)), fun n => ?_⟩
  exact ((h n).image f).subset (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hy.1
    exact ⟨x, ⟨hx, hy.2⟩, rfl⟩)

lemma oma_fin_not_mem {α : Type*} {U : Ultrafilter α} (hU : (U : Filter α) ≤ cofinite)
    {s : Set α} (h : s.Finite) : s ∉ U :=
  Ultrafilter.compl_mem_iff_notMem.mp (hU (Filter.mem_cofinite.mpr (by simpa using h)))

lemma oma_disjoint {U : Ultrafilter ℕ} (hU : oma_sel U) (f : ℕ → ℕ → ℕ) (C : Set ℕ)
    (hfree : ∀ i ∈ C, ((U.map (f i) : Ultrafilter ℕ) : Filter ℕ) ≤ cofinite)
    (huniq : Set.InjOn (fun i => U.map (f i)) C) :
    ∃ D : ℕ → Set ℕ, (∀ i ∈ C, D i ∈ U.map (f i)) ∧ ∀ i j : ℕ, i ∈ C → j ∈ C → i ≠ j → Disjoint (D i) (D j) := by
  classical
  let V := fun i => U.map (f i)
  have hex (i j : ℕ) : ∃ s ∈ V i, V i ≠ V j → sᶜ ∈ V j := by
    by_cases hij : V i = V j
    · exact ⟨univ, univ_mem, fun h => (h hij).elim⟩
    · have hle : ¬ (V j : Filter ℕ) ≤ (V i : Filter ℕ) := fun h => hij (Ultrafilter.eq_of_le h).symm
      change ¬ (∀ ⦃s : Set ℕ⦄, s ∈ V i → s ∈ V j) at hle
      obtain ⟨s, h⟩ := not_forall.mp hle
      obtain ⟨hs, hs'⟩ := Classical.not_imp.mp h
      exact ⟨s, hs, fun _ => Ultrafilter.compl_mem_iff_notMem.mpr hs'⟩
  choose S hS hSc using hex
  have hB (i : ℕ) : ∃ B ∈ V i, ∀ j, oma_almost B (S i j) := oma_image_pseudo hU (f i) (S i) (hS i)
  choose B hB hdiff using hB
  have hsmall (i j : ℕ) (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) : (B i)ᶜ ∈ V j := by
    apply Ultrafilter.compl_mem_iff_notMem.mpr
    intro hb
    have hc := hSc i j (fun h => hij (huniq hi hj h))
    have hm : B i \ S i j ∈ V j := inter_mem hb hc
    exact oma_fin_not_mem (hfree j hj) (hdiff i j) hm
  let D (i : ℕ) : Set ℕ := B i ∩ {x | ∀ j < i, j ∈ C → x ∉ B j}
  refine ⟨D, ?_, ?_⟩
  · intro i hi
    have hm (n : ℕ) (hn : n ≤ i) : {x | ∀ j < n, j ∈ C → x ∉ B j} ∈ V i := by
      induction n with
      | zero => exact mem_of_superset (hB i) (by intro x hx j hj; omega)
      | succ n ih =>
        have hn' : n < i := Nat.lt_of_succ_le hn
        have hprev := ih (Nat.le_of_lt hn')
        by_cases hnC : n ∈ C
        · refine mem_of_superset (inter_mem hprev (hsmall n i hnC hi hn'.ne)) ?_
          intro x hx j hj hjC
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact hx.1 j h hjC
          · exact hx.2
        · refine mem_of_superset hprev ?_
          intro x hx j hj hjC
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact hx j h hjC
          · exact (hnC hjC).elim
    exact inter_mem (hB i) (hm i le_rfl)
  · intro i j hi hj hij
    rw [Set.disjoint_left]
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h | h
    · exact hy.2 i h hi hx.1
    · exact hx.2 j h hj hy.1

noncomputable def oma_square (U : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  U.bind (fun i => U.map (Prod.mk i))

lemma oma_mem_square {U : Ultrafilter ℕ} {A : Set (ℕ × ℕ)} :
    A ∈ oma_square U ↔ {i | {j | (i,j) ∈ A} ∈ U} ∈ U := Iff.rfl

lemma oma_proj (U : Ultrafilter ℕ) : (oma_square U).map Prod.fst = U := by
  apply Ultrafilter.eq_of_le
  intro s hs
  apply Ultrafilter.mem_map.mpr
  apply oma_mem_square.mpr
  exact mem_of_superset hs (fun i hi => mem_of_superset univ_mem (fun _ _ => hi))

lemma oma_map_eq {α β : Type*} {U : Ultrafilter α} {f g : α → β} {A : Set α}
    (hA : A ∈ U) (h : ∀ x ∈ A, f x = g x) : U.map f = U.map g := by
  apply Ultrafilter.eq_of_le
  intro s hs
  apply Ultrafilter.mem_map.mpr
  exact mem_of_superset (inter_mem hA (Ultrafilter.mem_map.mp hs)) (fun x hx => by
    change f x ∈ s
    rw [h x hx.1]
    exact hx.2)

lemma oma_map_free {α β : Type*} {U : Ultrafilter α} (hU : (U : Filter α) ≤ cofinite)
    (f : α → β) {A : Set α} (hA : A ∈ U) (hi : Set.InjOn f A) :
    ((U.map f : Ultrafilter β) : Filter β) ≤ cofinite := by
  intro s hs
  apply Ultrafilter.mem_map.mpr
  have hh : (A ∩ f ⁻¹' sᶜ).Finite := by
    have him : (f '' (A ∩ f ⁻¹' sᶜ)).Finite := (Filter.mem_cofinite.mp hs).subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2)
    exact him.of_finite_image (hi.mono inter_subset_left)
  have hc : (A ∩ f ⁻¹' sᶜ)ᶜ ∈ U := hU (Filter.mem_cofinite.mpr (by rwa [compl_compl]))
  refine mem_of_superset (inter_mem hA hc) ?_
  intro x hx
  by_contra h
  exact hx.2 ⟨hx.1, h⟩

lemma oma_square_free {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) :
    (oma_square U : Filter (ℕ × ℕ)) ≤ cofinite := by
  intro s hs
  rw [show s ∈ (oma_square U : Filter (ℕ × ℕ)) ↔ s ∈ oma_square U from Iff.rfl, oma_mem_square]
  refine mem_of_superset univ_mem (fun i _ => hU (Filter.mem_cofinite.mpr ?_))
  have hinj : Function.Injective (Prod.mk i : ℕ → ℕ × ℕ) := fun _ _ h => congrArg Prod.snd h
  have hh : (Prod.mk i ⁻¹' sᶜ).Finite := (Filter.mem_cofinite.mp hs).preimage hinj.injOn
  exact hh

lemma oma_sel_map {U : Ultrafilter ℕ} (hU : oma_sel U) (f : ℕ → ℕ) : oma_sel (U.map f) := by
  intro g
  obtain ⟨A, hA, hh⟩ := hU (g ∘ f)
  refine ⟨f '' A, Ultrafilter.mem_map.mpr (mem_of_superset hA (fun x hx => mem_image_of_mem _ hx)), ?_⟩
  rcases hh with ⟨k, hk⟩ | hi
  · exact Or.inl ⟨k, by rintro _ ⟨x, hx, rfl⟩; exact hk x hx⟩
  · apply Or.inr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact congrArg f (hi hx hy he)

lemma oma_no_proj_select {U : Ultrafilter ℕ}
    (hf : ∀ (s : Set ℕ), s.Finite → s ∉ U) {A : Set (ℕ × ℕ)} (hA : A ∈ oma_square U) :
    ¬ ((∃ k : ℕ, ∀ x ∈ A, x.1 = k) ∨ Set.InjOn Prod.fst A) := by
  have hA' := oma_mem_square.mp hA
  rintro (⟨k, hk⟩ | hinj)
  · apply hf {k} (finite_singleton k)
    refine mem_of_superset hA' ?_
    intro i hi
    obtain ⟨j, hj⟩ := Ultrafilter.nonempty_of_mem hi
    exact hk (i,j) hj
  · obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem hA'
    obtain ⟨j, hj⟩ := Ultrafilter.nonempty_of_mem hi
    apply hf {j} (finite_singleton j)
    refine mem_of_superset hi (fun k hk => ?_)
    exact congrArg Prod.snd (hinj hk hj rfl)

lemma oma_row_image {U : Ultrafilter ℕ} (f : ℕ × ℕ → ℕ) (g : ℕ → Ultrafilter ℕ)
    {C : Set ℕ} (hC : C ∈ U) (h : ∀ i ∈ C, U.map (fun j => f (i,j)) = g i) :
    (oma_square U).map f = U.bind g := by
  apply Ultrafilter.eq_of_le
  intro s hs
  apply Ultrafilter.mem_map.mpr
  apply oma_mem_square.mpr
  change {i | s ∈ g i} ∈ U at hs
  refine mem_of_superset (inter_mem hC hs) (fun i hi => ?_)
  have hm : s ∈ U.map (fun j => f (i,j)) := (h i hi.1).symm ▸ hi.2
  exact Ultrafilter.mem_map.mp hm

lemma oma_inverse {α β : Type*} [Nonempty α] {U : Ultrafilter α} {f : α → β}
    {A : Set α} (hA : A ∈ U) (hi : Set.InjOn f A) : ∃ g : β → α, (U.map f).map g = U := by
  refine ⟨Function.invFunOn f A, ?_⟩
  rw [Ultrafilter.map_map, ← Ultrafilter.map_id U]
  exact oma_map_eq hA (fun x hx => hi.leftInvOn_invFunOn hx)

lemma oma_classify {U : Ultrafilter ℕ} (hs : oma_sel U) (hf : (U : Filter ℕ) ≤ cofinite)
    (f : ℕ × ℕ → ℕ) : (∃ g : ℕ → ℕ, U.map g = (oma_square U).map f) ∨
      ∃ g : ℕ → ℕ × ℕ, ((oma_square U).map f).map g = oma_square U := by
  classical
  let r (i j : ℕ) := f (i,j)
  let V (i : ℕ) := U.map (r i)
  obtain ⟨C, hC, hc | hc⟩ := oma_sel_any hs V
  · obtain ⟨v, hv⟩ := hc
    obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem hC
    have hh := oma_row_image f (fun _ => v) hC hv
    have hv' : U.bind (fun _ => v) = v := by
      apply Ultrafilter.eq_of_le
      intro s h
      change {i : ℕ | s ∈ v} ∈ U
      exact mem_of_superset univ_mem (fun _ _ => h)
    exact Or.inl ⟨r i, (hv i hi).trans (hv'.symm.trans hh.symm)⟩
  · have hrow (i : ℕ) := hs (r i)
    choose B hB hb using hrow
    let K : Set ℕ := {i | ∃ k, ∀ j ∈ B i, r i j = k}
    by_cases hK : K ∈ U
    · have hex (i : ℕ) : ∃ k, i ∈ K → ∀ j ∈ B i, r i j = k := by
        by_cases h : i ∈ K
        · obtain ⟨k, hk⟩ := h
          exact ⟨k, fun _ => hk⟩
        · exact ⟨0, fun hh => (h hh).elim⟩
      choose g hg using hex
      let A : Set (ℕ × ℕ) := {p | p.1 ∈ K ∧ p.2 ∈ B p.1}
      have ha : A ∈ oma_square U := oma_mem_square.mpr (mem_of_superset hK (fun i hi =>
        mem_of_superset (hB i) (fun j hj => ⟨hi,hj⟩)))
      have heq := oma_map_eq (f := f) (g := g ∘ Prod.fst) ha (fun p hp => hg p.1 hp.1 p.2 hp.2)
      rw [← Ultrafilter.map_map, oma_proj] at heq
      exact Or.inl ⟨g, heq.symm⟩
    · let E := C ∩ Kᶜ
      have hE : E ∈ U := inter_mem hC (Ultrafilter.compl_mem_iff_notMem.mpr hK)
      have hi (i : ℕ) (h : i ∈ E) : Set.InjOn (r i) (B i) := (hb i).resolve_left h.2
      obtain ⟨D, hD, hd⟩ := oma_disjoint hs r E (fun i hi' => oma_map_free hf _ (hB i) (hi i hi'))
        (hc.mono inter_subset_left)
      let A : Set (ℕ × ℕ) := {p | p.1 ∈ E ∧ p.2 ∈ B p.1 ∧ f p ∈ D p.1}
      have hA : A ∈ oma_square U := by
        apply oma_mem_square.mpr
        refine mem_of_superset hE (fun i hi' => ?_)
        exact mem_of_superset (inter_mem (hB i) (Ultrafilter.mem_map.mp (hD i hi'))) (fun j hj => ⟨hi', hj⟩)
      apply Or.inr
      refine oma_inverse hA ?_
      rintro ⟨i,j⟩ (hi' : i ∈ E ∧ j ∈ B i ∧ f (i,j) ∈ D i) ⟨k,l⟩ (hk : k ∈ E ∧ l ∈ B k ∧ f (k,l) ∈ D k) heq
      have hik : i = k := by
        by_contra hn
        exact Set.disjoint_left.mp (hd i k hi'.1 hk.1 hn) hi'.2.2 (heq.symm ▸ hk.2.2)
      subst k
      exact congrArg (Prod.mk i) (hi i hi'.1 hi'.2.1 hk.2.1 heq)

open OMA.S_mo_236098

lemma oma_finish (U : OmegaStar) (hs : oma_sel U.val) :
    ∃ V : OmegaStar, StrictlyReduces 1 U V ∧
      ¬ (∃ W : OmegaStar, StrictlyReduces 1 U W ∧ StrictlyReduces 1 W V) := by
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let V : OmegaStar := ⟨(oma_square U.val).map e,
    oma_map_free (oma_square_free U.property) e (A := univ) univ_mem e.injective.injOn⟩
  have hr : Reduces 1 U V := by
    refine ⟨Prod.fst ∘ e.symm, trivial, ?_⟩
    change ((oma_square U.val).map e).map (Prod.fst ∘ e.symm) = U.val
    rw [Ultrafilter.map_map, show (Prod.fst ∘ e.symm) ∘ e = Prod.fst from by funext x; simp, oma_proj]
  have hn : ¬ oma_sel V.val := by
    intro h
    obtain ⟨A, hA, hh⟩ := h (Prod.fst ∘ e.symm)
    apply oma_no_proj_select (fun s hf => oma_fin_not_mem U.property hf) (Ultrafilter.mem_map.mp hA)
    rcases hh with ⟨k,hk⟩ | hi
    · exact Or.inl ⟨k, fun x hx => by simpa using hk (e x) hx⟩
    · apply Or.inr
      intro x hx y hy he
      apply e.injective
      exact hi hx hy (by simpa using he)
  refine ⟨V, ⟨hr, ?_⟩, ?_⟩
  · rintro ⟨f, _, hf⟩
    exact hn (hf ▸ oma_sel_map hs f)
  · rintro ⟨W, hUW, ⟨⟨f, _, hWV⟩, hVW⟩⟩
    have hh : (oma_square U.val).map (f ∘ e) = W.val := (Ultrafilter.map_map _ _ _).symm.trans hWV
    rcases oma_classify hs U.property (f ∘ e) with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact hUW.2 ⟨g, trivial, hg.trans hh⟩
    · apply hVW
      refine ⟨e ∘ g, trivial, ?_⟩
      rw [← Ultrafilter.map_map, ← hh, hg]

end OMA

open OMA.S_mo_236098 in
theorem OMA.solution : type_of% @OMA.S_mo_236098.main := by
  intro h
  obtain ⟨U, hU, hs⟩ := OMA.oma_ch_sel h
  let u : OmegaStar := ⟨U, hU⟩
  obtain ⟨v, hr, hn⟩ := OMA.oma_finish u hs
  exact ⟨1, Or.inl rfl, u, v, hr, hn⟩