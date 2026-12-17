import OMAStatements.S_mo_77907

namespace OMA.S_mo_77907
open Finset

theorem le_cN {V C : Type*} [Fintype V] (f : V → V → C) (c : C) (S : Finset V)
    (h : Mono f c S) : S.card ≤ cliqueNumber f c := by
  classical
  unfold cliqueNumber
  convert Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ S, h⟩)

theorem cN_le {V C : Type*} [Fintype V] (f : V → V → C) (c : C) (n : ℕ)
    (h : ∀ S, Mono f c S → S.card ≤ n) : cliqueNumber f c ≤ n := by
  classical
  unfold cliqueNumber
  apply Finset.sup_le
  intro S hS
  exact h S (Finset.mem_filter.1 hS).2

theorem cN_ex {V C : Type*} [Fintype V] (f : V → V → C) (c : C) :
    ∃ S, Mono f c S ∧ S.card = cliqueNumber f c := by
  classical
  have hne : ((Finset.univ : Finset (Finset V)).filter (Mono f c)).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => by simp at hx⟩⟩
  obtain ⟨S, hS, he⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨S, (Finset.mem_filter.1 hS).2, ?_⟩
  apply le_antisymm (le_cN f c S (Finset.mem_filter.1 hS).2)
  apply cN_le
  intro T hT
  rw [← he]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ T, hT⟩)

theorem two_bound {V : Type*} [DecidableEq V] (red : V → V → Prop) [DecidableRel red]
    (hs : ∀ x y, red x y → red y x) :
    ∀ a b (T : Finset V),
      (∀ S ⊆ T, PairwiseOn red S → S.card ≤ a) →
      (∀ S ⊆ T, PairwiseOn (fun x y => ¬ red x y) S → S.card ≤ b) → T.card ≤ two a b := by
  intro a b
  induction a, b using two.induct with
  | case1 b =>
    intro T ha _
    rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    · have := ha {v} (by simpa using hv) (fun x hx y hy hxy => by simp_all)
      simp at this
  | case2 a =>
    intro T _ hb
    rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    · have := hb {v} (by simpa using hv) (fun x hx y hy hxy => by simp_all)
      simp at this
  | case3 a b ih1 ih2 =>
    intro T ha hb
    rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    set R := T.filter (fun u => u ≠ v ∧ red v u)
    set B := T.filter (fun u => u ≠ v ∧ ¬ red v u)
    have hcov : T ⊆ insert v (R ∪ B) := by
      intro u hu
      by_cases huv : u = v
      · simp [huv]
      · by_cases hr : red v u
        · simp [R, hu, huv, hr]
        · simp [B, hu, huv, hr]
    have hR : R.card ≤ two a (b+1) := by
      apply ih1
      · intro S hS hp
        have hvS : v ∉ S := fun h => by simpa [R] using hS h
        have := ha (insert v S) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hv
          · exact (Finset.mem_filter.1 (hS hx)).1) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.1 hx with hx | hx <;>
          rcases Finset.mem_insert.1 hy with hy | hy
          · exact absurd (hx.trans hy.symm) hxy
          · rw [hx]; exact (Finset.mem_filter.1 (hS hy)).2.2
          · rw [hy]; exact hs _ _ (Finset.mem_filter.1 (hS hx)).2.2
          · exact hp x hx y hy hxy)
        rw [Finset.card_insert_of_notMem hvS] at this
        omega
      · intro S hS hp
        exact hb S (hS.trans (Finset.filter_subset _ _)) hp
    have hB : B.card ≤ two (a+1) b := by
      apply ih2
      · intro S hS hp
        exact ha S (hS.trans (Finset.filter_subset _ _)) hp
      · intro S hS hp
        have hvS : v ∉ S := fun h => by simpa [B] using hS h
        have := hb (insert v S) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hv
          · exact (Finset.mem_filter.1 (hS hx)).1) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.1 hx with hx | hx <;>
          rcases Finset.mem_insert.1 hy with hy | hy
          · exact absurd (hx.trans hy.symm) hxy
          · rw [hx]; exact (Finset.mem_filter.1 (hS hy)).2.2
          · rw [hy]; exact fun h => (Finset.mem_filter.1 (hS hx)).2.2 (hs _ _ h)
          · exact hp x hx y hy hxy)
        rw [Finset.card_insert_of_notMem hvS] at this
        omega
    have := Finset.card_le_card hcov
    have h2 := Finset.card_insert_le v (R ∪ B)
    have h3 := Finset.card_union_le R B
    rw [two]
    omega

theorem bucket_bound {V C : Type*} [DecidableEq V] [DecidableEq C] (f : V → V → C)
    (hf : ∀ x y, f x y = f y x) (s : ℕ) (hs : ∀ c T, Mono f c T → T.card ≤ s) :
    ∀ q (Q : Finset C) (T : Finset V), Q.card = q →
      PairwiseOn (fun x y => f x y ∈ Q) T → T.card ≤ bucketBound q s := by
  intro q
  induction q with
  | zero =>
    intro Q T hQ hT
    rw [Finset.card_eq_zero] at hQ
    subst hQ
    show T.card ≤ 1
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra h
    simpa using hT x hx y hy h
  | succ q ih =>
    intro Q T hQ hT
    obtain ⟨c, hc⟩ : Q.Nonempty := by rw [← Finset.card_pos]; omega
    show T.card ≤ two s (bucketBound q s)
    apply two_bound (fun x y => f x y = c) (fun x y h => by rw [hf]; exact h)
    · intro S _ hp
      exact hs c S hp
    · intro S hS hp
      apply ih (Q.erase c) S (by rw [Finset.card_erase_of_mem hc]; omega)
      intro x hx y hy hxy
      exact Finset.mem_erase.2 ⟨hp x hx y hy hxy, hT x (hS hx) y (hS hy) hxy⟩

theorem base_tri : ∀ x y z : Fin 16, x ≠ y → x ≠ z → y ≠ z →
    ¬ (base x y = base x z ∧ base x y = base y z) := by decide

theorem base_mono : ∀ c T, Mono base c T → T.card ≤ 2 := by
  intro c T hT
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
  exact base_tri x y z hxy hxz hyz
    ⟨(hT x hx y hy hxy).trans (hT x hx z hz hxz).symm,
     (hT x hx y hy hxy).trans (hT y hy z hz hyz).symm⟩

theorem base_symm : ∀ x y : Fin 16, base x y = base y x := by decide

theorem cN_prod {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (f : V → V → C) (g : W → W → C) (c : C) :
    cliqueNumber (productColor f g) c = cliqueNumber f c * cliqueNumber g c := by
  classical
  apply le_antisymm
  · apply cN_le
    intro T hT
    have h1 := Finset.card_le_mul_card_image T (cliqueNumber g c) (f := Prod.fst) (by
      intro a _
      rw [← Finset.card_image_of_injOn (f := Prod.snd)]
      · apply le_cN
        intro x hx y hy hxy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        rw [Finset.mem_filter] at hp hq
        have hpq : p ≠ q := fun h => hxy (by rw [h])
        have := hT p hp.1 q hq.1 hpq
        simpa [productColor, hp.2, hq.2] using this
      · intro p hp q hq h
        rw [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) h)
    have h2 : (T.image Prod.fst).card ≤ cliqueNumber f c := by
      apply le_cN
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      have hpq : p ≠ q := fun h => hxy (by rw [h])
      have := hT p hp q hq hpq
      simpa [productColor, hxy] using this
    calc T.card ≤ cliqueNumber g c * (T.image Prod.fst).card := h1
      _ ≤ cliqueNumber g c * cliqueNumber f c := Nat.mul_le_mul_left _ h2
      _ = _ := Nat.mul_comm _ _
  · obtain ⟨A, hA, hA'⟩ := cN_ex f c
    obtain ⟨B, hB, hB'⟩ := cN_ex g c
    rw [← hA', ← hB', ← Finset.card_product]
    apply le_cN
    intro x hx y hy hxy
    rw [Finset.mem_product] at hx hy
    unfold productColor
    by_cases h : x.1 = y.1
    · rw [if_pos h]
      exact hB _ hx.2 _ hy.2 (fun h' => hxy (Prod.ext h h'))
    · rw [if_neg h]
      exact hA _ hx.1 _ hy.1 h

theorem cN_pow {V C : Type*} [Fintype V] [DecidableEq V] (h : V → V → C) (d c : C) :
    ∀ t, cliqueNumber (powerColor h d t) c = cliqueNumber h c ^ t := by
  intro t
  induction t with
  | zero =>
    rw [pow_zero]
    apply le_antisymm
    · apply cN_le
      intro S _
      rw [Finset.card_le_one]
      intro x _ y _
      rfl
    · have := le_cN (powerColor h d 0) c ({(PUnit.unit : Words V 0)}) (by
        intro x hx y hy hxy
        exact absurd rfl hxy)
      exact le_trans (le_of_eq rfl) this
  | succ t ih =>
    show cliqueNumber (productColor h (powerColor h d t)) c = _
    rw [cN_prod, ih, pow_succ, mul_comm]

theorem pow_symm {V C : Type*} [DecidableEq V] (h : V → V → C) (d : C)
    (hs : ∀ x y, h x y = h y x) :
    ∀ t x y, powerColor h d t x y = powerColor h d t y x := by
  intro t
  induction t with
  | zero => intro x y; rfl
  | succ t ih =>
    intro x y
    show productColor h (powerColor h d t) x y = productColor h (powerColor h d t) y x
    unfold productColor
    by_cases hx : x.1 = y.1
    · rw [if_pos hx, if_pos hx.symm, ih]
    · rw [if_neg hx, if_neg (Ne.symm hx), hs]

theorem card_words (V : Type*) [Fintype V] :
    ∀ t, Fintype.card (Words V t) = Fintype.card V ^ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show Fintype.card (V × Words V t) = _
    rw [Fintype.card_prod, ih, pow_succ, mul_comm]

end OMA.S_mo_77907

open OMA.S_mo_77907 in
theorem OMA.solution : type_of% @OMA.S_mo_77907.main := by
  classical
  have hm : ∀ x y : Fin 16, merged x y = merged y x := fun x y => by
    show merge (base x y) = merge (base y x); rw [base_symm]
  refine ⟨?_, base_mono, ?_⟩
  · intro r k₁ k₂ s f hf hs g d t
    refine ⟨by rw [card_words, Fintype.card_fin],
      pow_symm _ _ (fun x y => by simp [regroup, hf x y]) t, fun c => ⟨cN_pow _ _ _ t, ?_⟩⟩
    rw [cN_pow]
    apply Nat.pow_le_pow_left
    apply cN_le
    intro T hT
    apply bucket_bound f hf s hs _ (Finset.univ.filter (fun j => g j = c)) T rfl
    intro x hx y hy hxy
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hT x hx y hy hxy⟩
  · intro t
    refine ⟨by rw [card_words, Fintype.card_fin], pow_symm _ _ hm t, ?_, ?_⟩
    · rw [cN_pow]
      congr 1
      apply le_antisymm
      · apply cN_le
        intro T hT
        apply base_mono 0 T
        intro x hx y hy hxy
        have := hT x hx y hy hxy
        revert this
        show merge (base x y) = false → base x y = 0
        generalize base x y = e
        revert e; decide
      · apply le_cN merged false ({0, 1} : Finset (Fin 16))
        unfold Mono PairwiseOn; decide
    · rw [cN_pow]
      congr 1
      apply le_antisymm
      · apply cN_le
        intro T hT
        have h5 : bucketBound 2 2 = 5 := by simp [bucketBound, two]
        rw [← h5]
        apply bucket_bound base base_symm 2 base_mono 2
          (Finset.univ.filter (fun j => merge j = true)) T (by decide)
        intro x hx y hy hxy
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hT x hx y hy hxy⟩
      · apply le_cN merged true ({0, 3, 5, 9, 14} : Finset (Fin 16))
        unfold Mono PairwiseOn; decide
