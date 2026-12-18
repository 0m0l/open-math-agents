import OMAReductions.R_Erdos963_erdos_963_variants_positive_R2

-- Credit: @RGerhardt-Pressmind
-- The signed-span argument below is adapted from this reduction by @sntntHb.
-- Keeping the largest element in the independent set gives a sharper counting bound.
open Finset

private theorem signed_span {A B : Finset ℝ} (hBA : B ⊆ A)
    (hdiss : AddDissociated (B : Set ℝ))
    (hmax : ∀ C ⊆ A, AddDissociated (C : Set ℝ) → B ⊂ C → False)
    (a : ℝ) (ha : a ∈ A) :
    ∃ ε ∈ Fintype.piFinset (fun _ : B => ({-1,0,1} : Finset ℝ)), ∑ b : B, ε b * (b : ℝ) = a := by
  classical
  let T : Finset (B → ℝ) := Fintype.piFinset fun _ : B => ({-1,0,1} : Finset ℝ)
  change ∃ ε ∈ T, ∑ b : B, ε b * (b : ℝ) = a
  by_cases haB : a ∈ B
  · refine ⟨fun b => if (b : ℝ) = a then 1 else 0, Fintype.mem_piFinset.2 fun b => ?_, ?_⟩
    · split_ifs <;> simp
    · simp only [ite_mul, one_mul, zero_mul]
      rw [sum_coe_sort B (fun x => if x = a then x else 0), sum_ite_eq', if_pos haB]
  · have hnd : ¬ AddDissociated ((insert a B : Finset ℝ) : Set ℝ) := fun h =>
      hmax (insert a B) (insert_subset ha hBA) h (ssubset_insert haB)
    obtain ⟨t, u, ht, hu, htu, hne, hsum⟩ := not_addDissociated_iff_exists_disjoint.1 hnd
    rw [coe_subset] at ht hu
    have hdiff : ∀ {x y : Finset ℝ}, x ⊆ insert a B → y ⊆ insert a B →
        Disjoint x y → ∑ z ∈ x, z = ∑ z ∈ y, z → a ∈ x →
        ∃ ε ∈ T, ∑ b : B, ε b * (b : ℝ) = a := by
      intro x y hx hy hxy hxy_sum hax
      have hx' : x.erase a ⊆ B := subset_insert_iff.1 hx
      have hy' : y ⊆ B := (subset_insert_iff_of_notMem (disjoint_left.1 hxy hax)).1 hy
      refine ⟨fun b => (if (b : ℝ) ∈ y then 1 else 0) - (if (b : ℝ) ∈ x.erase a then 1 else 0),
        Fintype.mem_piFinset.2 fun b => by split_ifs <;> simp, ?_⟩
      simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
      rw [sum_coe_sort B (fun z => if z ∈ y then z else 0),
          sum_coe_sort B (fun z => if z ∈ x.erase a then z else 0),
          sum_ite_mem, sum_ite_mem, inter_eq_right.2 hy', inter_eq_right.2 hx',
          ← hxy_sum, ← add_sum_erase x _ hax, add_sub_cancel_right]
    by_cases hat : a ∈ t
    · exact hdiff ht hu htu hsum hat
    · by_cases hau : a ∈ u
      · exact hdiff hu ht htu.symm hsum.symm hau
      · have htB := (subset_insert_iff_of_notMem hat).1 ht
        have huB := (subset_insert_iff_of_notMem hau).1 hu
        exact absurd (hdiss (coe_subset.2 htB) (coe_subset.2 huB) hsum) hne

theorem OMA.solution : OMA.R_Erdos963_erdos_963_variants_positive_R2.H1 := by
  classical
  intro A hpos hsize _
  have hn : A.Nonempty := card_pos.mp (by omega)
  let m := A.max' hn
  have hm : m ∈ A := A.max'_mem hn
  have hmpos := hpos m hm
  obtain ⟨B,hB⟩ := (A.powerset.filter fun B : Finset ℝ => m ∈ B ∧ AddDissociated (B : Set ℝ)).exists_maximal
    ⟨{m}, mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.mpr hm),
      mem_singleton_self _, by simpa only [coe_singleton, addDissociated_singleton] using hmpos.ne'⟩⟩
  simp only [mem_filter, mem_powerset] at hB
  have hBA := hB.1.1
  have hmB := hB.1.2.1
  have hd := hB.1.2.2
  have hs (a : A) := signed_span hBA hd (fun C hCA hC hBC =>
    hB.not_gt ⟨hCA, hBC.le hmB, hC⟩ hBC) a.val a.property
  choose e he hsum using hs
  let z : B := ⟨m,hmB⟩
  let U := (univ : Finset B).erase z
  let label (a : A) (b : U) := e a b.val
  have range_label (a : A) :
      label a ∈ Fintype.piFinset (fun _ : U => ({-1,0,1} : Finset ℝ)) :=
    Fintype.mem_piFinset.2 (fun b => Fintype.mem_piFinset.1 (he a) b.val)
  have hinj : Function.Injective label := by
    intro a b hab
    have hu : ∑ i ∈ U, e a i * (i : ℝ) = ∑ i ∈ U, e b i * (i : ℝ) := by
      apply sum_congr rfl
      intro i hi
      exact congrArg (· * (i : ℝ)) (congrFun hab ⟨i,hi⟩)
    have ha := sum_erase_add (univ : Finset B) (fun i => e a i * (i : ℝ)) (mem_univ z)
    have hb := sum_erase_add (univ : Finset B) (fun i => e b i * (i : ℝ)) (mem_univ z)
    rw [hsum a] at ha
    rw [hsum b] at hb
    change (∑ i ∈ U, e a i * (i : ℝ)) + e a z * m = (a : ℝ) at ha
    change (∑ i ∈ U, e b i * (i : ℝ)) + e b z * m = (b : ℝ) at hb
    rw [hu] at ha
    have hpa := hpos a a.property
    have hpb := hpos b b.property
    have hma : (a : ℝ) ≤ m := le_max' A _ a.property
    have hmb : (b : ℝ) ≤ m := le_max' A _ b.property
    have ea := Fintype.mem_piFinset.1 (he a) z
    have eb := Fintype.mem_piFinset.1 (he b) z
    simp only [mem_insert, mem_singleton] at ea eb
    apply Subtype.ext
    rcases ea with h|h|h <;> rcases eb with g|g|g <;> rw [h] at ha <;> rw [g] at hb <;> linarith
  have hc := Fintype.card_le_of_injective
    (fun a : A => (⟨label a, range_label a⟩ : ↥(Fintype.piFinset fun _ : U => ({-1,0,1} : Finset ℝ))))
    (fun _ _ h => hinj (congrArg Subtype.val h))
  have h3 : ({-1,0,1} : Finset ℝ).card = 3 := by norm_num
  have hu : U.card = B.card - 1 := by simp [U, card_erase_of_mem]
  simp only [Fintype.card_coe, Fintype.card_piFinset, h3, prod_const,
    card_univ, hu] at hc
  refine ⟨B,hBA,?_,hd⟩
  by_contra! h
  have : B.card - 1 ≤ 3 := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3) this
  omega
