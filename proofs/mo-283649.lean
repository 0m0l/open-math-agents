import OMAStatements.S_mo_283649
import Mathlib

open OMA.S_mo_283649

namespace PAq
variable {K : Type} [Field K] {V : Type} {Arrow : V → V → Type}

theorem length_castStart {u₁ u₂ v : V} (h : u₁ = u₂) (p : Path Arrow u₂ v) :
    (p.castStart h).length = p.length := by
  subst h; rfl

theorem length_comp : ∀ {u v w : V} (p : Path Arrow u v) (q : Path Arrow v w),
    (p.comp q).length = p.length + q.length
  | _, _, _, .nil _, q => by simp [Path.comp, Path.length]
  | _, _, _, .cons a p, q => by
    show (p.comp q).length + 1 = (p.length + 1) + q.length
    rw [length_comp p q]; omega

theorem mem_support_pathMul {f g : PathAlg K Arrow} {s : AnyPath Arrow}
    (hs : s ∈ (pathMul f g).support) :
    ∃ p ∈ f.support, ∃ q ∈ g.support, ∃ h : p.2.1 = q.1,
      s = ⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ := by
  classical
  unfold pathMul at hs
  unfold Finsupp.sum at hs
  have h1 := Finsupp.support_finsetSum hs
  rw [Finset.mem_biUnion] at h1
  obtain ⟨p, hp, hs2⟩ := h1
  beta_reduce at hs2
  have h2 := Finsupp.support_finsetSum hs2
  rw [Finset.mem_biUnion] at h2
  obtain ⟨q, hq, hs3⟩ := h2
  by_cases h : p.2.1 = q.1
  · rw [dif_pos h] at hs3
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hs3)
    exact ⟨p, hp, q, hq, h, this⟩
  · rw [dif_neg h] at hs3
    simp at hs3

theorem pos_of_ideal {x : PathAlg K Arrow} (hx : InArrowIdeal x) :
    ∀ s ∈ x.support, 0 < s.2.2.length := by
  classical
  induction hx with
  | of_arrow a =>
    intro s hs
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
    rw [this]; simp [Path.length]
  | zero => intro s hs; simp at hs
  | add _ _ ih1 ih2 =>
    intro s hs
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
    exacts [ih1 s h, ih2 s h]
  | neg _ ih => intro s hs; rw [Finsupp.support_neg] at hs; exact ih s hs
  | mul_left r _ ih =>
    intro s hs
    obtain ⟨p, hp, q, hq, h, rfl⟩ := mem_support_pathMul hs
    have := ih q hq
    simp only [length_comp, length_castStart]; omega
  | mul_right r _ ih =>
    intro s hs
    obtain ⟨p, hp, q, hq, h, rfl⟩ := mem_support_pathMul hs
    have := ih p hp
    simp only [length_comp, length_castStart]; omega

theorem pathMul_add (f g h : PathAlg K Arrow) :
    pathMul f (g + h) = pathMul f g + pathMul f h := by
  unfold pathMul
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro p _
  apply Finsupp.sum_add_index'
  · intro q; split_ifs <;> simp
  · intro q b₁ b₂; split_ifs <;> simp [mul_add, Finsupp.single_add]

noncomputable def mulL (f : PathAlg K Arrow) : PathAlg K Arrow →+ PathAlg K Arrow :=
  AddMonoidHom.mk' (pathMul f) (pathMul_add f)

noncomputable def ySeq (z : PathAlg K Arrow) : ℕ → PathAlg K Arrow
  | 0 => 0
  | m + 1 => ySeq z m - (z + ySeq z m + pathMul z (ySeq z m))

noncomputable def wSeq (z : PathAlg K Arrow) (m : ℕ) : PathAlg K Arrow :=
  z + ySeq z m + pathMul z (ySeq z m)

theorem wSeq_zero (z : PathAlg K Arrow) : wSeq z 0 = z := by
  simp [wSeq, ySeq]
  unfold pathMul
  simp

theorem wSeq_succ (z : PathAlg K Arrow) (m : ℕ) :
    wSeq z (m + 1) = - pathMul z (wSeq z m) := by
  have key : ∀ a b : PathAlg K Arrow, pathMul z (a - b) = pathMul z a - pathMul z b :=
    fun a b => map_sub (mulL z) a b
  simp only [wSeq, ySeq]
  rw [key]
  abel

def Reach (Arrow : V → V → Type) (u v : V) : Prop := ∃ p : Path Arrow u v, 0 < p.length

theorem reach_trans {a b d : V} (h1 : Reach Arrow a b) (h2 : Reach Arrow b d) :
    Reach Arrow a d := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨p.comp q, by rw [length_comp]; omega⟩

theorem reach_of_eq (p q : AnyPath Arrow) (h : p.2.1 = q.1) (hp : 0 < p.2.2.length) :
    Reach Arrow p.1 q.1 := by
  obtain ⟨a, b, pp⟩ := p
  obtain ⟨c, d, qq⟩ := q
  simp only at h hp ⊢
  subst h
  exact ⟨pp, hp⟩

theorem nilp (z : PathAlg K Arrow) (hac : Acyclic Arrow)
    (hz : ∀ s ∈ z.support, 0 < s.2.2.length) : ∃ m, wSeq z m = 0 := by
  classical
  let S0 : Finset V := z.support.image (fun s => s.1) ∪ z.support.image (fun s => s.2.1)
  let c : V → ℕ := fun v => (S0.filter (fun u => Reach Arrow v u)).card
  have hc : ∀ a b, Reach Arrow a b → b ∈ S0 → c b < c a := by
    intro a b hab hb
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨b, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hb, hab⟩
      · intro hb2
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hb2).2
        have := hac b p
        omega
    · intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hu1, reach_trans hab hu2⟩
  have claim : ∀ k, ∀ s ∈ (wSeq z k).support, s.1 ∈ S0 ∧ k ≤ c s.1 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rw [wSeq_zero] at hs
      refine ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨s, hs, rfl⟩)), Nat.zero_le _⟩
    | succ k ih =>
      intro s hs
      rw [wSeq_succ, Finsupp.support_neg] at hs
      obtain ⟨p, hp, q, hq, h, rfl⟩ := mem_support_pathMul hs
      obtain ⟨hq1, hq2⟩ := ih q hq
      have hr := reach_of_eq p q h (hz p hp)
      have := hc p.1 q.1 hr hq1
      refine ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨p, hp, rfl⟩)), ?_⟩
      show k + 1 ≤ c p.1
      omega
  refine ⟨S0.card + 1, ?_⟩
  by_contra hne
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨_, h2⟩ := claim _ s hs
  have : c s.1 ≤ S0.card := Finset.card_filter_le _ _
  omega

theorem e_of_len0 (s : AnyPath Arrow) (h : s.2.2.length = 0) :
    s = ⟨s.1, s.1, Path.nil s.1⟩ := by
  obtain ⟨u, v, p⟩ := s
  cases p with
  | nil => rfl
  | cons a p => simp [Path.length] at h

theorem comp_eq_nil (p q : AnyPath Arrow) (h : p.2.1 = q.1) (v : V)
    (he : (⟨p.1, q.2.1, p.2.2.comp (q.2.2.castStart h)⟩ : AnyPath Arrow) = ⟨v, v, Path.nil v⟩) :
    p = ⟨v, v, Path.nil v⟩ ∧ q = ⟨v, v, Path.nil v⟩ := by
  have hl : (p.2.2.comp (q.2.2.castStart h)).length = 0 := by
    have := congrArg (fun s : AnyPath Arrow => s.2.2.length) he
    simpa [Path.length] using this
  rw [length_comp, length_castStart] at hl
  have hp := e_of_len0 p (by omega)
  have hq := e_of_len0 q (by omega)
  have h1 := congrArg (fun s : AnyPath Arrow => s.1) he
  have h2 := congrArg (fun s : AnyPath Arrow => s.2.1) he
  simp only at h1 h2
  have hq2 : q.2.1 = q.1 := by
    have := congrArg (fun s : AnyPath Arrow => s.2.1) hq
    simpa using this
  have hq1 : q.1 = v := by rw [← hq2, h2]
  rw [h1] at hp
  rw [hq1] at hq
  exact ⟨hp, hq⟩


theorem pathMul_apply_nil (f g : PathAlg K Arrow) (v : V) :
    pathMul f g ⟨v, v, Path.nil v⟩ = f ⟨v, v, Path.nil v⟩ * g ⟨v, v, Path.nil v⟩ := by
  classical
  unfold pathMul
  unfold Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  beta_reduce
  rw [Finset.sum_eq_single (⟨v, v, Path.nil v⟩ : AnyPath Arrow)]
  · rw [Finsupp.finsetSum_apply]
    beta_reduce
    rw [Finset.sum_eq_single (⟨v, v, Path.nil v⟩ : AnyPath Arrow)]
    · rw [dif_pos rfl]
      exact Finsupp.single_eq_same
    · intro q hq hne
      split_ifs with h
      · rw [Finsupp.single_apply, if_neg]
        intro hc
        exact hne (comp_eq_nil _ _ h v hc).2
      · simp
    · intro hn
      rw [Finsupp.notMem_support_iff.mp hn]
      simp
  · intro p hp hne
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro q hq
    beta_reduce
    split_ifs with h
    · rw [Finsupp.single_apply, if_neg]
      intro hc
      exact hne (comp_eq_nil _ _ h v hc).1
    · simp
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn]
    simp

theorem single_mul_single {u w v : V} (a : Arrow u w) (p : Path Arrow w v) (c : K) :
    pathMul (Finsupp.single (⟨u, w, Path.cons a (Path.nil w)⟩ : AnyPath Arrow) (1 : K))
      (Finsupp.single (⟨w, v, p⟩ : AnyPath Arrow) c) =
    Finsupp.single (⟨u, v, Path.cons a p⟩ : AnyPath Arrow) c := by
  classical
  unfold pathMul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp [Path.comp, Path.castStart]
  · simp
  · simp [Finsupp.sum_zero_index]

theorem ideal_of_pos (x : PathAlg K Arrow) (hx : ∀ s ∈ x.support, 0 < s.2.2.length) :
    InArrowIdeal x := by
  classical
  have hsum : x = ∑ s ∈ x.support, Finsupp.single s (x s) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rfl
  rw [hsum]
  apply Finset.sum_induction _ (fun y => InArrowIdeal y)
  · intro a b ha hb; exact InArrowIdeal.add ha hb
  · exact InArrowIdeal.zero
  · intro s hs
    have hl := hx s hs
    obtain ⟨u, v, p⟩ := s
    cases p with
    | nil => simp [Path.length] at hl
    | @cons _ w _ a p =>
      rw [← single_mul_single a p]
      exact InArrowIdeal.mul_right _ (InArrowIdeal.of_arrow a)

end PAq

open PAq in
theorem OMA.solution : type_of% @OMA.S_mo_283649.main := by
  intro K _ V Arrow hac x
  constructor
  · intro hx
    apply ideal_of_pos
    intro s hs
    by_contra hlen
    have h0 : s.2.2.length = 0 := by omega
    have hs2 := e_of_len0 s h0
    set v := s.1 with hv
    have hxe : x ⟨v, v, Path.nil v⟩ ≠ 0 := by
      rw [← hs2]; exact Finsupp.mem_support_iff.mp hs
    obtain ⟨y, hy⟩ := hx 0 (Finsupp.single ⟨v, v, Path.nil v⟩ (-(x ⟨v, v, Path.nil v⟩)⁻¹))
    have := congrArg (fun f => f ⟨v, v, Path.nil v⟩) hy
    simp only [Finsupp.add_apply, Finsupp.zero_apply, pathMul_apply_nil, zero_smul,
      Finsupp.single_eq_same] at this
    field_simp at this
    have h1 : (-1 : K) = 0 := by linear_combination this
    exact one_ne_zero (neg_eq_zero.mp h1)
  · intro hx n r
    have hz : ∀ s ∈ (n • x + pathMul r x).support, 0 < s.2.2.length := by
      classical
      intro s hs
      rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
      · exact pos_of_ideal hx s (Finsupp.support_smul h)
      · obtain ⟨p, hp, q, hq, h, rfl⟩ := mem_support_pathMul h
        have := pos_of_ideal hx q hq
        simp only [length_comp, length_castStart]; omega
    obtain ⟨m, hm⟩ := nilp _ hac hz
    exact ⟨ySeq _ m, hm⟩
