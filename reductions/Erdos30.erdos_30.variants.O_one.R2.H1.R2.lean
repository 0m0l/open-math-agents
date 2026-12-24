import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R2

/-!
We use two ways to make a ruler. Near a proper prime power, take discrete
logarithms of a nonzero fiber of the Frobenius difference map. Away from
prime powers we allow repeated sums, even unboundedly many, provided only
boundedly many of the collisions can be supported on disjoint sets of marks.
The shift in the size parameter pays for deleting all marks in a maximal
disjoint family of collisions.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R2_H1_R2

/-- In the quadratic extension of the field of order q = p^r, a nonzero
fiber of x ↦ x^q - x contains q elements. A translate of the subfield by
any point outside the subfield gives such a fiber. -/
def H1 : Prop :=
  ∀ (p r : ℕ) [Fact p.Prime], 2 ≤ r →
    ∃ b : GaloisField p (2 * r), b ≠ 0 ∧
      ∃ S : Finset (GaloisField p (2 * r)), S.card = p ^ r ∧
        ∀ x ∈ S, x ^ (p ^ r) = x + b

/-- Inside gaps between prime powers, pack n marks in the exact square
with uniformly bounded matching number for nontrivial sum collisions.
The marks may participate in arbitrarily many overlapping collisions. -/
def H2 : Prop :=
  ∃ d k : ℕ, ∀ n : ℕ, d < n →
    (∀ q : ℕ, n ≤ q + d → q ≤ n + d → ¬ IsPrimePow q) →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (n ^ 2) ∧ A.card = n ∧
      ∀ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).Pairwise Disjoint →
        (∀ T ∈ F, T ⊆ A ∧ ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ e ∈ T,
          a + c = b + e ∧ a ≠ b ∧ a ≠ e) → F.card ≤ k

/-- On a nonzero fiber, equality of products implies equality of sums by
raising the product to the q-th power. -/
lemma fiber_product {K : Type} [Field K] {q : ℕ} {b x y z w : K} (hb : b ≠ 0)
    (hx : x ^ q = x + b) (hy : y ^ q = y + b)
    (hz : z ^ q = z + b) (hw : w ^ q = w + b) (h : x * z = y * w) :
    (x = y ∧ z = w) ∨ (x = w ∧ z = y) := by
  have ht := congrArg (fun u : K ↦ u ^ q) h
  rw [mul_pow, mul_pow, hx, hy, hz, hw] at ht
  have hs : x + z = y + w := by
    apply mul_left_cancel₀ hb
    linear_combination ht - h
  have he : (x - y) * (x - w) = 0 := by
    linear_combination x * hs - h
  rcases mul_eq_zero.mp he with he | he
  · have hxy := sub_eq_zero.mp he
    exact Or.inl ⟨hxy, by linear_combination hs - hxy⟩
  · have hxw := sub_eq_zero.mp he
    exact Or.inr ⟨hxw, by linear_combination hs - hxw⟩

/-- Discrete logs with representatives between 0 and the group order minus one. -/
lemma field_logs (K : Type) [Field K] [Fintype K] :
    ∃ (g : K) (f : K → ℕ), ∀ x : K, x ≠ 0 →
      f x < Fintype.card K ∧ g ^ (f x) = x := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  let e : Fin (orderOf u) → Kˣ := fun i ↦ u ^ i.val
  have bij : Function.Bijective e := by
    apply (Fintype.bijective_iff_injective_and_card e).2
    refine ⟨?_, by rw [Fintype.card_fin, hu, Nat.card_eq_fintype_card]⟩
    intro i j hij
    exact Fin.ext ((pow_eq_pow_iff_modEq.mp hij).eq_of_lt_of_lt i.isLt j.isLt)
  let log := (Equiv.ofBijective e bij).symm
  refine ⟨u, fun x ↦ if h : x ≠ 0 then (log (Units.mk0 x h)).val else 0, ?_⟩
  intro x hx
  simp only [dif_pos hx]
  constructor
  · have ht := (log (Units.mk0 x hx)).isLt
    rw [Nat.card_eq_fintype_card, Fintype.card_units] at hu
    omega
  · have he : e (log (Units.mk0 x hx)) = Units.mk0 x hx :=
      (Equiv.ofBijective e bij).apply_symm_apply _
    simpa [e] using congrArg Units.val he

lemma from_fiber {K : Type} [Field K] [Fintype K] {q : ℕ}
    (hc : Fintype.card K = q ^ 2) (hq : 0 < q) {b : K} (hb : b ≠ 0)
    (S : Finset K) (hs : S.card = q) (hf : ∀ x ∈ S, x ^ q = x + b) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (q ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = q := by
  obtain ⟨g, f, log⟩ := field_logs K
  have hn (x : K) (hx : x ∈ S) : x ≠ 0 := by
    rintro rfl
    have hz := hf 0 hx
    rw [zero_pow hq.ne', zero_add] at hz
    exact hb hz.symm
  let mark (x : K) := f x + 1
  refine ⟨S.image mark, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (log x (hn x hx)).1.trans_eq hc⟩
  · intro a ha c hc' d hd e he h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    have heq : f x + f z = f y + f w := by dsimp only [mark] at h; omega
    have hp := congrArg (fun i : ℕ ↦ g ^ i) heq
    simp only [pow_add, (log x (hn x hx)).2, (log y (hn y hy)).2,
      (log z (hn z hz)).2, (log w (hn w hw)).2] at hp
    rcases fiber_product hb (hf x hx) (hf y hy) (hf z hz) (hf w hw) hp with h' | h'
    · exact Or.inl ⟨congrArg mark h'.1, congrArg mark h'.2⟩
    · exact Or.inr ⟨congrArg mark h'.1, congrArg mark h'.2⟩
  · rw [Finset.card_image_of_injOn, hs]
    intro x hx y hy he
    have heq : f x = f y := Nat.add_right_cancel he
    exact (log x (hn x hx)).2.symm.trans
      ((congrArg (fun i : ℕ ↦ g ^ i) heq).trans (log y (hn y hy)).2)

lemma proper_power (h₁ : H1) (q : ℕ) (hp : IsPrimePow q) (hn : ¬ q.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (q ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = q := by
  obtain ⟨p, r, hprime, hr, rfl⟩ := hp
  have pp := Nat.prime_iff.mpr hprime
  have hr' : 2 ≤ r := by
    by_contra! h
    have : r = 1 := by omega
    exact hn (by simpa [this] using pp)
  let : Fact p.Prime := ⟨pp⟩
  let : Fintype (GaloisField p (2 * r)) := Fintype.ofFinite _
  obtain ⟨b, hb, S, hs, hf⟩ := h₁ p r hr'
  apply from_fiber _ (pow_pos pp.pos r) hb S hs hf
  rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * r) (by omega),
    mul_comm 2 r, pow_mul]

/-- Delete the union of a maximum family of disjoint collision supports.
Three-element supports (a repeated summand) are included automatically. -/
lemma discard_collisions (A : Finset ℕ) (k : ℕ)
    (bound : ∀ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).Pairwise Disjoint →
      (∀ T ∈ F, T ⊆ A ∧ ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ e ∈ T,
        a + c = b + e ∧ a ≠ b ∧ a ≠ e) → F.card ≤ k) :
    ∃ B : Finset ℕ, B ⊆ A ∧ IsSidon (B : Set ℕ) ∧ A.card ≤ B.card + 4 * k := by
  classical
  let bad (T : Finset ℕ) := ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ e ∈ T,
    a + c = b + e ∧ a ≠ b ∧ a ≠ e
  let families := A.powerset.powerset.filter fun (F : Finset (Finset ℕ)) ↦
    (F : Set (Finset ℕ)).Pairwise Disjoint ∧ ∀ T ∈ F, T.card ≤ 4 ∧ bad T
  have ne : families.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [families]
  obtain ⟨F, hf, hmax⟩ := Finset.exists_max_image families Finset.card ne
  obtain ⟨hsub, hdis, hbad⟩ := Finset.mem_filter.mp hf
  have hFA := Finset.mem_powerset.mp hsub
  have hk : F.card ≤ k := bound F hdis fun T ht ↦
    ⟨Finset.mem_powerset.mp (hFA ht), (hbad T ht).2⟩
  let U := F.biUnion id
  have hu : U.card ≤ 4 * k := by
    calc
      U.card ≤ ∑ T ∈ F, T.card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ F, 4 := Finset.sum_le_sum fun T ht ↦ (hbad T ht).1
      _ = 4 * F.card := by simp [mul_comm]
      _ ≤ 4 * k := Nat.mul_le_mul_left _ hk
  refine ⟨A \ U, Finset.sdiff_subset, ?_, by have := Finset.le_card_sdiff U A; omega⟩
  intro a ha b hb c hc e he h
  by_cases hab : a = b
  · exact Or.inl ⟨hab, by omega⟩
  by_cases hae : a = e
  · exact Or.inr ⟨hae, by omega⟩
  let T : Finset ℕ := {a, b, c, e}
  have hT : T ⊆ A \ U := by
    simp only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨ha, hb, hc, he⟩
  have hTbad : bad T :=
    ⟨a, by simp [T], b, by simp [T], c, by simp [T], e, by simp [T], h, hab, hae⟩
  have ht4 : T.card ≤ 4 := by
    have h₁ := Finset.card_insert_le a ({b, c, e} : Finset ℕ)
    have h₂ := Finset.card_insert_le b ({c, e} : Finset ℕ)
    have h₃ := Finset.card_insert_le c ({e} : Finset ℕ)
    have h₄ := Finset.card_singleton e
    dsimp only [T]
    omega
  have hd (V : Finset ℕ) (hv : V ∈ F) : Disjoint T V := by
    apply Finset.disjoint_left.mpr
    intro x hx hxv
    exact (Finset.mem_sdiff.mp (hT hx)).2 (Finset.mem_biUnion.mpr ⟨V, hv, hxv⟩)
  have hnew : T ∉ F := by
    intro ht
    exact Finset.disjoint_left.mp (hd T ht) (show a ∈ T by simp [T]) (by simp [T])
  have hmem : insert T F ∈ families := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · exact Finset.insert_subset_iff.mpr
        ⟨Finset.mem_powerset.mpr (hT.trans Finset.sdiff_subset), hFA⟩
    · rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hdis, fun V hv _ ↦ ⟨hd V hv, (hd V hv).symm⟩⟩
    · intro V hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨ht4, hTbad⟩
      · exact hbad V hv
  have hlt := hmax _ hmem
  rw [Finset.card_insert_of_notMem hnew] at hlt
  omega

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R2.H1 := by
  rintro h₁ ⟨d, k, h₂⟩
  let D := 4 * k + 2 * d + 1
  refine ⟨D, 2 * D + D ^ 2, fun m hgap ↦ ?_⟩
  by_cases hm : m = 0
  · subst m
    exact ⟨∅, by simp, by simp [IsSidon], by simp⟩
  let n := m + 4 * k + d + 1
  have htop : n + d = m + D := by unfold n D; omega
  have hlen : (m + D) ^ 2 ≤ m ^ 2 + (2 * D + D ^ 2) * m := by
    nlinarith only [Nat.le_mul_of_pos_right (D ^ 2) (Nat.pos_of_ne_zero hm)]
  have shrink (A : Finset ℕ) (ha : A ⊆ Finset.Icc 1 ((m + D) ^ 2))
      (hs : IsSidon (A : Set ℕ)) (hc : m ≤ A.card) :
      ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (m ^ 2 + (2 * D + D ^ 2) * m) ∧
        IsSidon (B : Set ℕ) ∧ B.card = m := by
    obtain ⟨B, hba, hb⟩ := Finset.exists_subset_card_eq hc
    exact ⟨B, hba.trans (ha.trans (Finset.Icc_subset_Icc_right hlen)),
      Set.IsSidon.subset hs (fun _ hx ↦ hba hx), hb⟩
  by_cases near : ∃ q : ℕ, n ≤ q + d ∧ q ≤ n + d ∧ IsPrimePow q
  · obtain ⟨q, hlo, hhi, hp⟩ := near
    have hmq : m < q := by unfold n at hlo; omega
    have hn : ¬ q.Prime := by
      have h := hgap (q - 1) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
    obtain ⟨A, ha, hs, hc⟩ := proper_power h₁ q hp hn
    exact shrink A (ha.trans (Finset.Icc_subset_Icc_right
      (Nat.pow_le_pow_left (hhi.trans_eq htop) 2))) hs (by omega)
  · obtain ⟨A, ha, hc, hbound⟩ := h₂ n (by unfold n; omega)
      (fun q hlo hhi hp ↦ near ⟨q, hlo, hhi, hp⟩)
    obtain ⟨B, hb, hs, hcard⟩ := discard_collisions A k hbound
    have hnm : n ≤ m + D := by omega
    exact shrink B (hb.trans (ha.trans (Finset.Icc_subset_Icc_right
      (Nat.pow_le_pow_left hnm 2)))) hs (by unfold n at hc; omega)

end OMA.R_Erdos30_erdos_30_variants_O_one_R2_H1_R2
