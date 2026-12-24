import OMAStatements.S_oeis_a275972

-- Reduction oeis-a275972.R2 of A275972: Number of strict knapsack partitions of n.
-- Credit: @a458312
-- Source: https://oeis.org/A275972
-- The signed arrangement approach builds on @Value-DD. The earlier observation
-- about deleting a dominant largest part is due to @sunidhiashtekar (LTS notes).
/-!
Separate the range controlled by all ranks of the signed arrangement from
the finite interval left for each size. On that interval delete the largest
part. All three totals share the contribution from cores below half the
even total. On the other cores absence of a collision is tested by a sum
of two subset sums, allowing overlap. The second moment and a projection
modulo the deleted part constrain the even side and dispose of the two
smallest possible even totals at every size. H3 and H4 only use sets of
one smaller size. No asymptotic conclusion about the unrestricted count is
assumed in the proof.
-/

namespace OMA.R_oeis_a275972_R2
open Finset

/-- Uniform large-total comparison for both directions. -/
def H1 : Prop :=
  let D := fun (k n : ℕ) => (((Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).filter (fun s => s.card = k)).card
  ∀ k n : ℕ, 3 ≤ k → Even n → 512*k*3^k ≤ n →
    D k n < D k (n-1) ∧ D k n < D k (n+1)

/-- The excluded midpoint improves the moment bound, and projecting modulo
a marked part leaves a forbidden residue in the upper range. -/
def H2 : Prop :=
  ∀ (k n : ℕ) (s : Finset ℕ), s.card = k+1 → s.sum id = n → Even n →
    (∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B) →
    (2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ∑ z ∈ s, z^2 ∧
    ∀ x ∈ s, 2*x ≤ n → 2^k < x ∨ 2^k + 2*x ≤ n+1

/-- The remaining two-subset-sum test for the preceding odd neighbor. -/
def H3 : Prop :=
  let G := fun s : Finset ℕ => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B
  ∀ k n : ℕ, 2 ≤ k → Even n → 2^(k+1)+4 ≤ n → n < 512*(k+1)*3^(k+1) →
    let C := fun w : ℕ => ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w) ∧ n ≤ 2*c.sum id)
    ((C n).filter fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧
      (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1))).card ≤ (C (n-1)).card

/-- The remaining two-subset-sum test for the following odd neighbor. -/
def H4 : Prop :=
  let G := fun s : Finset ℕ => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B
  ∀ k n : ℕ, 2 ≤ k → Even n → 2^(k+1)+4 ≤ n → n < 512*(k+1)*3^(k+1) →
    let C := fun w : ℕ => ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w) ∧ n ≤ 2*c.sum id)
    ((C n).filter fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧
      (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1))).card ≤ (C (n+1)).card

lemma extension (G : Finset ℕ → Prop) (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (c : Finset ℕ) {y : ℕ} (hy : y ∉ c) :
    G (insert y c) ↔ G c ∧
      ∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ y + c.sum id := by
  have hp := powerset_mono.mpr (subset_insert y c)
  have hc (A) (ha : A ∈ c.powerset) :
      c \ A ∈ c.powerset ∧ (c \ A).sum id + A.sum id = c.sum id :=
    ⟨mem_powerset.mpr sdiff_subset, sum_sdiff (mem_powerset.mp ha)⟩
  have hx (A) (ha : A ∈ c.powerset) :
      (insert y A).sum id = y + A.sum id :=
    sum_insert (show y ∉ A from fun h => hy (mem_powerset.mp ha h))
  constructor
  · intro h
    have hu := (hg _).mp h
    refine ⟨(hg c).mpr (fun A hA B hB => hu A (hp hA) B (hp hB)),?_⟩
    intro A hA B hB he
    obtain ⟨ha,hs⟩ := hc A hA
    have hi : insert y (c \ A) ∈ (insert y c).powerset :=
      mem_powerset.mpr (insert_subset_insert y (mem_powerset.mp ha))
    have ht := hu _ hi _ (hp hB) (by rw [hx _ ha]; omega)
    exact hy (mem_powerset.mp hB (ht ▸ mem_insert_self _ _))
  rintro ⟨h,hf⟩
  have hu := (hg _).mp h
  have hm (A) (ha : A ∈ c.powerset) (B) (hb : B ∈ c.powerset) :
      (insert y A).sum id ≠ B.sum id := by
    obtain ⟨hh,hs⟩ := hc A ha
    intro he
    rw [hx A ha] at he
    exact hf _ hh _ hb (by omega)
  apply (hg _).mpr
  intro A hA B hB he
  rw [powerset_insert, mem_union,mem_image] at hA hB
  rcases hA with ha|⟨A,ha,rfl⟩ <;> rcases hB with hb|⟨B,hb,rfl⟩
  · exact hu _ ha _ hb he
  · exact (hm _ hb _ ha he.symm).elim
  · exact (hm _ ha _ hb he).elim
  rw [hx _ ha,hx _ hb] at he
  rw [hu _ ha _ hb (by omega)]

lemma rooted_card (G : Finset ℕ → Prop) [DecidablePred G] (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (k n w : ℕ) (hw : w ≤ n+1) :
    (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card = ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w)).card := by
  symm
  let f (c : Finset ℕ) := insert (w - c.sum id) c
  apply card_bij (fun c _ => f c)
  · intro c hc
    obtain ⟨hc,hk,hg0,hs,hm,hf⟩ := mem_filter.mp hc
    have hy : w - c.sum id ∉ c := by intro h; have := hm _ h; omega
    simp only [mem_filter,mem_powerset,f]
    refine ⟨⟨insert_subset (mem_Icc.mpr (by omega)) ?_,?_,?_⟩,?_⟩
    · intro z hz
      have := hm z hz
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_powerset.mp hc hz)).1, by omega⟩
    · rw [sum_insert hy,id_eq]; exact Nat.sub_add_cancel hs.le
    · rw [extension G hg c hy,Nat.sub_add_cancel hs.le]
      exact ⟨hg0,hf⟩
    rw [card_insert_of_notMem hy,hk]
  · intro c hc d hd he
    obtain ⟨_,_,_,hc',hcm,_⟩ := mem_filter.mp hc
    obtain ⟨_,_,_,hd',hdm,_⟩ := mem_filter.mp hd
    change f c = f d at he
    have hy : w - c.sum id = w - d.sum id := by
      by_contra hn
      have h₁ : w - c.sum id ∈ d := (mem_insert.mp
        (show w - c.sum id ∈ f d by rw [← he]; exact mem_insert_self _ _)).resolve_left hn
      have h₂ : w - d.sum id ∈ c := (mem_insert.mp
        (show w - d.sum id ∈ f c by rw [he]; exact mem_insert_self _ _)).resolve_left (Ne.symm hn)
      have := hcm _ h₂
      have := hdm _ h₁
      omega
    have h₁ : w - c.sum id ∉ c := by intro h;have := hcm _ h;omega
    have h₂ : w - d.sum id ∉ d := by intro h;have := hdm _ h;omega
    have ht := congrArg (fun s : Finset ℕ => s.erase (w - c.sum id)) he
    change (insert _ c).erase _ = (insert _ d).erase _ at ht
    rw [erase_insert h₁,hy,erase_insert h₂] at ht
    exact ht
  intro s hs
  obtain ⟨⟨hi,he,hg0⟩,hk⟩ := mem_filter.mp hs |>.imp_left mem_filter.mp
  have h0 := card_pos.mp (by omega : 0 < s.card)
  let y := s.max' h0
  let c := s.erase y
  have hy : y ∈ s := max'_mem s _
  have hx : y ∉ c := notMem_erase _ _
  have hys : insert y c = s := insert_erase hy
  have hu : y + c.sum id = w := by simpa [sum_insert hx] using (hys.symm ▸ he : (insert y c).sum id = w)
  have hp := (mem_Icc.mp (mem_powerset.mp hi hy)).1
  have hg1 : G (insert y c) := by rwa [hys]
  obtain ⟨hh,hf⟩ := (extension G hg c hx).mp hg1
  rw [hu] at hf
  have hcs : c ⊆ s := erase_subset _ _
  refine ⟨c,mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,hh,by omega,?_,hf⟩,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_powerset.mp hi (hcs hz))
    exact mem_Icc.mpr ⟨h₁,le_trans h₂ hw⟩
  · rw [show c = s.erase y from rfl,card_erase_of_mem hy,hk,Nat.add_sub_cancel]
  · intro z hz
    have h₁ : z ≤ y := le_max' s _ (hcs hz)
    have h₂ : z ≠ y := (mem_erase.mp hz).1
    omega
  unfold f
  rw [show w - c.sum id = y by omega,hys]

lemma separation (G : Finset ℕ → Prop) [DecidablePred G] (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (k n w : ℕ) (he : Even n) (hw : n ≤ w+1) (hw' : w ≤ n+1) :
    (((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s).filter
      fun s => s.card = k+1).card =
    ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧ 2*c.sum id < n).card +
    ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w) ∧ n ≤ 2*c.sum id).card := by
  rw [rooted_card G hg k n w hw']
  let C := ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w))
  have he1 : C.filter (fun c => 2*c.sum id < n) =
      ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧ 2*c.sum id < n) := by
    ext c
    simp only [C,mem_filter]
    constructor
    · rintro ⟨⟨hc,hk,hg0,_⟩,hs⟩
      exact ⟨hc,hk,hg0,hs⟩
    rintro ⟨hc,hk,hg0,hs⟩
    obtain ⟨m,hm⟩ := he
    have hu : 2*c.sum id < w := by omega
    refine ⟨⟨hc,hk,hg0,by omega,?_,?_⟩,hs⟩
    · intro z hz
      have hz' : z ≤ c.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hz
      omega
    intro A hA B hB
    have ht (A) (hA : A ∈ c.powerset) : A.sum id ≤ c.sum id :=
      sum_le_sum_of_subset (mem_powerset.mp hA)
    have := ht A hA
    have := ht B hB
    omega
  have he2 : C.filter (fun c => ¬ 2*c.sum id < n) = ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w) ∧ n ≤ 2*c.sum id) := by
    ext c
    simp only [C,mem_filter,not_lt]
    tauto
  rw [← he1,← he2,card_filter_add_card_filter_not]

lemma forced_range {k n y : ℕ} (hk : 2 ≤ k) (he : Even n) (hy : 2*y < n)
    (ht : n ≤ (k+1)*y)
    (hv : (2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * (y*n))
    (hr : 2^k < y ∨ 2^k+2*y ≤ n+1) : 2^(k+1)+4 ≤ n := by
  obtain ⟨m,hm⟩ := he
  rw [pow_succ'] at hv ⊢
  by_contra hb
  have hn : n ≤ 2*2^k+2 := by omega
  have hy' : 2*y ≤ 2^k+3 := by omega
  by_cases hk' : k = 2
  · subst k
    norm_num at ht hn hr
    omega
  have hq : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
  have hbound := Nat.mul_le_mul hy' hn
  nlinarith only [hv,hbound,hq,Nat.mul_le_mul_right (2^k) hq]

lemma tail_tests (G : Finset ℕ → Prop) [DecidablePred G] (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (h2 : H2) (k n : ℕ) (he : Even n) :
    let C := fun w : ℕ => ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w) ∧ n ≤ 2*c.sum id)
    ∀ c ∈ C n, 2 ≤ k ∧ 2^(k+1)+4 ≤ n ∧ ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧
      (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1)) := by
  intro C c hc
  obtain ⟨_,hk,hg0,hs,hm,hf,ht⟩ := mem_filter.mp hc
  let y := n - c.sum id
  have hy : y + c.sum id = n := Nat.sub_add_cancel hs.le
  have hlt : 2*y < n := by
    have hc' : c ∈ c.powerset := mem_powerset.mpr (Subset.refl _)
    have := hf c hc' c hc'
    omega
  have hmax (z) (hz : z ∈ c) : z < y := by have := hm z hz; omega
  have hne : y ∉ c := fun h => (lt_irrefl _ (hmax y h))
  have hk2 : 2 ≤ k := by
    by_contra hb
    rcases (by omega : c.card = 0 ∨ c.card = 1) with h|h
    · have h0 : c.sum id = 0 := by rw [card_eq_zero.mp h,sum_empty]
      omega
    obtain ⟨z,hz⟩ := card_eq_one.mp h
    have := hmax z (by simp [hz])
    have hh : c.sum id = z := by simp [hz]
    omega
  let s := insert y c
  have hcard : s.card = k+1 := by rw [show s = insert y c from rfl,card_insert_of_notMem hne,hk]
  have hsum : s.sum id = n := by rw [show s = insert y c from rfl,sum_insert hne,id_eq]; exact hy
  have hgood : G s := (extension G hg c hne).mpr ⟨hg0,by rwa [hy]⟩
  have hl (z) (hz : z ∈ s) : z ≤ y := by
    rcases mem_insert.mp hz with rfl|h
    · exact le_rfl
    exact (hmax z h).le
  obtain ⟨hv,hr⟩ := h2 k n s hcard hsum he ((hg s).mp hgood)
  have hr' := hr y (mem_insert_self _ _) (by omega)
  have hn : n ≤ (k+1)*y := calc
    n = s.sum id := hsum.symm
    _ ≤ ∑ _ ∈ s, y := sum_le_sum hl
    _ = (k+1)*y := by rw [sum_const,hcard,smul_eq_mul]
  have hu : ∑ z ∈ s, z^2 ≤ y*n := calc
    _ ≤ ∑ z ∈ s, y * id z := sum_le_sum (fun z hz => by
      rw [pow_two,id_eq]; exact Nat.mul_le_mul_right z (hl z hz))
    _ = y*n := by rw [← mul_sum,hsum]
  have hb := forced_range hk2 he hlt hn (hv.trans (Nat.mul_le_mul_left 3 hu)) hr'
  unfold s at hv
  rw [sum_insert hne] at hv
  exact ⟨hk2,hb,hv,hr'⟩

lemma extra_pair (G : Finset ℕ → Prop) [DecidablePred G] (hg : ∀ s, G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)
    (k n : ℕ) (hk : k = 1) (he : Even n) (hn : 0 < n) :
    let C := fun w : ℕ => ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w) ∧ n ≤ 2*c.sum id)
    (C (n+1)).Nonempty := by
  intro C
  obtain ⟨m,hm⟩ := he
  have hp : 0 < m := by omega
  have hu (A : Finset ℕ) (hA : A ∈ ({m} : Finset ℕ).powerset) : A = ∅ ∨ A = {m} := by
    by_cases h : m ∈ A
    · exact Or.inr (Subset.antisymm (mem_powerset.mp hA) (singleton_subset_iff.mpr h))
    exact Or.inl (eq_empty_of_forall_notMem fun a ha =>
      h ((mem_singleton.mp (mem_powerset.mp hA ha)) ▸ ha))
  have hg1 : G {m} := by
    apply (hg _).mpr
    intro A hA B hB
    rcases hu A hA with rfl|rfl <;> rcases hu B hB with rfl|rfl <;> simp [hp.ne',Ne.symm hp.ne']
  refine ⟨{m},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr
    (mem_Icc.mpr (by omega))),by simp [hk],hg1,?_,?_,?_,?_⟩⟩
  · simp; omega
  · simp; omega
  · intro A hA B hB
    rcases hu A hA with rfl|rfl <;> rcases hu B hB with rfl|rfl <;> simp <;> omega
  simp; omega

lemma sum_sizes (G : Finset ℕ → Prop) [DecidablePred G] (n w : ℕ) (hp : 0 < w)
    (hw : w ≤ n+1) :
    let P := ((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s)
    P.card = ∑ k ∈ range (n+1), (P.filter fun s => s.card = k+1).card := by
  intro P
  have h0 : (P.filter fun s => s.card = 0) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨hs,hk⟩ := mem_filter.mp hs
    have := (mem_filter.mp hs).2.1
    rw [card_eq_zero.mp hk,sum_empty] at this
    omega
  have hbound : ∀ s ∈ P, s.card ∈ range (n+1+1) := by
    intro s hs
    have ht := card_le_card (mem_powerset.mp (mem_filter.mp hs).1)
    rw [Nat.card_Icc] at ht
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise (s := P) (t := range (n+1+1)) (f := Finset.card)
    (fun s hs => hbound s hs),sum_range_succ',h0,card_empty,add_zero]

lemma even_pair (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (n : ℕ) (he : Even n) (hn : 0 < n) :
    OMA.S_oeis_a275972.a n ≤ OMA.S_oeis_a275972.a (n-1) ∧
    OMA.S_oeis_a275972.a n < OMA.S_oeis_a275972.a (n+1) := by
  let G := fun s : Finset ℕ => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B
  have hg (s) : G s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B := Iff.rfl
  let P := fun w : ℕ => ((Icc 1 w).powerset.filter fun s => s.sum id = w ∧ G s)
  let D := fun j w : ℕ => ((P w).filter fun s => s.card = j).card
  have cmp (k : ℕ) :
      D (k+1) n ≤ D (k+1) (n-1) ∧ D (k+1) n ≤ D (k+1) (n+1) ∧
      (k = 1 → D (k+1) n < D (k+1) (n+1)) := by
    let C := fun w : ℕ => ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧
      c.sum id < w ∧ (∀ z ∈ c, z + c.sum id < w) ∧
      (∀ A ∈ c.powerset, ∀ B ∈ c.powerset, A.sum id + B.sum id ≠ w) ∧ n ≤ 2*c.sum id)
    let b := ((Icc 1 (n+1)).powerset.filter fun c => c.card = k ∧ G c ∧ 2*c.sum id < n).card
    have eq (w : ℕ) (hw : n ≤ w+1) (hw' : w ≤ n+1) :
        D (k+1) w = b + (C w).card := separation G hg k n w he hw hw'
    have h₀ := eq n (by omega) (by omega)
    have h₁ := eq (n-1) (by omega) (by omega)
    have h₂ := eq (n+1) (by omega) (by omega)
    by_cases h : (C n).Nonempty
    · have hp := tail_tests G hg h2 k n he
      obtain ⟨c,hc⟩ := h
      obtain ⟨hk,hn0,_⟩ := hp c hc
      by_cases hw : 512*(k+1)*3^(k+1) ≤ n
      · obtain ⟨hl,hr⟩ := h1 (k+1) n (by omega) he hw
        exact ⟨hl.le,hr.le,fun _ => hr⟩
      have hh : (C n).filter (fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧
      (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1))) = C n :=
        filter_true_of_mem (fun c hc => (hp c hc).2.2)
      have hl : ((C n).filter (fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧
      (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1)))).card ≤ (C (n-1)).card :=
        h3 k n hk he hn0 (lt_of_not_ge hw)
      have hr : ((C n).filter (fun c => ((2^(k+1)+1)*(2^(k+1)+2) ≤ 3 * ((n - c.sum id)^2 + ∑ z ∈ c, z^2) ∧
      (2^k < n - c.sum id ∨ 2^k + 2*(n - c.sum id) ≤ n+1)))).card ≤ (C (n+1)).card :=
        h4 k n hk he hn0 (lt_of_not_ge hw)
      rw [hh] at hl hr
      rw [h₀,h₁,h₂]
      exact ⟨Nat.add_le_add_left hl b,Nat.add_le_add_left hr b,by omega⟩
    rw [h₀,h₁,h₂,not_nonempty_iff_eq_empty.mp h,card_empty,add_zero]
    refine ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,fun hk => ?_⟩
    have ht : 0 < (C (n+1)).card := card_pos.mpr (extra_pair G hg k n hk he hn)
    omega
  have hsum (w : ℕ) (hp : 0 < w) (hw : w ≤ n+1) :
      OMA.S_oeis_a275972.a w = ∑ k ∈ range (n+1), D (k+1) w := sum_sizes G n w hp hw
  have hn2 : 2 ≤ n := by obtain ⟨m,hm⟩ := he; omega
  rw [hsum n hn (by omega),hsum (n-1) (by omega) (by omega),hsum (n+1) (by omega) le_rfl]
  exact ⟨sum_le_sum (fun k _ => (cmp k).1),sum_lt_sum (fun k _ => (cmp k).2.1)
    ⟨1,mem_range.mpr (by omega),(cmp 1).2.2 rfl⟩⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a275972.main := by
  intro h1 h2 h3 h4 n
  constructor
  · intro h
    have hn : 0 < n := by
      by_contra hb
      rw [show n = 0 by omega] at h
      exact (by decide : ¬ OMA.S_oeis_a275972.a 0 < OMA.S_oeis_a275972.a (0+1)) h
    refine ⟨?_,hn⟩
    by_contra he
    have ht : Even (n+1) := by rw [Nat.even_add_one]; exact he
    have hu := (even_pair h1 h2 h3 h4 (n+1) ht (by omega)).1
    rw [Nat.add_sub_cancel] at hu
    exact h.not_ge hu
  rintro ⟨he,hn⟩
  exact (even_pair h1 h2 h3 h4 n he hn).2

end OMA.R_oeis_a275972_R2
