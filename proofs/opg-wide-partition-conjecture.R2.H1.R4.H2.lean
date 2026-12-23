import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R4

/-!
# Wide partitions with two row lengths

For i long rows of length b+d and l short rows of length b, dominance
at b bounds the demand for large symbols in the first b columns.
Reserve the last l rows of a square of side b for the short rows.
In each of the first b columns, select an initial segment of the square
and a set of large symbols, making i choices in total. The frequencies
lie between i-d and i, so the remaining demand fits in d columns.
Decomposing this regular incidence relation into matchings fills the
long rows without changing the reserved cells.
-/

open OMA.S_opg_wide_partition_conjecture Finset
namespace TwoWidths

/- In an array of sets, freq counts the columns containing a symbol. -/
private def freq (J : Finset ℕ) (A : ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  ∑ j ∈ J, if x ∈ A j then 1 else 0

private lemma budget (S : Finset ℕ) (lo hi m : ℕ) (hh : lo ≤ hi)
    (hl : S.card * lo ≤ m) (hu : m ≤ S.card * hi) :
    ∃ q : ℕ → ℕ, (∀ x ∈ S, lo ≤ q x ∧ q x ≤ hi) ∧ ∑ x ∈ S, q x = m := by
  induction S using Finset.induction_on generalizing m with
  | empty => exact ⟨fun _ => 0, by simp, by simp at hu; simp [hu]⟩
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx, Nat.succ_mul] at hl hu
    let t := max lo (m - S.card * hi)
    have hle := Nat.mul_le_mul_left S.card hh
    have ht : lo ≤ t ∧ t ≤ hi ∧ t ≤ m := by unfold t; omega
    obtain ⟨q,hq,he⟩ := ih (m-t) (by unfold t; omega) (by unfold t; omega)
    refine ⟨fun y => if y = x then t else q y, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · simpa using And.intro ht.1 ht.2.1
      · dsimp only
        rw [if_neg (ne_of_mem_of_not_mem hy hx)]
        exact hq y hy
    · rw [sum_insert hx, if_pos rfl, sum_congr (s₂ := S) (g := q) rfl
        (fun y hy => if_neg (ne_of_mem_of_not_mem hy hx)), he]
      omega

/-- Realize symbol frequencies by columns of equal size. At each step
include every symbol that still needs all remaining columns. -/
private lemma allocate (S : Finset ℕ) (n k : ℕ) (q : ℕ → ℕ)
    (hq : ∀ x ∈ S, q x ≤ n) (hs : ∑ x ∈ S, q x = n*k) :
    ∃ A : ℕ → Finset ℕ, (∀ j ∈ range n, A j ⊆ S ∧ (A j).card = k) ∧
      ∀ x ∈ S, freq (range n) A x = q x := by
  induction n generalizing q with
  | zero =>
    refine ⟨fun _ => ∅, by simp, fun x hx => ?_⟩
    simp [freq, Nat.eq_zero_of_le_zero (hq x hx)]
  | succ n ih =>
    let L := S.filter fun x => q x = n+1
    let U := S.filter fun x => 0 < q x
    have hL : L.card ≤ k := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
      rw [← hs, mul_comm, ← sum_const_nat (s := L) (f := q) (m := n+1)
        (fun _ h => (mem_filter.mp h).2)]
      exact sum_le_sum_of_subset (filter_subset _ _)
    have hU : k ≤ U.card := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
      have h := sum_le_card_nsmul U q (n+1) (fun x hx => hq x (mem_filter.mp hx).1)
      rw [smul_eq_mul, mul_comm] at h
      rw [← hs, ← sum_subset (filter_subset (fun x => 0 < q x) S)
        (fun x hx hn => Nat.eq_zero_of_not_pos (fun hp => hn (mem_filter.mpr ⟨hx,hp⟩)))]
      exact h
    have hLU : L ⊆ U := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, by omega⟩
    obtain ⟨B,hLB,hBU,hB⟩ := exists_subsuperset_card_eq hLU hL hU
    have hBS : B ⊆ S := hBU.trans (filter_subset _ _)
    let r := fun x => if x ∈ B then q x - 1 else q x
    have hr (x) (hx : x ∈ S) : r x ≤ n := by
      have := hq x hx
      unfold r
      split
      · omega
      · have : q x ≠ n+1 := fun he => by exact ‹x ∉ B› (hLB (mem_filter.mpr ⟨hx,he⟩))
        omega
    have hadd (x) : r x + (if x ∈ B then 1 else 0) = q x := by
      unfold r
      split
      · have := (mem_filter.mp (hBU ‹x ∈ B›)).2
        omega
      · omega
    have hsum : ∑ x ∈ S, r x = n*k := by
      have he := sum_congr (s₁ := S) rfl (fun x _ => hadd x)
      rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hBS,
        Nat.cast_id, hB, hs, Nat.succ_mul] at he
      omega
    obtain ⟨A,hA,hf⟩ := ih r hr hsum
    refine ⟨fun j => if j = n then B else A j, ?_, ?_⟩
    · intro j hj
      dsimp only
      split
      · exact ⟨hBS,hB⟩
      · exact hA j (mem_range.mpr (by have := mem_range.mp hj; omega))
    · intro x hx
      unfold freq
      simp only [sum_range_succ]
      rw [← hadd x, ← hf x hx]
      congr 1
      exact sum_congr rfl fun j hj => by simp only [if_neg (mem_range.mp hj).ne]

private def Rows (S : Finset ℕ) (k : ℕ) (A : ℕ → Finset ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  (∀ r < k, ∀ j ∈ S, T r j ∈ A j) ∧ (∀ r < k, Set.InjOn (T r) ↑S) ∧
    ∀ j ∈ S, Set.InjOn (fun r => T r j) (Set.Iio k)

/-- Repeatedly remove a matching. Equal degrees give the marriage
condition by counting incidences over any chosen set of columns. -/
private lemma splitRows (S : Finset ℕ) (k : ℕ) (A : ℕ → Finset ℕ)
    (ha : ∀ j ∈ S, A j ⊆ S ∧ (A j).card = k)
    (hf : ∀ x ∈ S, freq S A x = k) : ∃ T, Rows S k A T := by
  induction k generalizing A with
  | zero => exact ⟨fun _ _ => 0, by simp [Rows, Set.InjOn]⟩
  | succ k ih =>
    let B (j : S) := A j.val
    have hall (J : Finset S) : J.card ≤ (J.biUnion B).card := by
      let K := J.image Subtype.val
      let U := J.biUnion B
      have hK : K ⊆ S := by
        intro j hj
        obtain ⟨y,_,rfl⟩ := mem_image.mp hj
        exact y.property
      have hU : U ⊆ S := by
        intro x hx
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
        exact (ha j j.property).1 hj
      have he : ∑ x ∈ U, freq K A x = K.card * (k+1) := by
        unfold freq
        rw [sum_comm]
        apply sum_const_nat
        intro j hj
        have hsub : A j ⊆ U := by
          obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
          exact fun x hx => mem_biUnion.mpr ⟨y,hy,hx⟩
        rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub, Nat.cast_id]
        exact (ha j (hK hj)).2
      have hu := sum_le_card_nsmul U (freq K A) (k+1) (fun x hx => by
        rw [← hf x (hU hx)]
        exact sum_le_sum_of_subset hK)
      rw [he, smul_eq_mul, show K.card = J.card from
        card_image_of_injective _ Subtype.val_injective] at hu
      exact Nat.le_of_mul_le_mul_right hu (Nat.succ_pos k)
    obtain ⟨f,hin,hfB⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
    let g (j : ℕ) := if hj : j ∈ S then f ⟨j,hj⟩ else 0
    have hg (j) (hj : j ∈ S) : g j ∈ A j := by
      rw [show g j = f ⟨j,hj⟩ from dif_pos hj]
      exact hfB ⟨j,hj⟩
    have hgin : Set.InjOn g ↑S := by
      intro j hj l hl he
      change j ∈ S at hj
      change l ∈ S at hl
      unfold g at he
      rw [dif_pos hj, dif_pos hl] at he
      exact congrArg Subtype.val (hin he)
    have heq : S.image g = S := eq_of_subset_of_card_le
      (image_subset_iff.mpr fun j hj => (ha j hj).1 (hg j hj)) (card_image_iff.mpr hgin).ge
    let C j := (A j).erase (g j)
    have hc (j) (hj : j ∈ S) : C j ⊆ S ∧ (C j).card = k := by
      refine ⟨(erase_subset _ _).trans (ha j hj).1, ?_⟩
      unfold C
      rw [card_erase_of_mem (hg j hj), (ha j hj).2, Nat.add_sub_cancel]
    have hfc (x) (hx : x ∈ S) : freq S C x = k := by
      obtain ⟨l,hl,rfl⟩ := mem_image.mp (show x ∈ S.image g by rw [heq]; exact hx)
      have he : freq S C (g l) + 1 = freq S A (g l) := by
        unfold freq
        rw [← show (∑ j ∈ S, if j = l then (1:ℕ) else 0) = 1 by simp [hl],
          ← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        by_cases h : j = l
        · subst j
          simp [C,hg l hl,hl]
        · have hn : g l ≠ g j := fun e => h (hgin hl hj e).symm
          simp [C,h,hn]
      rw [hf _ hx] at he
      omega
    obtain ⟨T,ht,hi,hj⟩ := ih C hc hfc
    refine ⟨fun r j => if r = k then g j else T r j, ?_, ?_, ?_⟩
    · intro r hr j hjs
      dsimp only
      split
      · exact hg j hjs
      · exact (mem_erase.mp (ht r (by omega) j hjs)).2
    · intro r hr
      by_cases h : r = k
      · simpa only [if_pos h] using hgin
      · simpa only [if_neg h] using hi r (by omega)
    · intro j hjs r hr t hts e
      change r < k+1 at hr
      change t < k+1 at hts
      dsimp only at e
      split at e <;> split at e
      · omega
      · exact ((mem_erase.mp (ht t (by omega) j hjs)).1 e.symm).elim
      · exact ((mem_erase.mp (ht r (by omega) j hjs)).1 e).elim
      · exact hj j hjs (show r < k by omega) (show t < k by omega) e

/-- The first b columns can use at most b-l small symbols each.
When the last d columns alone cannot absorb the remaining demand for
large symbols, distribute those symbols first, with equal frequencies. -/
private lemma largePart (b d i l : ℕ) (hl : l ≤ b) (hi : i+l ≤ b+d)
    (hcap : b * (i - (b-l)) ≤ d*i) :
    let D := range (b+d) \ range b
    ∃ A : ℕ → Finset ℕ, (∀ j ∈ range b, A j ⊆ D ∧
      i - (b-l) ≤ (A j).card ∧ (A j).card ≤ i) ∧
      ∀ x ∈ D, i-d ≤ freq (range b) A x ∧ freq (range b) A x ≤ i := by
  intro D
  have hd : D.card = d := by
    unfold D
    rw [card_sdiff_of_subset (range_mono (by omega)), card_range, card_range]
    omega
  let t := i - (b-l)
  have ht : t ≤ d ∧ t ≤ i := by unfold t; omega
  by_cases h : d*(i-d) ≤ b*t
  · have hub : b*t ≤ d*min b i := by
      rcases le_total b i with hb | hb
      · rw [min_eq_left hb,mul_comm d]
        exact Nat.mul_le_mul_left _ ht.1
      · rw [min_eq_right hb]
        exact hcap
    obtain ⟨q,hq,hs⟩ := budget D (i-d) (min b i) (b*t) (by omega)
      (by rw [hd]; exact h) (by rw [hd]; exact hub)
    obtain ⟨A,ha,hf⟩ := allocate D b t q (fun x hx => (hq x hx).2.trans (min_le_left _ _)) hs
    refine ⟨A, fun j hj => ⟨(ha j hj).1, ?_⟩, fun x hx => ?_⟩
    · rw [(ha j hj).2]
      exact ⟨le_rfl,ht.2⟩
    · rw [hf x hx]
      exact ⟨(hq x hx).1,(hq x hx).2.trans (min_le_right _ _)⟩
  · have hu : d*(i-d) ≤ b*min d i := by
      rcases le_total d i with he | he
      · rw [min_eq_left he, mul_comm b]
        exact Nat.mul_le_mul_left _ (by omega)
      · simp [Nat.sub_eq_zero_of_le he, he]
    obtain ⟨q,hq,hs⟩ := budget (range b) t (min d i) (d*(i-d)) (by omega)
      (by rw [card_range]; omega) (by rw [card_range]; exact hu)
    obtain ⟨C,hc,hf⟩ := allocate (range b) d (i-d) q
      (fun x hx => (hq x hx).2.trans (min_le_left _ _)) hs
    let A (j : ℕ) := (range d).filter (fun y => j ∈ C y) |>.image (b + ·)
    have hm (x j : ℕ) : b+x ∈ A j ↔ x < d ∧ j ∈ C x := by
      simp [A]
    refine ⟨A,fun j hj => ⟨?_,?_⟩,fun x hx => ?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have := mem_range.mp (mem_filter.mp hy).1
      simp only [D,mem_sdiff,mem_range]
      omega
    · have he := hf j hj
      unfold freq at he
      rw [sum_boole,Nat.cast_id] at he
      unfold A
      rw [card_image_of_injective _ (add_right_injective b),he]
      exact ⟨(hq j hj).1,(hq j hj).2.trans (min_le_right _ _)⟩
    · simp only [D,mem_sdiff,mem_range] at hx
      obtain ⟨y,hy,rfl⟩ : ∃ y < d, x = b+y := ⟨x-b,by omega,by omega⟩
      have he : freq (range b) A (b+y) = i-d := by
        simp only [freq,hm,hy,true_and,sum_boole,filter_mem_eq_inter,
          inter_eq_right.mpr (hc y (mem_range.mpr hy)).1,Nat.cast_id,(hc y (mem_range.mpr hy)).2]
      omega

private lemma prefixFreq (b : ℕ) (T : ℕ → ℕ → ℕ)
    (hT : Rows (range b) b (fun _ => range b) T) (k : ℕ) (hk : k ≤ b)
    (x : ℕ) (hx : x ∈ range b) :
    freq (range b) (fun j => (range k).image (fun r => T r j)) x = k := by
  have he (j) (hj : j ∈ range b) :
      (if x ∈ (range k).image (fun r => T r j) then (1:ℕ) else 0) =
      ∑ r ∈ range k, if T r j = x then 1 else 0 := by
    have hin : Set.InjOn (fun r => T r j) ↑(range k) :=
      (hT.2.2 j hj).mono (fun _ hr => (mem_range.mp hr).trans_le hk)
    rw [← sum_image hin (f := fun y => if y = x then (1:ℕ) else 0)]
    simp
  unfold freq
  rw [sum_congr rfl he, sum_comm]
  have hs (r) (hr : r ∈ range k) :
      ∑ j ∈ range b, (if T r j = x then (1:ℕ) else 0) = 1 := by
    have hrb := (mem_range.mp hr).trans_le hk
    have hin := hT.2.1 r hrb
    have him : (range b).image (T r) = range b := eq_of_subset_of_card_le
      (image_subset_iff.mpr (hT.1 r hrb)) (card_image_iff.mpr hin).ge
    rw [← sum_image hin (f := fun y => if y = x then (1:ℕ) else 0),him]
    simp [hx]
  rw [sum_const_nat hs,card_range,mul_one]

private lemma freq_mono {J : Finset ℕ} {A B : ℕ → Finset ℕ}
    (h : ∀ j ∈ J, A j ⊆ B j) (x : ℕ) : freq J A x ≤ freq J B x := by
  apply sum_le_sum
  intro j hj
  by_cases hx : x ∈ A j
  · simp [hx,h j hj hx]
  · simp [hx]

/-- Reserve the last l rows of a square of side b for the short rows.
For the long rows take variable initial segments in those columns. -/
private lemma initial (b d i l : ℕ) (hl : l ≤ b) (hi : i+l ≤ b+d)
    (hcap : b * (i - (b-l)) ≤ d*i) :
    ∃ A : ℕ → Finset ℕ, ∃ T : ℕ → ℕ → ℕ,
      (∀ j ∈ range b, A j ⊆ range (b+d) ∧ (A j).card = i) ∧
      (∀ x ∈ range (b+d), i-d ≤ freq (range b) A x ∧ freq (range b) A x ≤ i) ∧
      Rows (range b) l (fun j => range b \ A j) T := by
  obtain ⟨G,hg,hfg⟩ := largePart b d i l hl hi hcap
  obtain ⟨U,hu⟩ := splitRows (range b) b (fun _ => range b)
    (fun _ _ => ⟨Subset.rfl,card_range _⟩) (fun x hx => by simp [freq,hx])
  let m j := i - (G j).card
  have hm (j) (hj : j ∈ range b) : i-d ≤ m j ∧ m j ≤ b-l ∧ m j ≤ i := by
    have h := hg j hj
    have hc := card_le_card h.1
    rw [card_sdiff_of_subset (range_mono (by omega)),card_range,card_range] at hc
    unfold m
    omega
  let P (k j : ℕ) := (range k).image (fun r => U r j)
  let A j := P (m j) j ∪ G j
  have hp (j) (hj : j ∈ range b) : P (m j) j ⊆ range b := by
    apply image_subset_iff.mpr
    intro r hr
    exact hu.1 r (by have := mem_range.mp hr; have := hm j hj; omega) j hj
  refine ⟨A,fun r => U (b-l+r),?_,?_,?_,?_,?_⟩
  · intro j hj
    have h := hg j hj
    have hd : Disjoint (P (m j) j) (G j) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (h.1 hy)).2 (hp j hj hx)
    refine ⟨union_subset ((hp j hj).trans (range_mono (by omega))) (h.1.trans sdiff_subset),?_⟩
    have hin : Set.InjOn (fun r => U r j) ↑(range (m j)) :=
      (hu.2.2 j hj).mono (fun r hr => by
        change r < b
        have := mem_range.mp hr
        have := hm j hj
        omega)
    unfold A
    rw [card_union_of_disjoint hd]
    unfold P
    rw [card_image_iff.mpr hin, card_range]
    unfold m
    omega
  · intro x hx
    by_cases hb : x ∈ range b
    · have he : freq (range b) A x = freq (range b) (fun j => P (m j) j) x := by
        apply sum_congr rfl
        intro j hj
        have hn : x ∉ G j := fun h => (mem_sdiff.mp ((hg j hj).1 h)).2 hb
        simp [A,hn]
      rw [he]
      constructor
      · rw [← prefixFreq b U hu (i-d) (by omega) x hb]
        exact freq_mono (fun j hj => image_mono _ (range_mono (hm j hj).1)) x
      · have h := prefixFreq b U hu (min b i) (min_le_left _ _) x hb
        apply le_trans _ (h.le.trans (min_le_right _ _))
        exact freq_mono (fun j hj => image_mono _ (range_mono (by have := hm j hj; omega))) x
    · have he : freq (range b) A x = freq (range b) G x := by
        apply sum_congr rfl
        intro j hj
        have hn : x ∉ P (m j) j := fun h => hb (hp j hj h)
        simp [A,hn]
      rw [he]
      exact hfg x (mem_sdiff.mpr ⟨hx,hb⟩)
  · intro r hr j hj
    have hb : b-l+r < b := by omega
    have hx := hu.1 _ hb j hj
    refine mem_sdiff.mpr ⟨hx,fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨s,hs,e⟩ := mem_image.mp h
      have hmj := hm j hj
      have hs' := mem_range.mp hs
      have := hu.2.2 j hj (show s < b by omega) hb e
      omega
    · exact (mem_sdiff.mp ((hg j hj).1 h)).2 hx
  · exact fun r hr => hu.2.1 _ (by omega)
  · intro j hj r hr s hs he
    change r < l at hr
    change s < l at hs
    exact Nat.add_left_cancel (hu.2.2 j hj (show b-l+r < b by omega)
      (show b-l+s < b by omega) he)

private lemma rectangles (b d i l : ℕ) (hl : l ≤ b) (hi : i+l ≤ b+d)
    (hcap : b * (i - (b-l)) ≤ d*i) :
    ∃ A : ℕ → Finset ℕ, ∃ T U : ℕ → ℕ → ℕ,
      (∀ j ∈ range (b+d), A j ⊆ range (b+d)) ∧
      Rows (range (b+d)) i A T ∧ Rows (range b) l (fun j => range b \ A j) U := by
  obtain ⟨B,U,hb,hf,hu⟩ := initial b d i l hl hi hcap
  let q x := i - freq (range b) B x
  have hsum : ∑ x ∈ range (b+d), freq (range b) B x = b*i := by
    unfold freq
    rw [sum_comm, sum_const_nat (m := i),card_range]
    intro j hj
    rw [sum_boole, filter_mem_eq_inter,inter_eq_right.mpr (hb j hj).1,Nat.cast_id,(hb j hj).2]
  have hq : ∑ x ∈ range (b+d), q x = d*i := by
    have he : ∑ x ∈ range (b+d), (q x + freq (range b) B x) = (b+d)*i := by
      rw [sum_const_nat (m := i),card_range]
      exact fun x hx => Nat.sub_add_cancel (hf x hx).2
    rw [sum_add_distrib,hsum,add_mul] at he
    omega
  obtain ⟨C,hc,hfc⟩ := allocate (range (b+d)) d i q
    (fun x hx => by unfold q; have := hf x hx; omega) hq
  let A j := if j < b then B j else C (j-b)
  have ha (j) (hj : j ∈ range (b+d)) : A j ⊆ range (b+d) ∧ (A j).card = i := by
    unfold A
    split
    · exact hb j (mem_range.mpr ‹j < b›)
    · exact hc _ (mem_range.mpr (by have := mem_range.mp hj; omega))
  have hfa (x) (hx : x ∈ range (b+d)) : freq (range (b+d)) A x = i := by
    unfold freq
    rw [sum_range_add]
    have he : ∑ j ∈ range b, (if x ∈ A j then (1:ℕ) else 0) = freq (range b) B x := by
      apply sum_congr rfl
      intro j hj
      simp [A,mem_range.mp hj]
    rw [he]
    have he' : ∑ j ∈ range d, (if x ∈ A (b+j) then (1:ℕ) else 0) = freq (range d) C x := by
      apply sum_congr rfl
      intro j _
      simp [A]
    rw [he',hfc x hx]
    exact Nat.add_sub_of_le (hf x hx).2
  obtain ⟨T,ht⟩ := splitRows _ _ A ha hfa
  refine ⟨A,T,U,fun j hj => (ha j hj).1,ht,?_,hu.2⟩
  intro r hr j hj
  simpa [A,mem_range.mp hj] using hu.1 r hr j hj

private def shape (a b i l : ℕ) := Multiset.replicate i a + Multiset.replicate l b

private lemma sorted {a b i l : ℕ} (h : b ≤ a) :
    sortedParts (shape a b i l) = List.replicate i a ++ List.replicate l b := by
  have he : ((List.replicate i a ++ List.replicate l b : List ℕ) : Multiset ℕ) =
      shape a b i l := by
    rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]; rfl
  rw [sortedParts,← he,Multiset.coe_sort]
  apply List.mergeSort_eq_self
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate_of_refl,List.pairwise_replicate_of_refl,?_⟩
  intro x hx y hy
  simp only [List.mem_replicate] at hx hy
  omega

private lemma width {a b i l : ℕ} (hab : b ≤ a) (hb : 0 < b) (hi : 0 < i) (hl : 0 < l)
    (hw : IsWide (shape a b i l)) :
    l ≤ b ∧ i+l ≤ a ∧ b * (i - (b-l)) ≤ (a-b)*i := by
  have bound (k : ℕ) (hk : k ≤ b) :
      k*(i+l) ≤ min k i * a + min (k-i) l * b := by
    have hs : b ≤ (shape a b i l).sup :=
      Multiset.le_sup (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨hl.ne',rfl⟩)))
    have he : ((conjugate (shape a b i l)).take k).sum = k*(i+l) := by
      rw [conjugate,← List.map_take,List.take_range,min_eq_left (hk.trans hs)]
      have hc (j : ℕ) (hj : j ∈ List.range k) :
          (shape a b i l).countP (fun p => j < p) = i+l := by
        have he : (shape a b i l).card = i+l := by simp [shape]
        rw [← he]
        apply Multiset.countP_eq_card.mpr
        intro p hp
        simp only [shape,Multiset.mem_add,Multiset.mem_replicate] at hp
        have := List.mem_range.mp hj
        omega
      rw [List.map_congr_left (g := fun _ => i+l) hc]
      simp
    have h := hw _ le_rfl k
    rw [he,sorted hab,List.take_append] at h
    simpa [List.take_replicate, min_comm] using h
  have htot : i+l ≤ a := by
    have h := bound 1 hb
    rw [min_eq_left hi,Nat.sub_eq_zero_of_le hi] at h
    simpa using h
  have hshort : l ≤ b := by
    let m := Multiset.replicate l b
    have hle : m ≤ shape a b i l := by
      unfold shape m
      exact le_add_self
    have h := hw m hle 1
    have hp : ∀ p ∈ m, 0 < p := by
      intro p hp
      have := (Multiset.mem_replicate.mp hp).2
      omega
    have hn : m ≠ 0 := by
      intro he
      have : m.card = 0 := by rw [he]; rfl
      simp [m] at this
      omega
    rw [OMA.R_opg_wide_partition_conjecture_R2_H1_R4.conjugate_take_one hn hp,
      Multiset.countP_eq_card.mpr hp] at h
    have hm : sortedParts m = List.replicate l b := by
      simpa [shape,m] using (sorted (i := l) (l := 0) (le_refl b))
    rw [hm] at h
    simpa [m,List.take_replicate,min_eq_left (show 1 ≤ l from hl)] using h
  refine ⟨hshort,htot,?_⟩
  by_cases hz : i ≤ b-l
  · simp [Nat.sub_eq_zero_of_le hz]
  by_cases hi' : i ≤ b
  · have h := bound b le_rfl
    rw [min_eq_right hi',min_eq_left (by omega)] at h
    have h1 : i-(b-l)+b = i+l := by omega
    have h2 : a-b+b = a := by omega
    have h3 : b-i+i = b := by omega
    nlinarith [congrArg (b * ·) h1,congrArg (· * i) h2,congrArg (· * b) h3]
  · rw [mul_comm (a-b)]
    exact Nat.mul_le_mul (by omega) (by omega)

private lemma tableau {a b i l : ℕ} (hab : b ≤ a)
    (A : ℕ → Finset ℕ) (T U : ℕ → ℕ → ℕ)
    (ha : ∀ j ∈ range a, A j ⊆ range a)
    (ht : Rows (range a) i A T)
    (hu : Rows (range b) l (fun j => range b \ A j) U) :
    IsLatin (shape a b i l) := by
  have hrow (r : ℕ) : rowLen (shape a b i l) r =
      if r < i then a else if r-i < l then b else 0 := by
    rw [rowLen, sorted hab]
    by_cases hr : r < i
    · rw [if_pos hr, List.getD_append _ _ _ _ (by simpa using hr)]
      exact List.getD_replicate _ hr
    rw [if_neg hr,List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
    split
    · exact List.getD_replicate _ (by assumption)
    · exact List.getD_eq_default _ _ (by simp; omega)
  let F r := if r < i then T r else U (r-i)
  refine ⟨fun r j => F r j + 1, ?_, ?_⟩
  · intro r
    rw [hrow]
    by_cases hr : r < i
    · rw [if_pos hr]
      constructor
      · intro j hj
        have hx := mem_range.mp (ha j (mem_range.mpr hj) (ht.1 r hr j (mem_range.mpr hj)))
        simp only [F,if_pos hr,mem_Icc]
        omega
      · intro j hj k hk he
        simp only [F,if_pos hr,Nat.add_right_cancel_iff] at he
        exact ht.2.1 r hr (mem_range.mpr hj) (mem_range.mpr hk) he
    rw [if_neg hr]
    by_cases hs : r-i < l
    · rw [if_pos hs]
      constructor
      · intro j hj
        have hx := mem_range.mp (mem_sdiff.mp (hu.1 _ hs j (mem_range.mpr hj))).1
        simp only [F,if_neg hr,mem_Icc]
        omega
      · intro j hj k hk he
        simp only [F,if_neg hr,Nat.add_right_cancel_iff] at he
        exact hu.2.1 _ hs (mem_range.mpr hj) (mem_range.mpr hk) he
    · simp [hs,Set.InjOn]
  · intro r s j hne hr hs he
    rw [hrow] at hr hs
    have e : F r j = F s j := Nat.add_right_cancel he
    unfold F at e
    split at e <;> split at e
    · exact hne (ht.2.2 j (mem_range.mpr (by split_ifs at hr; omega))
        (show r < i by assumption) (show s < i by assumption) e)
    · split_ifs at hr hs <;> try omega
      have hx := ht.1 r (by omega) j (mem_range.mpr hr)
      exact (mem_sdiff.mp (hu.1 (s-i) (by omega) j (mem_range.mpr hs))).2 (e ▸ hx)
    · split_ifs at hr hs <;> try omega
      have hx := ht.1 s (by omega) j (mem_range.mpr hs)
      exact (mem_sdiff.mp (hu.1 (r-i) (by omega) j (mem_range.mpr hr))).2 (e.symm ▸ hx)
    · split_ifs at hr hs <;> try omega
      have := hu.2.2 j (mem_range.mpr hr) (show r-i < l by omega) (show s-i < l by omega) e
      omega

end TwoWidths

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H1_R4.H2 := by
  intro n lam hr hw
  obtain ⟨a,b,i,l,hi,hl,hba,he⟩ := hr
  have hb : 0 < b := lam.parts_pos (by
    rw [he]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩)))
  rw [he] at hw ⊢
  obtain ⟨h1,h2,h3⟩ := TwoWidths.width (i := i) (l := l) hba.le hb (by omega) (by omega) hw
  obtain ⟨A,T,U,ha,ht,hu⟩ := TwoWidths.rectangles b (a-b) i l h1 (by omega) h3
  rw [Nat.add_sub_of_le hba.le] at ha ht
  exact TwoWidths.tableau hba.le A T U ha ht hu

