import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1

/- A four-column cut lemma for the disjoint-set model of the reduction by
danwahl. A vertex meeting at least three columns forces the graph on the
four columns to be a star or independent. For a star, count rows meeting
one, two or three of the leaves and apply the two opposite cuts.

In the independent case, a failed cut supplies a column y meeting at least
five rows on each side. Minimum degree leaves at least three rows missing
y on each side. On one side all rows missing y must be empty. Putting the
empty rows together with the four columns then gives a cheaper cut. -/

open Finset
open scoped Classical
noncomputable section
namespace Quad

abbrev V := Fin 22
abbrev Row := Finset V
abbrev X (P Q : Row) := (P ∪ Q)ᶜ
def A (P Q : Row) (t : V → Row) (i j : V) : Prop :=
  i ∈ t j ∨ j ∈ t i ∨ ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
def N (P Q : Row) (t : V → Row) (i : V) : Row := univ.filter (A P Q t i)
def Good (P Q : Row) (t : V → Row) : Prop :=
  ∃ c : V → Bool, (∑ i, ∑ j, if A P Q t i j ∧ c i = c j then (1:ℕ) else 0) < 34
def load (P S : Row) (t : V → Row) := ∑ i ∈ P, (t i ∩ S).card

structure Data (P Q : Row) (t : V → Row) : Prop where
  dis : Disjoint P Q
  p : 8 ≤ P.card
  q : 8 ≤ Q.card
  size : (X P Q).card = 4
  sub : ∀ i, t i ⊆ X P Q
  irr : ∀ i, i ∉ t i
  ep : ∃ i ∈ P, t i = ∅
  eq : ∃ i ∈ Q, t i = ∅
  sym : ∀ i ∈ X P Q, ∀ j ∈ X P Q, j ∈ t i ↔ i ∈ t j
  tri : ∀ i j, A P Q t i j → Disjoint (N P Q t i) (N P Q t j)
  sat : ∀ i j, i ≠ j → ¬ A P Q t i j → ¬ Disjoint (N P Q t i) (N P Q t j)
  deg : ∀ i, 7 ≤ (N P Q t i).card
  low : (univ.filter (fun i => (N P Q t i).card ≤ 7)).card ≤ 9
  big : ∃ i ∈ P ∪ Q, 3 ≤ (t i).card

variable {P Q : Row} {t : V → Row}

private theorem flipA (P Q : Row) (t : V → Row) : A Q P t = A P Q t := by
  funext i j
  unfold A; apply propext; tauto

theorem Good.swap (h : Good P Q t) : Good Q P t := by
  unfold Good at *
  simp only [flipA P Q t]
  exact h

theorem Data.swap (h : Data P Q t) : Data Q P t := by
  have x : X Q P = X P Q := by unfold X; rw [union_comm]
  have n : N Q P t = N P Q t := by unfold N; rw [flipA P Q t]
  refine ⟨h.dis.symm,h.q,h.p,x.symm ▸ h.size,?_,h.irr,h.eq,h.ep,?_,?_,?_,?_,?_,?_⟩
  · rw [x]; exact h.sub
  · rw [x]; exact h.sym
  · rw [n, flipA P Q t]; exact h.tri
  · rw [n, flipA P Q t]; exact h.sat
  · rw [n]; exact h.deg
  · rw [n]; exact h.low
  · rw [union_comm]; exact h.big

theorem outside (_h : Data P Q t) {i : V} (hi : i ∈ P) : i ∉ X P Q := by
  simp [X, hi]

theorem withinP (h : Data P Q t) {i j : V} (hi : i ∈ P) (hj : j ∈ P) : ¬ A P Q t i j := by
  have a : i ∉ t j := fun z => outside h hi (h.sub j z)
  have b : j ∉ t i := fun z => outside h hj (h.sub i z)
  simp [A, a,b, disjoint_left.mp h.dis hi, disjoint_left.mp h.dis hj]

theorem px (h : Data P Q t) {i j : V} (hi : i ∈ P) (hj : j ∈ X P Q) :
    A P Q t i j ↔ j ∈ t i := by
  have a : i ∉ t j := fun z => outside h hi (h.sub j z)
  have b := mem_compl.mp hj
  simp only [mem_union, not_or] at b
  simp [A,a,b]

theorem xx (h : Data P Q t) {i j : V} (hi : i ∈ X P Q) (hj : j ∈ X P Q) :
    A P Q t i j ↔ j ∈ t i := by
  have b := mem_compl.mp hi
  simp only [mem_union, not_or] at b
  simp [A,b,h.sym i hi j hj]

theorem pq (h : Data P Q t) {i j : V} (hi : i ∈ P) (hj : j ∈ Q) :
    A P Q t i j ↔ Disjoint (t i) (t j) := by
  have a : i ∉ t j := fun z => outside h hi (h.sub j z)
  have b : j ∉ t i := fun z => mem_compl.mp (h.sub i z) (mem_union_right P hj)
  simp [A,hi,hj,a,b]

def M (P Q : Row) (t : V → Row) (U W : Row) :=
  ∑ i ∈ U, ∑ j ∈ W, if A P Q t i j then (1:ℕ) else 0

theorem M_sym (P Q : Row) (t : V → Row) (U W : Row) : M P Q t U W = M P Q t W U := by
  unfold M
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  have e : A P Q t i j ↔ A P Q t j i := by unfold A;rw [disjoint_comm];tauto
  simp [e]

theorem M_expand (U W : Row) (hu : Disjoint U W) :
    M P Q t (U ∪ W) (U ∪ W) = M P Q t U U + M P Q t W W + 2 * M P Q t U W := by
  have e := M_sym P Q t W U
  unfold M at *
  simp only [sum_union hu, sum_add_distrib]
  omega

theorem M_split (ng : ¬ Good P Q t) (U W : Row) (hu : Disjoint U W) (hw : U ∪ W = univ) :
    34 ≤ M P Q t U U + M P Q t W W := by
  let c : V → Bool := fun i => decide (i ∈ U)
  by_contra! h
  apply ng
  refine ⟨c, ?_⟩
  have hh (i : V) : i ∉ U ↔ i ∈ W := by
    have := mem_union.mp (show i ∈ U ∪ W by simp [hw])
    exact ⟨fun hi => this.resolve_left hi, fun hi => disjoint_right.mp hu hi⟩
  rw [← hw,sum_union hu]
  apply lt_of_eq_of_lt _ h
  unfold M
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_union hu]
    conv_rhs => rw [← Nat.add_zero (∑ j ∈ U, _)]
    congr 1
    · exact sum_congr rfl fun j hj => by simp [c,hi,hj]
    · exact sum_eq_zero fun j hj => by simp [c,hi,disjoint_right.mp hu hj]
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_union hu]
    have hn := (hh i).mpr hi
    conv_rhs => rw [← Nat.zero_add (∑ j ∈ W, _)]
    congr 1
    · exact sum_eq_zero fun j hj => by simp [c,hn,hj]
    · exact sum_congr rfl fun j hj => by simp [c,hn,disjoint_right.mp hu hj]

theorem zeroP (h : Data P Q t) {S : Row} (hs : S ⊆ P) : M P Q t S S = 0 :=
  sum_eq_zero fun _ hi => sum_eq_zero fun _ hj => if_neg (withinP h (hs hi) (hs hj))

theorem Mx (h : Data P Q t) {S : Row} (hs : S ⊆ X P Q) :
    M P Q t P S = load P S t ∧ M P Q t S S = load S S t := by
  have a (i : V) (he : ∀ j ∈ S, A P Q t i j ↔ j ∈ t i) :
      (∑ j ∈ S, if A P Q t i j then (1:ℕ) else 0) = (t i ∩ S).card := by
    rw [Finset.sum_boole]
    apply congrArg Finset.card
    ext j
    by_cases hj : j ∈ S
    · simp [hj, he j hj]
    · simp [hj]
  exact ⟨sum_congr rfl fun i hi => a i fun _ hj => px h hi (hs hj),
    sum_congr rfl fun i hi => a i fun _ hj => xx h (hs hi) (hs hj)⟩

theorem flipM (P Q : Row) (t : V → Row) (U W : Row) :
    M Q P t U W = M P Q t U W := by unfold M; simp only [flipA P Q t]

theorem noPX {U W : Row} (hu : U ⊆ P) (hw : W ⊆ X P Q) : Disjoint U W :=
  disjoint_left.mpr fun _ hi hj => mem_compl.mp (hw hj) (mem_union_left Q (hu hi))
theorem block_cut {P Q : Row} {t : V → Row} (h : Data P Q t) (ng : ¬ Good P Q t)
    {Y : Row} (hy : Y ⊆ X P Q) :
    34 ≤ 2 * (load P (X P Q \ Y) t + load Q Y t) +
      (∑ i ∈ X P Q \ Y, (t i ∩ (X P Q \ Y)).card) +
      (∑ i ∈ Y, (t i ∩ Y).card) := by
  let S := X P Q \ Y
  have hs : S ⊆ X P Q := sdiff_subset
  have hd : Disjoint (P ∪ S) (Q ∪ Y) := by
    have d : Disjoint Q S := disjoint_left.mpr fun _ hi hj =>
      mem_compl.mp (hs hj) (mem_union_right P hi)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h.dis,noPX (Subset.refl P) hy⟩,
      disjoint_union_right.mpr ⟨d.symm,sdiff_disjoint⟩⟩
  have hw : (P ∪ S) ∪ (Q ∪ Y) = univ := by
    rw [show (P ∪ S) ∪ (Q ∪ Y) = (P ∪ Q) ∪ (S ∪ Y) by ac_rfl,
      show S ∪ Y = X P Q from sdiff_union_of_subset hy]
    exact union_compl _
  have g := M_split ng _ _ hd hw
  have hq : Y ⊆ X Q P := by unfold X; rw [union_comm]; exact hy
  rw [M_expand _ _ (noPX (Subset.refl P) hs), ← flipM P Q t (Q ∪ Y) (Q ∪ Y),
    M_expand _ _ (noPX (Subset.refl Q) hq),zeroP h (Subset.refl P),zeroP h.swap (Subset.refl Q),
    (Mx h hs).1,(Mx h hs).2,(Mx h.swap hq).1,(Mx h.swap hq).2] at g
  change 34 ≤ 2 * (load P S t + load Q Y t) + load S S t + load Y Y t
  omega

def NoneX (P Q : Row) (t : V → Row) := ∀ i ∈ X P Q, t i = ∅

theorem NoneX.swap (z : NoneX P Q t) : NoneX Q P t := by
  unfold NoneX X at *
  rw [union_comm]
  exact z

def hit (P : Row) (t : V → Row) (y : V) := P.filter (fun i => y ∈ t i)
def blank (P : Row) (t : V → Row) := P.filter (fun i => t i = ∅)
def rest (P : Row) (t : V → Row) (y : V) := P \ hit P t y

theorem hit_sub (P : Row) (t : V → Row) (y : V) : hit P t y ⊆ P := filter_subset _ _

theorem rest_sum (P : Row) (t : V → Row) (y : V) :
    (rest P t y).card + (hit P t y).card = P.card := by
  rw [rest,card_sdiff_add_card_eq_card (hit_sub P t y)]

theorem full_load (h : Data P Q t) (ng : ¬ Good P Q t) (z : NoneX P Q t) :
    17 ≤ ∑ i ∈ P, (t i).card := by
  have g := block_cut h ng (empty_subset _)
  have he : ∑ i ∈ X P Q, (t i).card = 0 := sum_eq_zero fun i hi => by rw [z i hi,card_empty]
  simp only [sdiff_empty,load,inter_empty,card_empty,sum_const_zero,add_zero] at g
  have hL (S : Row) : (∑ i ∈ S, (t i ∩ X P Q).card) = ∑ i ∈ S, (t i).card :=
    sum_congr rfl fun i _ => by rw [inter_eq_left.mpr (h.sub i)]
  rw [hL, hL, he] at g
  omega

theorem heavy (h : Data P Q t) (ng : ¬ Good P Q t) (z : NoneX P Q t) :
    ∃ y ∈ X P Q, 5 ≤ (hit P t y).card ∧ 5 ≤ (hit Q t y).card := by
  by_contra! hsmall
  let S := (X P Q).filter fun y => 5 ≤ (hit P t y).card
  have hs : S ⊆ X P Q := filter_subset _ _
  have g := block_cut h ng hs
  have he (U : Row) (hu : U ⊆ X P Q) : load U U t = 0 := by
    exact sum_eq_zero fun i hi => by rw [z i (hu hi)];simp
  change 34 ≤ 2 * (load P _ t + load Q S t) + load _ _ t + load S S t at g
  rw [he _ sdiff_subset,he S hs] at g
  have hc (W U : Row) (hw : ∀ y ∈ U, (hit W t y).card ≤ 4) :
      load W U t ≤ U.card * 4 := by
    have hh (i : V) : (t i ∩ U).card = ∑ y ∈ U, if y ∈ t i then (1:ℕ) else 0 := by
      rw [sum_boole]
      congr 1
      ext y
      simp [and_comm]
    unfold load
    simp_rw [hh]
    rw [sum_comm]
    simpa only [sum_const, smul_eq_mul] using (sum_le_sum
      (s := U) (f := fun y => ∑ i ∈ W, if y ∈ t i then (1:ℕ) else 0)
      (g := fun _ => 4) (fun y hy => by rw [sum_boole]; exact hw y hy))
  have a := hc P (X P Q \ S) (by
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact Nat.le_of_not_gt fun h5 => hn (mem_filter.mpr ⟨hy,h5⟩))
  have b := hc Q S (fun y hy => Nat.le_of_lt_succ (hsmall y (hs hy) (mem_filter.mp hy).2))
  have := card_sdiff_add_card_eq_card hs
  have := h.size
  omega

theorem stOutside {P Q : Row} {t : V → Row} (h : Data P Q t) {i : V} (hi : i ∈ P)
    (U : Row) (hu : U ⊆ Q) (hd : ∀ j ∈ U, ¬Disjoint (t i) (t j)) :
    (N P Q t i).card + U.card ≤ Q.card + (t i).card := by
  have miss : i ∉ Q := fun iq => disjoint_left.mp h.dis hi iq
  have incl : N P Q t i ⊆ (Q \ U) ∪ t i := by
    intro j hj
    rcases (mem_filter.mp hj).2 with ij | ji | ⟨pq,dis⟩
    · exact (mem_compl.mp (h.sub j ij) (mem_union_left _ hi)).elim
    · exact mem_union_right _ ji
    · have jq : j ∈ Q := (pq.resolve_right fun h => miss h.1).2
      exact mem_union_left _ (mem_sdiff.mpr ⟨jq,fun u => hd j u dis⟩)
  have size := (card_le_card incl).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hu] at size
  have := card_le_card hu
  omega



private theorem blank_sub (S : Row) (t : V → Row) : blank S t ⊆ S := filter_subset _ _

private theorem blanks_rest (S : Row) (t : V → Row) (y : V) :
    blank S t ⊆ rest S t y := by
  intro i hi
  obtain ⟨is,empty⟩ := mem_filter.mp hi
  exact mem_sdiff.mpr ⟨is,fun h => by simpa [empty] using (mem_filter.mp h).2⟩

private theorem blank_zero (h : Data P Q t) :
    M P Q t (blank P t) (X P Q) = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  have eq := (mem_filter.mp hi).2
  rw [if_neg]
  rw [px h (blank_sub _ _ hi) hj,eq]
  simp

private theorem M_at_most (P Q : Row) (t : V → Row) (U W : Row) :
    M P Q t U W ≤ U.card * W.card := by
  unfold M
  simp_rw [sum_boole]
  exact (sum_le_card_nsmul _ _ _ (fun i _ => card_filter_le _ _)).trans_eq (smul_eq_mul _ _)

private theorem blank_left (h : Data P Q t) (z : NoneX P Q t) :
    M P Q t ((blank P t ∪ blank Q t) ∪ X P Q) ((blank P t ∪ blank Q t) ∪ X P Q) ≤
      2 * ((blank P t).card * (blank Q t).card) := by
  have b := h.dis.mono (blank_sub P t) (blank_sub Q t)
  have noQ : ∀ {U : Row}, U ⊆ Q → M P Q t U U = 0 := by
    intro U hU
    rw [←flipM P Q t U U,zeroP h.swap hU]
  have xq : X P Q = X Q P := by unfold X; rw [union_comm]
  have cross := blank_zero h.swap
  rw [flipM P Q t,←xq] at cross
  have dis : Disjoint (blank P t ∪ blank Q t) (X P Q) := by
    refine disjoint_union_left.mpr ⟨noPX (blank_sub _ _) (Subset.refl _),?_⟩
    rw [xq]
    exact noPX (blank_sub _ _) (Subset.refl _)
  have xx₀ : M P Q t (X P Q) (X P Q) = 0 := by
    rw [(Mx h (Subset.refl _)).2]
    exact sum_eq_zero fun i hi => by rw [z i hi]; simp
  have cross₀ : M P Q t (blank P t ∪ blank Q t) (X P Q) = 0 := by
    unfold M at *
    rw [sum_union b,cross,add_zero]
    exact blank_zero h
  rw [M_expand _ _ dis, M_expand _ _ b,zeroP h (blank_sub _ _),
    noQ (blank_sub _ _),xx₀,cross₀,zero_add,zero_add,add_zero,mul_zero,add_zero]
  exact Nat.mul_le_mul_left _ (M_at_most _ _ _ _ _)

private theorem blank_right (h : Data P Q t) (y : V) (r : ℕ)
    (hb : ∀ j ∈ rest Q t y, t j ≠ ∅ →
        ((hit P t y).filter (fun i => Disjoint (t i) (t j))).card ≤ r) :
    M P Q t (hit P t y ∪ (Q \ blank Q t)) (hit P t y ∪ (Q \ blank Q t)) ≤
      2 * (((rest Q t y).card - (blank Q t).card) * r) := by
  have dis := h.dis.mono (hit_sub P t y) (show Q \ blank Q t ⊆ Q from sdiff_subset)
  have noQ : M P Q t (Q \ blank Q t) (Q \ blank Q t) = 0 := by
    rw [← flipM P Q t, zeroP h.swap sdiff_subset]
  rw [M_expand _ _ dis,zeroP h (hit_sub _ _ _),noQ,zero_add,zero_add]
  apply Nat.mul_le_mul_left
  let R := rest Q t y \ blank Q t
  have cnt (j : V) (hj : j ∈ Q \ blank Q t) :
      (∑ i ∈ hit P t y, if A P Q t i j then (1:ℕ) else 0) ≤ if j ∈ R then r else 0 := by
    obtain ⟨jq,jb⟩ := mem_sdiff.mp hj
    by_cases jy : y ∈ t j
    · apply le_trans (b := 0) _ (Nat.zero_le _)
      refine le_of_eq (sum_eq_zero fun i hi => if_neg ?_)
      rw [pq h (hit_sub _ _ _ hi) jq]
      exact fun he => disjoint_left.mp he (mem_filter.mp hi).2 jy
    · have jr : j ∈ rest Q t y := mem_sdiff.mpr ⟨jq,fun h => jy (mem_filter.mp h).2⟩
      rw [if_pos (show j ∈ R from mem_sdiff.mpr ⟨jr,jb⟩),sum_boole]
      apply le_trans _ (hb j jr (fun ej => jb (mem_filter.mpr ⟨jq,ej⟩)))
      apply card_le_card
      intro i hi
      obtain ⟨ih,ij⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨ih,(pq h (hit_sub _ _ _ ih) jq).mp ij⟩
  have sub : R ⊆ Q \ blank Q t := by
    intro j hj
    obtain ⟨jr,jb⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp jr).1,jb⟩
  unfold M
  rw [sum_comm]
  apply le_trans (sum_le_sum cnt)
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul]
  dsimp only [R]
  rw [card_sdiff_of_subset (blanks_rest Q t y)]
theorem blank_cut (h : Data P Q t) (ng : ¬ Good P Q t) (z : NoneX P Q t)
    (y : V) (hp : rest P t y = blank P t) (r : ℕ)
    (hb : ∀ j ∈ rest Q t y, t j ≠ ∅ →
        ((hit P t y).filter (fun i => Disjoint (t i) (t j))).card ≤ r) :
    17 ≤ (rest P t y).card * (blank Q t).card +
      ((rest Q t y).card - (blank Q t).card) * r := by
  let U := (blank P t ∪ blank Q t) ∪ X P Q
  let W := hit P t y ∪ (Q \ blank Q t)
  have partP : blank P t = P \ hit P t y := hp.symm
  have dis : Disjoint U W := by
    refine disjoint_left.mpr fun i hu hw => ?_
    have bp := blank_sub P t
    have bq := blank_sub Q t
    have hf := hit_sub P t y
    rcases mem_union.mp hw with hh | hr
    · rcases mem_union.mp hu with hm | hx
      · rcases mem_union.mp hm with a | b
        · rw [partP] at a
          exact (mem_sdiff.mp a).2 hh
        · exact disjoint_left.mp h.dis (hf hh) (bq b)
      · exact outside h (hf hh) hx
    · obtain ⟨iq,ib⟩ := mem_sdiff.mp hr
      rcases mem_union.mp hu with hm | hx
      · rcases mem_union.mp hm with a | b
        · exact disjoint_left.mp h.dis (bp a) iq
        · exact ib b
      · exact mem_compl.mp hx (mem_union_right P iq)
  have cover : U ∪ W = univ := by
    ext i
    simp only [U,W,partP,X,mem_sdiff,mem_union,mem_compl,mem_univ]
    tauto
  have cut := M_split ng U W dis cover
  have upper := cut.trans (Nat.add_le_add (blank_left h z) (blank_right h y r hb))
  rw [hp]
  omega

theorem upper (h : Data P Q t) (i : V) : (t i).card ≤ 4 := (card_le_card (h.sub i)).trans h.size.le

theorem row_bound (h : Data P Q t) {i y : V} (hi : i ∈ hit P t y) :
    (N P Q t i).card ≤ (rest Q t y).card + (t i).card := by
  obtain ⟨hp,hy⟩ := mem_filter.mp hi
  have := stOutside h hp _ (hit_sub Q t y)
    (fun j hj dis => disjoint_left.mp dis hy (mem_filter.mp hj).2)
  have := rest_sum Q t y
  omega

theorem full_bound (h : Data P Q t) {i : V} (hi : i ∈ P) (h4 : (t i).card = 4) :
    (N P Q t i).card ≤ (blank Q t).card + 4 := by
  have he : t i = X P Q := eq_of_subset_of_card_le (h.sub i) (h.size.trans h4.symm).le
  have hsub : blank Q t ⊆ Q := filter_subset _ _
  have g := stOutside h hi (Q \ blank Q t) sdiff_subset (by
    intro j hj hd
    apply (mem_sdiff.mp hj).2
    refine mem_filter.mpr ⟨(mem_sdiff.mp hj).1,eq_empty_of_forall_notMem ?_⟩
    intro x hx
    exact disjoint_left.mp hd (he.symm ▸ h.sub j hx) hx)
  have := card_sdiff_add_card_eq_card hsub
  omega

theorem heavy_bound (h : Data P Q t) {y : V} (ha : 5 ≤ (hit P t y).card) :
    3 ≤ (rest Q t y).card ∧ ((rest Q t y).card = 3 → rest Q t y = blank Q t) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (hit P t y).card by omega)
  have hb := row_bound h hi
  have hu := upper h i
  have hd := h.deg i
  refine ⟨by omega, fun h3 => Eq.symm (eq_of_subset_of_card_le (blanks_rest Q t y) ?_)⟩
  have := full_bound h (hit_sub _ _ _ hi) (by omega)
  omega

theorem no_double (h : Data P Q t) {y : V} (ha : 5 ≤ (hit P t y).card)
    (hb : 5 ≤ (hit Q t y).card) (hc : (rest P t y).card = 4) (hd : (rest Q t y).card = 4) :
    rest P t y = blank P t ∨ rest Q t y = blank Q t := by
  have low {P Q : Row} (h : Data P Q t) (hd : (rest Q t y).card = 4)
      (hn : rest Q t y ≠ blank Q t) (i : V) (hi : i ∈ hit P t y) : (N P Q t i).card ≤ 7 := by
    have he : (blank Q t).card < 4 := by
      by_contra! hs
      exact hn (eq_of_subset_of_card_le (blanks_rest Q t y) (by omega)).symm
    have hu := upper h i
    by_cases h4 : (t i).card = 4
    · have := full_bound h (hit_sub _ _ _ hi) h4
      omega
    · have := row_bound h hi
      omega
  by_contra! hne
  have fin : hit P t y ∪ hit Q t y ⊆ univ.filter (fun i => (N P Q t i).card ≤ 7) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hi with hi|hi
    · exact low h hd hne.2 i hi
    · have g := low h.swap hc hne.1 i hi
      unfold N at g ⊢
      simpa only [flipA P Q t] using g
  have g := (card_le_card fin).trans h.low
  rw [card_union_of_disjoint (Disjoint.mono (hit_sub P t y) (hit_sub Q t y) h.dis)] at g
  omega

/-- A blank row in Q has a common neighbour with each column by
maximality. Such a neighbour must lie in P. -/
theorem touched (h : Data P Q t) {j : V} (hn : t j ≠ ∅) :
    ∃ i ∈ P, ¬ Disjoint (t i) (t j) := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
  have hx' := h.sub j hx
  obtain ⟨b,hb,h0⟩ := h.eq
  have n : b ∉ X P Q := fun hz => mem_compl.mp hz (mem_union_right _ hb)
  have he : b ≠ x := fun a => n (a.symm ▸ hx')
  have hf : ¬ A P Q t b x := by
    rw [← flipA P Q t]
    have hq : x ∈ X Q P := by unfold X;rw [union_comm];exact hx'
    rw [px h.swap hb hq,h0]
    simp
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp (h.sat b x he hf)
  have hp : i ∈ P := by
    rcases (mem_filter.mp hi).2 with hm|hm|⟨hc,_⟩
    · exact (n (h.sub i hm)).elim
    · simp [h0] at hm
    · exact (hc.resolve_left fun z => disjoint_right.mp h.dis hb z.1).2
  have hix : A P Q t i x := by
    have hg : A P Q t x i := (mem_filter.mp hi').2
    unfold A at hg ⊢
    rw [disjoint_comm]
    tauto
  exact ⟨i,hp,fun hd => disjoint_left.mp hd ((px h hp hx').mp hix) hx⟩

theorem hit_witness (h : Data P Q t) {y j : V} (hp : rest P t y = blank P t) (hn : t j ≠ ∅) :
    ∃ i ∈ hit P t y, ¬ Disjoint (t i) (t j) := by
  obtain ⟨i,hi,hnd⟩ := touched h hn
  refine ⟨i,?_,hnd⟩
  by_contra he
  have hm : i ∈ rest P t y := mem_sdiff.mpr ⟨hi,he⟩
  rw [hp] at hm
  exact hnd (by simp [(mem_filter.mp hm).2])

theorem many_blank (h : Data P Q t) {y : V} (hp : rest P t y = blank P t)
    (hd : (rest Q t y).card ≤ 4) (hd' : 3 ≤ (rest Q t y).card) :
    3 ≤ (blank Q t).card := by
  by_contra! hne
  have hh : ¬rest Q t y ⊆ blank Q t := fun hsub => by have := card_le_card hsub; omega
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hh
  have hjQ := (mem_sdiff.mp hj).1
  obtain ⟨i,hi,hij⟩ := hit_witness h hp (j := j) fun e => hj' (mem_filter.mpr ⟨hjQ,e⟩)
  have g := stOutside h (hit_sub _ _ _ hi) (insert j (hit Q t y))
    (insert_subset hjQ (hit_sub _ _ _)) (by
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact hij
      · exact fun hz => disjoint_left.mp hz (mem_filter.mp hi).2 (mem_filter.mp hk).2)
  rw [card_insert_of_notMem (mem_sdiff.mp hj).2] at g
  have := rest_sum Q t y
  have := h.deg i
  have := upper h i
  have := full_bound h (hit_sub _ _ _ hi) (by omega)
  omega

theorem deficit (h : Data P Q t) (ng : ¬ Good P Q t) (z : NoneX P Q t)
    {y j : V} (hp : rest P t y = blank P t) (ha : (hit P t y).card = 5) (hn : t j ≠ ∅) :
    ((hit P t y).filter (fun i => Disjoint (t i) (t j))).card ≤ 3 := by
  have g : (∑ i ∈ hit P t y, ((t i).card + if Disjoint (t i) (t j) then (1:ℕ) else 0)) ≤
      ∑ _i ∈ hit P t y, (4:ℕ) := by
    refine sum_le_sum fun i _ => ?_
    have h4 := upper h i
    split
    · rename_i hdis
      by_contra! hlarge
      have he := eq_of_subset_of_card_le (h.sub i) (show (X P Q).card ≤ (t i).card by
        rw [h.size]; omega)
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
      exact disjoint_left.mp hdis (he.symm ▸ h.sub j hx) hx
    · omega
  rw [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, ha] at g
  have g' : (∑ i ∈ hit P t y, (t i).card) +
      ((hit P t y).filter (fun i => Disjoint (t i) (t j))).card ≤ 5 * 4 := g
  have w := full_load h ng z
  have hm : (∑ i ∈ rest P t y, (t i).card) = 0 := by
    rw [hp]
    exact sum_eq_zero fun _ hi => by rw [(mem_filter.mp hi).2,card_empty]
  have k := sum_sdiff (hit_sub P t y) (f := fun i => (t i).card)
  unfold rest at hm
  omega

theorem ordered (h : Data P Q t) (ng : ¬ Good P Q t) (z : NoneX P Q t)
    {y : V} (ha : 5 ≤ (hit P t y).card) (hb : 5 ≤ (hit Q t y).card)
    (hp : rest P t y = blank P t) (hc : (rest P t y).card ≤ (rest Q t y).card) : False := by
  have ht : P.card + Q.card = 18 := by
    have := h.size
    rw [X,card_compl,card_union_of_disjoint h.dis] at this
    simp [V] at this
    omega
  have c := (heavy_bound h.swap hb).1
  have d := (heavy_bound h ha).1
  have sp := rest_sum P t y
  have sq := rest_sum Q t y
  have b := card_le_card (blanks_rest Q t y)
  by_cases a : (hit P t y).card = 5
  · have g := blank_cut h ng z y hp 3 (fun _ _ hn => deficit h ng z hp a hn)
    have h3 : (rest P t y).card = 3 ∨ (rest P t y).card = 4 := by omega
    rcases h3 with e|e <;> rw [e] at g <;> omega
  have hd : (rest Q t y).card ≤ 4 := by omega
  have he := many_blank h hp hd d
  have hc' : (rest P t y).card = 3 := by omega
  have g := blank_cut h ng z y hp 6 (by
    intro j _ hn
    obtain ⟨i,hi,hi'⟩ := hit_witness h hp hn
    have hlt : ((hit P t y).filter (fun x => Disjoint (t x) (t j))).card < (hit P t y).card := by
      apply card_lt_card
      exact ⟨filter_subset _ _,fun hsub => hi' (mem_filter.mp (hsub hi)).2⟩
    omega)
  rw [hc'] at g
  omega

theorem independent (h : Data P Q t) (ng : ¬ Good P Q t) (z : NoneX P Q t) : False := by
  obtain ⟨y,_,ha,hb⟩ := heavy h ng z
  have ht : P.card + Q.card = 18 := by
    have := h.size
    rw [X,card_compl,card_union_of_disjoint h.dis] at this
    simp [V] at this
    omega
  have sp := rest_sum P t y
  have sq := rest_sum Q t y
  obtain ⟨hc,hc'⟩ := heavy_bound h.swap hb
  obtain ⟨hd,hd'⟩ := heavy_bound h ha
  have ns : ¬Good Q P t := fun g => ng g.swap
  by_cases c : (rest P t y).card = 3
  · exact ordered h ng z ha hb (hc' c) (by omega)
  by_cases d : (rest Q t y).card = 3
  · exact ordered h.swap ns z.swap hb ha (hd' d) (by omega)
  rcases no_double h ha hb (by omega) (by omega) with g|g
  · exact ordered h ng z ha hb g (by omega)
  · exact ordered h.swap ns z.swap hb ha g (by omega)

def stHits (P S : Row) (t : V → Row) (k : ℕ) := P.filter (fun i => k ≤ (t i ∩ S).card)
def stY (P : Row) (y : V) (t : V → Row) := P.filter (fun i => y ∈ t i)



theorem stTotal (P S : Row) (t : V → Row) (hs : S.card=3) :
    load P S t = (stHits P S t 1).card + (stHits P S t 2).card + (stHits P S t 3).card := by
  simp only [load, stHits, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hb : (t i ∩ S).card ≤ S.card := card_le_card inter_subset_right
  split_ifs <;> omega

theorem stSingle (P : Row) (y : V) (t : V → Row) :
    load P {y} t = (stY P y t).card := by
  simp only [load, stY, Finset.card_filter]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases hy : y ∈ t i
  · have he : t i ∩ {y} = {y} := inter_eq_right.mpr (singleton_subset_iff.mpr hy)
    simp [he,hy]
  · have he : t i ∩ {y} = ∅ := by ext a; simp; grind
    simp [he,hy]

theorem stCard {P Q : Row} {t : V → Row} (h : Data P Q t) {S : Row} {y : V}
    (hs : S.card=3) (hy : y ∉ S) (ind : ∀ i, (t i ∩ S).card = 3 → t i = S) :
    (stHits P S t 3).card + (stY P y t).card < P.card ∧
    ((¬∃ i ∈ stY P y t, 1 ≤ (t i ∩ S).card) →
      (stHits P S t 1).card + (stY P y t).card < P.card) := by
  have aux (k : ℕ) (hk : 0 < k)
      (hd : Disjoint (stHits P S t k) (stY P y t)) :
      (stHits P S t k).card + (stY P y t).card < P.card := by
    rw [← card_union_of_disjoint hd]
    apply Finset.card_lt_card
    refine ⟨union_subset (filter_subset _ _) (filter_subset _ _), ?_⟩
    obtain ⟨a, ha, he⟩ := h.ep
    intro hsub
    have hh := hsub ha
    simp [stHits, stY, he, hk.ne'] at hh
  constructor
  · apply aux 3 (by decide)
    refine disjoint_left.mpr ?_
    intro i hi hyi
    have hb : (t i ∩ S).card ≤ S.card := card_le_card inter_subset_right
    have he := ind i (le_antisymm (hb.trans_eq hs) (mem_filter.mp hi).2)
    exact hy (he ▸ (mem_filter.mp hyi).2)
  · intro hn
    apply aux 1 (by decide)
    exact disjoint_left.mpr fun i hi hyi => hn ⟨i, hyi, (mem_filter.mp hi).2⟩

theorem stGet {P Q : Row} {t : V → Row} (h : Data P Q t) (ng : ¬ Good P Q t)
    (edge : ∃ i ∈ X P Q, ∃ j ∈ X P Q, j ∈ t i) :
    ∃ S : Row, ∃ y : V, S ⊆ X P Q ∧ S.card = 3 ∧ y ∈ X P Q ∧ y ∉ S ∧
      (∀ i, (t i ∩ S).card = 3 → t i = S) ∧
      (0 < (stHits P S t 3).card ∨ 0 < (stHits Q S t 3).card) ∧
      17 ≤ load P S t + load Q {y} t ∧ 17 ≤ load Q S t + load P {y} t := by
  obtain ⟨i,hi,j,hj,hij⟩ := edge
  have bound (z : V) : (t z).card ≤ 3 := by
    by_contra! hz
    have hall := eq_of_subset_of_card_le (h.sub z) (by rw [h.size]; omega)
    have hzi : z ∈ N P Q t i :=
      mem_filter.mpr ⟨mem_univ _,Or.inl (hall.symm ▸ hi)⟩
    have hzj : z ∈ N P Q t j :=
      mem_filter.mpr ⟨mem_univ _,Or.inl (hall.symm ▸ hj)⟩
    exact disjoint_left.mp (h.tri i j (Or.inr (Or.inl hij))) hzi hzj
  obtain ⟨z,hz,hbig⟩ := h.big
  let S := t z
  have hS : S ⊆ X P Q := h.sub z
  have hcard : S.card = 3 := le_antisymm (bound z) hbig
  have hrest : (X P Q \ S).card = 1 := by rw [card_sdiff_of_subset hS,h.size,hcard]
  obtain ⟨y,hy⟩ := card_eq_one.mp hrest
  obtain ⟨hyX,hyS⟩ := mem_sdiff.mp (show y ∈ X P Q \ S by rw [hy]; exact mem_singleton_self _)
  have hrest' : X P Q \ {y} = S := by
    rw [← hy,Finset.sdiff_sdiff_eq_self hS]
  refine ⟨S,y,hS,hcard,hyX,hyS,?_,?_,?_⟩
  · intro a ha
    have h₁ := eq_of_subset_of_card_le (inter_subset_left : t a ∩ S ⊆ t a)
      (by rw [ha]; exact bound a)
    have h₂ := eq_of_subset_of_card_le (inter_subset_right : t a ∩ S ⊆ S)
      (by rw [ha,hcard])
    exact h₁.symm.trans h₂
  · have hn : 3 ≤ (t z ∩ S).card := by simpa only [S, inter_self] using hbig
    rcases mem_union.mp hz with hz | hz
    · exact Or.inl (card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hn⟩⟩)
    · exact Or.inr (card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hn⟩⟩)
  · have hzero : (∑ a ∈ S, (t a ∩ S).card) = 0 := by
      refine sum_eq_zero fun a ha => card_eq_zero.mpr ?_
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨b,hb⟩
      obtain ⟨hb₁,hb₂⟩ := mem_inter.mp hb
      have hzb : b ∈ N P Q t z := mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl hb₂)⟩
      have hab : b ∈ N P Q t a := mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl hb₁)⟩
      exact disjoint_left.mp (h.tri z a (Or.inr (Or.inl ha))) hzb hab
    have hsingle : (∑ a ∈ ({y} : Row), (t a ∩ {y}).card) = 0 := by
      simp [inter_singleton_of_notMem (h.irr y)]
    have cut₁ := block_cut h ng (singleton_subset_iff.mpr hyX)
    have cut₂ := block_cut h ng hS
    rw [hrest',hzero,hsingle] at cut₁
    rw [hy,hzero,hsingle] at cut₂
    omega


theorem stLow {P Q : Row} {t : V → Row} (h : Data P Q t)
    {S : Row} (_hS : S ⊆ X P Q) (hs : S.card=3) (ind : ∀ i, (t i ∩ S).card = 3 → t i = S)
    (p9 : P.card = 9) (q9 : Q.card = 9)
    (p5 : 5 ≤ (stHits P S t 3).card) (q5 : 5 ≤ (stHits Q S t 3).card) : False := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
  have exactHit {R : Row} {i : V} (hi : i ∈ stHits R S t 3) : t i = S := by
    have := (mem_filter.mp hi).2
    have := card_le_card (show t i ∩ S ⊆ S from inter_subset_right)
    exact ind i (by omega)
  have bound {R L : Row} (data : Data R L t) (size : L.card = 9)
      (many : 5 ≤ (stHits L S t 3).card) (i : V) (hi : i ∈ stHits R S t 3) :
      (N R L t i).card ≤ 7 := by
    have low := stOutside data (mem_filter.mp hi).1 (stHits L S t 3) (filter_subset _ _)
      (fun j hj dis => disjoint_left.mp dis (show z ∈ t i by rw [exactHit hi]; exact hz)
        (show z ∈ t j by rw [exactHit hj]; exact hz))
    rw [exactHit hi,hs] at low
    omega
  have swapN (i : V) : N P Q t i = N Q P t i := by
    ext x
    simp only [N,mem_filter,mem_univ,true_and,A]
    tauto
  have incl : stHits P S t 3 ∪ stHits Q S t 3 ⊆
      univ.filter (fun i => (N P Q t i).card ≤ 7) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with a | b
    · exact bound h q9 q5 i a
    · rw [swapN]
      exact bound h.swap p9 p5 i b
  have dis : Disjoint (stHits P S t 3) (stHits Q S t 3) :=
    h.dis.mono (filter_subset _ _) (filter_subset _ _)
  have total := (card_le_card incl).trans h.low
  rw [card_union_of_disjoint dis] at total
  omega


/- Count the rows meeting one, two or three columns of the independent
triple S. A row using the center and any column of S would be disjoint
from neither the opposite full rows nor the rows using the center. -/
private theorem stPositive {n m a b c d A B C D : ℕ}
    (hn : 8 ≤ n) (hm : 8 ≤ m) (tot : n + m = 18) (am : A ≤ m)
    (bn : b ≤ a) (dm : C + D < m) (cn : 0 < c ∨ 0 < C)
    (cut1 : 17 ≤ a + b + c + D) (cut2 : 17 ≤ A + B + C + d)
    (q3 : 0 < C → a + 4 ≤ n)
    (p2 : m < C+D+4 → c < b → B + 5 ≤ m)
    (pY : m < C+D+4 → 0 < d → D + 6 ≤ m) : 0 < c := by
  by_contra! h
  have hc : 0 < C := by omega
  specialize q3 hc
  have heavy : m < C+D+4 := by omega
  have step : c < b := by omega
  specialize p2 heavy step
  specialize pY heavy
  omega

private theorem stBounds {n m a b c d A B C D : ℕ}
    (hn : 8 ≤ n) (hm : 8 ≤ m) (tot : n + m = 18)
    (an : a ≤ n) (bn : b ≤ a) (cn : c ≤ b) (dn : c + d < n)
    (am : A ≤ m) (bm : B ≤ A) (cm : C ≤ B) (dm : C + D < m)
    (some3 : 0 < c ∨ 0 < C)
    (cut1 : 17 ≤ a + b + c + D) (cut2 : 17 ≤ A + B + C + d)
    (p3 : 0 < c → A + 4 ≤ m) (q3 : 0 < C → a + 4 ≤ n)
    (p2 : m < C+D+4 → c < b → B + 5 ≤ m)
    (q2 : n < c+d+4 → C < B → b + 5 ≤ n)
    (pY : m < C+D+4 → 0 < d → D + 6 ≤ m)
    (qY : n < c+d+4 → 0 < D → d + 6 ≤ n) :
    n = 9 ∧ m = 9 ∧ 5 ≤ c ∧ 5 ≤ C := by
  have hc := stPositive hn hm tot am bn dm some3 cut1 cut2 q3 p2 pY
  have hC := stPositive hm hn (show m+n=18 by omega) an bm dn some3.symm cut2 cut1 p3 q2 qY
  specialize p3 hc
  specialize q3 hC
  have heavy : m < C+D+4 := by clear p2 q2 pY qY; omega
  have thick : n < c+d+4 := by clear p2 q2 pY qY; omega
  specialize pY heavy (by clear p2 q2 qY; omega)
  specialize qY thick (by clear p2 q2; omega)
  have nn : n = 9 := by clear p2 q2; omega
  have mm : m = 9 := by omega
  refine ⟨nn, mm, ?_, ?_⟩
  · by_contra! low
    specialize p2 heavy (by clear q2; omega)
    omega
  · by_contra! low
    specialize q2 thick (by clear p2; omega)
    omega


private theorem stThree {S : Row} {t : V → Row} (hs : S.card = 3)
    (ind : ∀ i, (t i ∩ S).card = 3 → t i = S)
    {i : V} (hi : 3 ≤ (t i ∩ S).card) : t i = S := by
  apply ind
  exact le_antisymm ((card_le_card inter_subset_right).trans hs.le) hi

private theorem stShares {S J K : Row} (hs : S.card = 3)
    (h : 4 ≤ (J ∩ S).card + (K ∩ S).card) : ¬Disjoint J K := by
  intro dis
  have d : Disjoint (J ∩ S) (K ∩ S) := dis.mono inter_subset_left inter_subset_left
  have w := card_le_card (show (J ∩ S) ∪ (K ∩ S) ⊆ S from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint d] at w
  omega

private theorem stRow {P Q : Row} {t : V → Row} (h : Data P Q t) {S : Row} {y : V}
    (hs : S.card = 3) (hy : y ∉ S) (tot : X P Q = insert y S)
    (ind : ∀ i, (t i ∩ S).card = 3 → t i = S) :
    (0 < (stHits P S t 3).card → (stHits Q S t 1).card + 4 ≤ Q.card) ∧
    (Q.card < (stHits Q S t 3).card + (stY Q y t).card + 4 →
      (stHits P S t 3).card < (stHits P S t 2).card →
        (stHits Q S t 2).card + 5 ≤ Q.card) ∧
    (Q.card < (stHits Q S t 3).card + (stY Q y t).card + 4 →
      0 < (stY P y t).card → (stY Q y t).card + 6 ≤ Q.card) := by
  have sub (i : V) : t i ⊆ insert y (t i ∩ S) := by
    intro x hx
    have hu := h.sub i hx
    rw [tot, mem_insert] at hu
    exact mem_insert.mpr (hu.imp_right (fun hs => mem_inter.mpr ⟨hx,hs⟩))
  have small (i : V) : (t i).card ≤ 3 := by
    by_cases hc : 3 ≤ (t i ∩ S).card
    · rw [stThree hs ind hc, hs]
    have := (card_le_card (sub i)).trans (card_insert_le _ _)
    omega
  have only (heavy : Q.card < (stHits Q S t 3).card + (stY Q y t).card + 4)
      (i : V) (hi : i ∈ P) (hiy : y ∈ t i) : (t i ∩ S).card = 0 := by
    by_contra! hne
    have d : Disjoint (stHits Q S t 3) (stY Q y t) := by
      refine disjoint_left.mpr fun j hj hj' => hy ?_
      exact (stThree hs ind (mem_filter.mp hj).2) ▸ (mem_filter.mp hj').2
    have le := stOutside h hi (stHits Q S t 3 ∪ stY Q y t)
      (union_subset (filter_subset _ _) (filter_subset _ _)) (by
        intro j hj
        rcases mem_union.mp hj with hh | hh
        · have := (mem_filter.mp hh).2
          exact stShares hs (by omega)
        · exact fun dis => disjoint_left.mp dis hiy (mem_filter.mp hh).2)
    rw [card_union_of_disjoint d] at le
    have := h.deg i
    have := small i
    omega
  refine ⟨?_,?_,?_⟩
  · intro heavy
    obtain ⟨i,hi⟩ := card_pos.mp heavy
    obtain ⟨hp,hh⟩ := mem_filter.mp hi
    have le := stOutside h hp (stHits Q S t 1) (filter_subset _ _) (by
      intro j hj
      have := (mem_filter.mp hj).2
      exact stShares hs (by omega))
    have := h.deg i
    have := small i
    omega
  · intro heavy more
    obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card more
    obtain ⟨hp,hh⟩ := mem_filter.mp hi
    have low : (t i ∩ S).card < 3 := lt_of_not_ge fun hg => miss (mem_filter.mpr ⟨hp,hg⟩)
    have no : y ∉ t i := fun hit => by have := only heavy i hp hit; omega
    have incl : t i ⊆ t i ∩ S := fun j hj =>
      (mem_insert.mp (sub i hj)).resolve_left fun he => no (he ▸ hj)
    have le := stOutside h hp (stHits Q S t 2) (filter_subset _ _) (by
      intro j hj
      have := (mem_filter.mp hj).2
      exact stShares hs (by omega))
    have := h.deg i
    have := card_le_card incl
    omega
  · intro heavy more
    obtain ⟨i,hi⟩ := card_pos.mp more
    obtain ⟨hp,hit⟩ := mem_filter.mp hi
    have le := stOutside h hp (stY Q y t) (filter_subset _ _) (by
      intro j hj dis
      exact disjoint_left.mp dis hit (mem_filter.mp hj).2)
    have := h.deg i
    have := only heavy i hp hit
    have := (card_le_card (sub i)).trans (card_insert_le _ _)
    omega


private theorem stChain (P S : Row) (t : V → Row) :
    (stHits P S t 1).card ≤ P.card ∧
    (stHits P S t 2).card ≤ (stHits P S t 1).card ∧
    (stHits P S t 3).card ≤ (stHits P S t 2).card := by
  refine ⟨card_le_card (filter_subset _ _), ?_, ?_⟩ <;>
    apply card_le_card <;> intro i hi <;>
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,
      Nat.le_trans (by decide) (mem_filter.mp hi).2⟩

/-- An edge in the four-vertex remainder forces the large attachment to be
an independent triple. The cut inequalities force at least ten vertices
of degree at most seven, counting both sides. -/
theorem star {P Q : Row} {t : V → Row} (h : Data P Q t) (ng : ¬ Good P Q t)
    (edge : ∃ i ∈ X P Q, ∃ j ∈ X P Q, j ∈ t i) : False := by
  obtain ⟨S, y, sub, hs, hy, miss, ind, some3, cut1, cut2⟩ := stGet h ng edge
  have xeq : X P Q = insert y S := by
    refine (eq_of_subset_of_card_le (insert_subset hy sub) ?_).symm
    rw [card_insert_of_notMem miss, hs, h.size]
  have xeq' : X Q P = insert y S := by simpa [X,union_comm] using xeq
  have tot : P.card + Q.card = 18 := by
    have e := h.size
    rw [X, card_compl, Fintype.card_fin, card_union_of_disjoint h.dis] at e
    omega
  rw [stTotal P S t hs, stSingle] at cut1
  rw [stTotal Q S t hs, stSingle] at cut2
  obtain ⟨an,bn,cn⟩ := stChain P S t
  obtain ⟨am,bm,cm⟩ := stChain Q S t
  have dn := (stCard h hs miss ind).1
  have dm := (stCard h.swap hs miss ind).1
  obtain ⟨p3,p2,pY⟩ := stRow h hs miss xeq ind
  obtain ⟨q3,q2,qY⟩ := stRow h.swap hs miss xeq' ind
  obtain ⟨p9,q9,p5,q5⟩ := stBounds h.p h.q tot an bn cn dn am bm cm dm some3 cut1 cut2
    p3 q3 p2 q2 pY qY
  exact stLow h sub hs ind p9 q9 p5 q5


end Quad
end

open Quad Finset in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1.H1 := by
  intro P Q t X A N hd hp hq hs ht hi he he' hsym htri hsat hdeg hlow _ _ hb
  have hn : N = Quad.N P Q t := by
    funext i
    ext j
    simp only [N, Quad.N, mem_filter, A, Quad.A]
  rw [hn] at htri hsat hdeg hlow
  have h : Data P Q t := ⟨hd,hp,hq,hs,ht,hi,he,he',hsym,htri,hsat,hdeg,hlow,hb⟩
  have g : Good P Q t := by
    by_contra ng
    by_cases edge : ∃ i ∈ X, ∃ j ∈ X, j ∈ t i
    · exact star h ng edge
    apply independent h ng
    intro i hi
    exact Finset.eq_empty_of_forall_notMem fun j hj => edge ⟨i,hi,j,h.sub i hj,hj⟩
  obtain ⟨c,hc⟩ := g
  refine ⟨c,lt_of_eq_of_lt ?_ hc⟩
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : A i j ∧ c i = c j
  · rw [if_pos e, if_pos (show Quad.A P Q t i j ∧ c i = c j from e)]
  · rw [if_neg e, if_neg (show ¬(Quad.A P Q t i j ∧ c i = c j) from e)]
