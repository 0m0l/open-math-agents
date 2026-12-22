import OMAReductions.R_mo_66311_R1
import Mathlib

/-!
The merged Jacobi–Trudi reduction is by @minimumnz.

For a permutation built from cycles of lengths `w j`, a fixed multiset uses a
constant multiplicity on each cycle. Products of fixed-multiset counts then count
matrices, with a row for each part of the partition. Separate these counts by
the subset of cycles actually used. The counts in which every cycle is used
are triangular when ordered by partition size and, within a size, part count.

To obtain evaluations on all cycle profiles of weight at most `k` from
permutations on `2*k` letters, first isolate the singleton partition `(k)`
using the two profiles `(2*k)` and `(k,k)`. Its coefficient vanishes, and
every other partition can ignore a padding cycle of length at least `k`.
-/

open scoped BigOperators

namespace SchurCycleTest

noncomputable section

open Finset

abbrev Vert {β : Type} (w : β → ℕ) := Σ j : β, Fin (w j)

def rotate {β : Type} (w : β → ℕ) : Equiv.Perm (Vert w) :=
  Equiv.sigmaCongrRight fun j => finRotate (w j)

private lemma sum_count {α : Type} [Fintype α] [DecidableEq α] (s : Multiset α) :
    ∑ i : α, s.count i = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.count_cons, Multiset.card_cons, sum_add_distrib, ih]
    simp

private lemma cnt_const {β : Type} [DecidableEq β] {w : β → ℕ} (hw : ∀ j, 0 < w j)
    {d : ℕ} (s : Sym (Vert w) d) (hs : Sym.map (rotate w) s = s)
    (j : β) (i : Fin (w j)) :
    s.1.count ⟨j,i⟩ = s.1.count ⟨j,⟨0,hw j⟩⟩ := by
  have step (x : Vert w) : s.1.count (rotate w x) = s.1.count x := by
    conv_lhs => rw [← congrArg Subtype.val hs]
    exact Multiset.count_map_eq_count' (rotate w) s.1 (rotate w).injective x
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt : i < w j := by omega
    specialize ih hlt
    have e : rotate w (⟨j,⟨i,hlt⟩⟩ : Vert w) = ⟨j,⟨i+1,hi⟩⟩ := by
      change (⟨j,finRotate (w j) ⟨i,hlt⟩⟩ : Vert w) = _
      have aux (n i : ℕ) (h : i+1 < n) :
          (finRotate n ⟨i, by omega⟩).val = i+1 := by
        cases n with
        | zero => omega
        | succ n => exact congrArg Fin.val (finRotate_of_lt (by omega))
      have ei := aux (w j) i hi
      congr 1
      exact Fin.ext ei
    rw [← e, step, ih]

private abbrev oneRow {β : Type} [Fintype β] (K d : ℕ) (w : β → ℕ) :=
  {u : β → Fin (K+1) // ∑ j : β, w j * (u j).val = d}

private lemma sum_rep {β : Type} [Fintype β] [DecidableEq β] (w : β → ℕ)
    (v : β → ℕ) :
    (((Finset.univ : Finset (Vert w)).val).bind fun x =>
      Multiset.replicate (v x.1) x).count = fun x => v x.1 := by
  funext x
  classical
  have e : (Multiset.bind (Finset.univ : Finset (Vert w)).val fun y =>
      Multiset.replicate (v y.1) y).count x =
      ∑ y : Vert w, (Multiset.replicate (v y.1) y).count x := by
    rw [Finset.sum, Multiset.count_bind]
  rw [e, Finset.sum_eq_single x]
  · simp
  · intro j hj hne
    simp [Multiset.count_replicate, hne]
  · simp

private def fixedEquiv {β : Type} [Fintype β] [DecidableEq β] (K d : ℕ) (hd : d ≤ K)
    (w : β → ℕ) (hw : ∀ j, 0 < w j) :
    {s : Sym (Vert w) d // Sym.map (rotate w) s = s} ≃ oneRow K d w := by
  classical
  let c (s : Sym (Vert w) d) (j : β) := s.1.count (⟨j,⟨0,hw j⟩⟩ : Vert w)
  let m (v : β → Fin (K+1)) : Multiset (Vert w) :=
    (Finset.univ : Finset (Vert w)).val.bind fun x => Multiset.replicate (v x.1).val x
  have cm (v) (x : Vert w) : (m v).count x = (v x.1).val := congrFun (sum_rep w (fun j => (v j).val)) x
  have count_formula (v : β → ℕ) :
      ∑ x : Vert w, v x.1 = ∑ j : β, w j * v j := by
    rw [Fintype.sum_sigma]
    simp
  refine {
    toFun := fun s => ⟨fun j => ⟨c s.1 j,
      (Multiset.count_le_card _ _).trans_lt (by change s.1.1.card < K+1; rw [s.1.2]; omega)⟩, ?_⟩
    invFun := fun v => ⟨⟨m v.1, ?_⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change ∑ j : β, w j * c s.1 j = d
    rw [← count_formula]
    calc
      ∑ x : Vert w, c s.1 x.1 = ∑ x : Vert w, s.1.1.count x := by
        apply Finset.sum_congr rfl
        rintro ⟨j,i⟩ _
        exact (cnt_const hw s.1 s.2 j i).symm
      _ = d := (sum_count s.1.1).trans s.1.2
  · rw [← sum_count, show ∑ x : Vert w, Multiset.count x (m v.1) =
        ∑ x : Vert w, (v.1 x.1).val from Finset.sum_congr rfl (fun x _ => cm v.1 x),
        count_formula (fun j => (v.1 j).val)]
    exact v.2
  · apply Sym.coe_injective
    change Multiset.map (rotate w) (m v.1) = m v.1
    ext x
    obtain ⟨y,rfl⟩ := (rotate w).surjective x
    rw [Multiset.count_map_eq_count' _ _ (rotate w).injective, cm, cm]
    rfl
  · intro s
    apply Subtype.ext
    apply Sym.coe_injective
    change m _ = _
    ext x
    rcases x with ⟨j,i⟩
    rw [cm]
    exact (cnt_const hw s.1 s.2 j i).symm
  · intro v
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact cm v.1 ⟨j,⟨0,hw j⟩⟩


variable {α β : Type} [Fintype α] [Fintype β]

private def shapeList {d : ℕ} (p : Nat.Partition d) : List ℕ :=
  p.parts.sort (· ≥ ·)

private lemma shape_sum {d : ℕ} (p : Nat.Partition d) :
    ∑ i : Fin (shapeList p).length, (shapeList p).get i = d := by
  rw [← List.sum_ofFn, List.ofFn_get, shapeList, ← Multiset.sum_coe,
    Multiset.sort_eq, p.parts_sum]

private lemma shape_get_mem {d : ℕ} (p : Nat.Partition d)
    (i : Fin (shapeList p).length) : (shapeList p).get i ∈ p.parts := by
  simpa [shapeList] using List.get_mem (shapeList p) i

private def total (K : ℕ) (r : α → ℕ) (w : β → ℕ) :
    Finset (α → β → Fin (K+1)) :=
by
  classical
  exact Finset.univ.filter fun A => ∀ i, ∑ j : β, w j * (A i j).val = r i

private def used (A : α → β → Fin (K+1)) : Finset β :=
  open Classical in Finset.univ.filter fun j => ∃ i, A i j ≠ 0

private def full (K : ℕ) (r : α → ℕ) (w : β → ℕ) :
    Finset (α → β → Fin (K+1)) :=
  open Classical in (total K r w).filter fun A => used A = Finset.univ

private lemma mem_total {K : ℕ} {r : α → ℕ} {w : β → ℕ} {A : α → β → Fin (K+1)} :
    A ∈ total K r w ↔ ∀ i, ∑ j : β, w j * (A i j).val = r i := by
  classical
  simp [total]

private lemma mem_used {K : ℕ} {A : α → β → Fin (K+1)} {j : β} :
    j ∈ used A ↔ ∃ i, A i j ≠ 0 := by
  classical
  simp [used]

private lemma mem_full {K : ℕ} {r : α → ℕ} {w : β → ℕ} {A : α → β → Fin (K+1)} :
    A ∈ full K r w ↔ A ∈ total K r w ∧ ∀ j, ∃ i, A i j ≠ 0 := by
  classical
  simp [full, Finset.eq_univ_iff_forall, mem_used]

private def equiv_fixed_transport {γ δ : Type} [Fintype γ] [Fintype δ]
    (e : γ ≃ δ) (p : Equiv.Perm γ) (d : ℕ) :
    {s : Sym γ d // Sym.map p s = s} ≃
      {s : Sym δ d // Sym.map (e.permCongr p) s = s} where
  toFun s := ⟨Sym.map e s.1, by
    rw [Sym.map_map, show (e.permCongr p : δ → δ) ∘ e = e ∘ p from by
      funext x; simp [Equiv.permCongr]]
    rw [← Sym.map_map, s.2]⟩
  invFun s := ⟨Sym.map e.symm s.1, by
    rw [Sym.map_map, show (p : γ → γ) ∘ e.symm = e.symm ∘ (e.permCongr p : δ → δ) from by
      funext x; simp [Equiv.permCongr]]
    rw [← Sym.map_map, s.2]⟩
  left_inv s := by ext1; simp [Sym.map_map]
  right_inv s := by ext1; simp [Sym.map_map]

private lemma total_eq_trace {K n d : ℕ} (p : Nat.Partition d) (hd : d ≤ K)
    [DecidableEq β] (w : β → ℕ) (hw : ∀ j, 0 < w j) (hn : ∑ j : β, w j = n) :
    let e : Vert w ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hn)
    let σ := e.permCongr (rotate w)
    (total K (shapeList p).get w).card =
      (p.parts.map (fun v =>
        ((Finset.univ : Finset (Sym (Fin n) v)).filter (fun s => Sym.map σ s = s)).card)).prod := by
  classical
  intro e σ
  let equ : ↥(total K (shapeList p).get w) ≃
      (∀ i : Fin (shapeList p).length, oneRow K ((shapeList p).get i) w) := {
    toFun A i := ⟨A.1 i, mem_total.mp A.2 i⟩
    invFun u := ⟨fun i => (u i).val, mem_total.mpr fun i => (u i).2⟩
    left_inv A := by rfl
    right_inv u := by funext i; rfl }
  rw [← Fintype.card_coe, Fintype.card_congr equ, Fintype.card_pi]
  have hi (i : Fin (shapeList p).length) : (shapeList p).get i ≤ K :=
    (Multiset.le_sum_of_mem (shape_get_mem p i)).trans (p.parts_sum.symm ▸ hd)
  have hc (i : Fin (shapeList p).length) : Fintype.card (oneRow K ((shapeList p).get i) w) =
        ((Finset.univ : Finset (Sym (Fin n) ((shapeList p).get i))).filter
          (fun s => Sym.map σ s = s)).card := by
    let eqv := (fixedEquiv K _ (hi i) w hw).symm.trans
      (equiv_fixed_transport e (rotate w) ((shapeList p).get i))
    rw [Fintype.card_congr eqv]
    apply Fintype.card_of_subtype
    intro x
    simp [σ]
  simp_rw [hc]
  let f (v : ℕ) := ((Finset.univ : Finset (Sym (Fin n) v)).filter
    (fun s => Sym.map σ s = s)).card
  change (∏ i : Fin (shapeList p).length, f ((shapeList p).get i)) = _
  rw [← List.prod_ofFn]
  have eL := List.ofFn_getElem_eq_map (shapeList p) f
  change List.ofFn (fun i : Fin (shapeList p).length => f ((shapeList p).get i)) = _ at eL
  rw [eL]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, shapeList, Multiset.sort_eq]

-- Split the unrestricted count by the exact column support.
private lemma total_eq_sum_full (K : ℕ) (r : α → ℕ) (w : β → ℕ) :
    (total K r w).card = ∑ S : Finset β, (full K r (fun j : S => w j)).card := by
  classical
  calc
    (total K r w).card = ∑ S : Finset β, ((total K r w).filter (fun A => used A = S)).card :=
      Finset.card_eq_sum_card_fiberwise (fun A _ => Finset.mem_univ (used A))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      let res (A : α → β → Fin (K+1)) (i : α) (j : S) := A i j
      let extn (B : α → S → Fin (K+1)) (i : α) (j : β) :=
        if h : j ∈ S then B i ⟨j,h⟩ else 0
      have restrict_eq (A : α → β → Fin (K+1)) (h : used A = S) (i : α) :
          (∑ j : S, w j * (res A i j).val) = ∑ j : β, w j * (A i j).val := by
        change (∑ j : S, w j * (A i j).val) = _
        change (∑ j ∈ S.attach, w j * (A i j).val) = _
        rw [Finset.sum_attach S (fun j : β => w j * (A i j).val)]
        · apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hz : A i j = 0 := by
            by_contra hn
            exact hj (h ▸ mem_used.mpr ⟨i,hn⟩)
          simp [hz]
      have hres (B : α → S → Fin (K+1)) : res (extn B) = B := by
        funext i j
        simp [res,extn,j.2]
      have hext (A : α → β → Fin (K+1)) (h : used A = S) :
          extn (res A) = A := by
        funext i j
        by_cases hj : j ∈ S
        · simp [extn, res, hj]
        · have hz : A i j = 0 := by
            by_contra hn
            exact hj (h ▸ mem_used.mpr ⟨i,hn⟩)
          simp [extn, hj, hz]
      have hused (B : α → S → Fin (K+1)) (hb : B ∈ full K r (fun j : S => w j)) :
          used (extn B) = S := by
        ext j
        rw [mem_used]
        by_cases hj : j ∈ S
        · obtain ⟨i, hi⟩ := (mem_full.mp hb).2 ⟨j,hj⟩
          simpa [extn,hj] using (show (∃ i, B i ⟨j,hj⟩ ≠ 0) ↔ True from iff_true_intro ⟨i,hi⟩)
        · simp [extn,hj]
      let E : ↥((total K r w).filter (fun A => used A = S)) ≃
          ↥(full K r (fun j : S => w j)) :=
        { toFun := fun A => ⟨res A.1, by
            obtain ⟨ha, he⟩ := Finset.mem_filter.mp A.2
            apply mem_full.mpr
            refine ⟨mem_total.mpr (fun i => (restrict_eq A.1 he i).trans (mem_total.mp ha i)), ?_⟩
            intro j
            have hmem : (j : β) ∈ used A.1 := by rw [he]; exact j.2
            obtain ⟨i,hi⟩ := mem_used.mp hmem
            exact ⟨i,hi⟩⟩
          invFun := fun B => ⟨extn B.1, by
            refine Finset.mem_filter.mpr ⟨mem_total.mpr fun i => ?_, hused B.1 B.2⟩
            rw [← restrict_eq (extn B.1) (hused B.1 B.2) i, hres]
            exact mem_total.mp (mem_full.mp B.2).1 i⟩
          left_inv := fun A => Subtype.ext (hext A.1 (Finset.mem_filter.mp A.2).2)
          right_inv := fun B => Subtype.ext (hres B.1) }
      exact (Fintype.card_coe _).symm.trans ((Fintype.card_congr E).trans (Fintype.card_coe _))

private lemma total_add_large (K : ℕ) (r : α → ℕ) (w : β → ℕ) (L : ℕ)
    (h : ∀ i, r i < L) :
    (total K r (Sum.elim w (fun _ : Unit => L))).card = (total K r w).card := by
  classical
  let W : β ⊕ Unit → ℕ := Sum.elim w fun _ => L
  let res (A : α → β ⊕ Unit → Fin (K+1)) (i : α) (j : β) := A i (Sum.inl j)
  let extn (A : α → β → Fin (K+1)) (i : α) : β ⊕ Unit → Fin (K+1) :=
    Sum.elim (A i) (fun _ => 0)
  have he (A : α → β ⊕ Unit → Fin (K+1)) (ha : A ∈ total K r W) (i : α) :
      A i (Sum.inr ()) = 0 ∧ res A i ∈ (total K (fun _ : Unit => r i) w).image (fun B => B ()) := by
    have H := mem_total.mp ha i
    rw [Fintype.sum_sum_type] at H
    change (∑ j : β, w j * (A i (Sum.inl j)).val) +
      (∑ j : Unit, L * (A i (Sum.inr j)).val) = r i at H
    have hu : (∑ j : Unit, L * (A i (Sum.inr j)).val) = L * (A i (Sum.inr ())).val := by simp
    rw [hu] at H
    have he : A i (Sum.inr ()) = 0 := by
      by_contra hz
      have hv : 0 < (A i (Sum.inr ())).val := Nat.pos_of_ne_zero (fun q => hz (Fin.ext q))
      have hl := Nat.le_mul_of_pos_right L hv
      have ht := h i
      omega
    refine ⟨he, Finset.mem_image.mpr ⟨fun _ => res A i, mem_total.mpr fun _ => ?_, rfl⟩⟩
    simpa [he,res] using H
  let E : ↥(total K r W) ≃ ↥(total K r w) :=
    { toFun := fun A => ⟨res A.1, mem_total.mpr fun i => by
        obtain ⟨B,hB,e⟩ := Finset.mem_image.mp (he A.1 A.2 i).2
        rw [← e]
        exact mem_total.mp hB ()⟩
      invFun := fun B => ⟨extn B.1, mem_total.mpr fun i => by
        rw [Fintype.sum_sum_type]
        simpa [W,extn] using mem_total.mp B.2 i⟩
      left_inv := fun A => Subtype.ext (by
        funext i j
        cases j with
        | inl j => rfl
        | inr j => cases j; exact (he A.1 A.2 i).1.symm)
      right_inv := fun _ => rfl }
  simpa [W] using Fintype.card_congr E

-- With all columns used, their total weight cannot exceed the sum of the row sizes.
private lemma full_nonempty_le (K : ℕ) (r : α → ℕ) (w : β → ℕ)
    {A : α → β → Fin (K+1)} (ha : A ∈ full K r w) :
    ∑ j : β, w j ≤ ∑ i : α, r i := by
  classical
  obtain ⟨ht,hc⟩ := mem_full.mp ha
  have hr := mem_total.mp ht
  calc
    ∑ j : β, w j ≤ ∑ j : β, w j * ∑ i : α, (A i j).val := by
      apply sum_le_sum
      intro j _
      obtain ⟨i,hi⟩ := hc j
      have hp := Nat.pos_of_ne_zero (fun hz => hi (Fin.ext hz))
      exact Nat.le_mul_of_pos_right _ (hp.trans_le (Finset.single_le_sum (f := fun i : α => (A i j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    _ = ∑ j : β, ∑ i : α, w j * (A i j).val := by simp [mul_sum]
    _ = ∑ i : α, r i := by rw [Finset.sum_comm]; simp_rw [hr]


private lemma nonempty_align [DecidableEq α] (K : ℕ) (r : α → ℕ) (w : β → ℕ)
    (hr : ∀ i, 0 < r i) (hw : ∀ j, 0 < w j)
    (he : ∑ j : β, w j = ∑ i : α, r i)
    {A : α → β → Fin (K+1)} (ha : A ∈ full K r w) :
    ∃ f : β → α, Function.Surjective f ∧
      ∀ i, ∑ j : β, (if f j = i then w j else 0) = r i := by
  classical
  obtain ⟨ht,hc⟩ := mem_full.mp ha
  have ht := mem_total.mp ht
  have col_ge (j : β) : 1 ≤ ∑ i : α, (A i j).val := by
    obtain ⟨i,hi⟩ := hc j
    have hpos : 1 ≤ (A i j).val := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
    exact hpos.trans (Finset.single_le_sum (f := fun i : α => (A i j).val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have col_eq (j : β) : ∑ i : α, (A i j).val = 1 := by
    have sum_eq : ∑ j : β, w j = ∑ j : β, w j * ∑ i : α, (A i j).val := by
      rw [he]
      simp_rw [mul_sum]
      rw [Finset.sum_comm]
      simp_rw [ht]
    have hpoint : w j = w j * ∑ i : α, (A i j).val := by
      exact (Finset.sum_eq_sum_iff_of_le (fun j _ => Nat.le_mul_of_pos_right _ (col_ge j))).mp
        sum_eq j (Finset.mem_univ _)
    exact (Nat.eq_of_mul_eq_mul_left (hw j) (by simpa using hpoint.symm :
      w j * (∑ i : α, (A i j).val) = w j * 1))
  let f (j : β) := Classical.choose (hc j)
  have fne (j : β) : A (f j) j ≠ 0 := Classical.choose_spec (hc j)
  have fpos (j : β) : 0 < (A (f j) j).val := Nat.pos_of_ne_zero (fun h => fne j (Fin.ext h))
  have at_eq (i : α) (j : β) : (A i j).val = if f j = i then 1 else 0 := by
    have H := col_eq j
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (f j))] at H
    by_cases h : f j = i
    · subst i
      simpa using (show (A (f j) j).val = 1 from by have := fpos j; omega)
    · rw [if_neg h]
      have hm : i ∈ (Finset.univ : Finset α).erase (f j) :=
        Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
      have HB := Finset.single_le_sum (f := fun i : α => (A i j).val) (fun _ _ => Nat.zero_le _) hm
      have := fpos j
      omega
  have row_eq (i : α) : ∑ j : β, (if f j = i then w j else 0) = r i := by
    rw [← ht i]
    apply Finset.sum_congr rfl
    intro j _
    rw [at_eq]
    split_ifs <;> simp
  refine ⟨f, ?_, row_eq⟩
  intro i
  by_contra hn
  have hv : ∀ j, f j ≠ i := fun j e => hn ⟨j,e⟩
  have H := row_eq i
  simp [hv] at H
  exact (hr i).ne' H.symm

private lemma alignment_eqms [DecidableEq α] [DecidableEq β] (r : α → ℕ) (w : β → ℕ)
    (hC : Fintype.card α = Fintype.card β)
    {f : β → α} (hf : Function.Surjective f)
    (h : ∀ i, ∑ j : β, (if f j = i then w j else 0) = r i) :
    (Finset.univ : Finset α).val.map r = (Finset.univ : Finset β).val.map w := by
  classical
  let e : β ≃ α := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,hC.symm⟩)
  have rel (j : β) : r (e j) = w j := by
    rw [← h (e j), Finset.sum_eq_single j]
    · simp [e]
    · intro l _ hl
      have hne : f l ≠ e j := fun he => hl (e.injective he)
      simp [hne]
    · simp
  have hv : ((Finset.univ : Finset β).map e.toEmbedding).val = (Finset.univ : Finset α).val := by
    simp
  rw [← hv, Finset.map_val, Multiset.map_map]
  apply congrArg (fun f => Multiset.map f (Finset.univ : Finset β).val)
  funext j
  exact rel j

private lemma full_diag_pos (K : ℕ) (hk : 0 < K) (r : α → ℕ) :
    0 < (full K r r).card := by
  classical
  let A (i j : α) : Fin (K+1) := if i = j then ⟨1, by omega⟩ else 0
  apply Finset.card_pos.mpr
  refine ⟨A, mem_full.mpr ⟨mem_total.mpr ?_, ?_⟩⟩
  · intro i
    rw [Finset.sum_eq_single i]
    · simp [A]
    · intro j _ hj
      simp [A,Ne.symm hj]
    · simp
  · intro j
    refine ⟨j, ?_⟩
    intro h
    have eq := congrArg Fin.val h
    simp [A] at eq


private abbrev Idx (k : ℕ) := Σ d : Fin (k+1), Nat.Partition d.val
private abbrev Row {k} (p : Idx k) := Fin (shapeList p.2).length
private abbrev size {k} (p : Idx k) (i : Row p) : ℕ := (shapeList p.2).get i

private lemma size_pos {k} (p : Idx k) (i : Row p) : 0 < size p i :=
  p.2.parts_pos (shape_get_mem p.2 i)

private lemma size_le {k} (p : Idx k) (i : Row p) : size p i ≤ p.1.val :=
  (Multiset.le_sum_of_mem (shape_get_mem p.2 i)).trans_eq p.2.parts_sum

private lemma empty_if_large {K : ℕ} (r : α → ℕ) (w : β → ℕ) (i : α)
    (hi : 0 < r i) (hlarge : ∀ j, r i < w j) :
    (total K r w).card = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A ha
  have H := mem_total.mp ha i
  have hz (j : β) : (A i j).val = 0 := by
    by_contra hn
    have hh := Nat.le_mul_of_pos_right (w j) (Nat.pos_of_ne_zero hn)
    have hsum := Finset.single_le_sum (f := fun j : β => w j * (A i j).val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (hlarge j).not_ge (hh.trans (hsum.trans_eq H))
  simp [hz] at H
  exact hi.ne' H.symm

private lemma card_of_empty_rows {K : ℕ} [IsEmpty α] (r : α → ℕ) (w : β → ℕ) :
    (total K r w).card = 1 := by
  classical
  have hf : total K r w = (Finset.univ : Finset (α → β → Fin (K+1))) := by
    ext A
    exact iff_of_true (mem_total.mpr (fun i => isEmptyElim i)) (Finset.mem_univ _)

  rw [hf, Finset.card_univ, Fintype.card_pi]
  simp

private def topIndex (k : ℕ) (hk : 0 < k) : Idx k :=
  ⟨⟨k,by omega⟩, ⟨{k}, by simpa using hk, by simp⟩⟩

private lemma top_of_size_eq {k} (hk : 0 < k) (p : Idx k) (i : Row p)
    (h : size p i = k) : p = topIndex k hk := by
  have hm := shape_get_mem p.2 i
  change size p i ∈ p.2.parts at hm
  rw [h] at hm
  obtain ⟨v,hv⟩ := Multiset.exists_cons_of_mem hm
  have hsum : (k ::ₘ v).sum = p.1.val := by rw [← hv, p.2.parts_sum]
  simp only [Multiset.sum_cons] at hsum
  have hd : p.1.val = k := by have := p.1.isLt; omega
  have hvs : v.sum = 0 := by omega
  have hv0 : v = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have hxv : x ∈ p.2.parts := by rw [hv]; exact Multiset.mem_cons_of_mem hx
    have hxp := p.2.parts_pos hxv
    have hs := Multiset.le_sum_of_mem hx
    omega
  have he : p.1 = (topIndex k hk).1 := Fin.ext hd
  apply Sigma.ext he
  cases p with
  | mk d p =>
    change d = ⟨k, _⟩ at he
    subst d
    apply heq_of_eq
    apply Nat.Partition.ext
    simpa [topIndex, hv0] using hv

private lemma top_card_pos {k} (hk : 0 < k) :
    0 < (total k (size (topIndex k hk)) (fun _ : Fin 2 => k)).card := by
  classical
  apply Finset.card_pos.mpr
  let A (_ : Row (topIndex k hk)) (j : Fin 2) : Fin (k+1) :=
    if j = 0 then ⟨1,by omega⟩ else 0
  refine ⟨A, mem_total.mpr ?_⟩
  intro i
  have hi := shape_get_mem (topIndex k hk).2 i
  have hi' : size (topIndex k hk) i = k := by simpa [topIndex] using hi
  rw [hi', Fin.sum_univ_two]
  simp [A]

private lemma nonTop_card_eq {k} (hk : 0 < k) (p : Idx k) (hp : p ≠ topIndex k hk) :
    (total k (size p) (fun _ : Unit => 2*k)).card =
    (total k (size p) (fun _ : Fin 2 => k)).card := by
  classical
  by_cases hn : Nonempty (Row p)
  · obtain ⟨i⟩ := hn
    have hlt : size p i < k := by
      have hle := (size_le p i).trans (show (p.1.val) ≤ k by have := p.1.isLt; omega)
      exact lt_of_le_of_ne hle fun e => hp (top_of_size_eq hk p i e)
    rw [empty_if_large _ _ i (size_pos p i) (fun _ => by omega),
        empty_if_large _ _ i (size_pos p i) (fun _ => hlt)]
  · let : IsEmpty (Row p) := not_nonempty_iff.mp hn
    rw [card_of_empty_rows, card_of_empty_rows]

private lemma full_reindex {γ : Type} [Fintype γ] (K : ℕ) (r : α → ℕ)
    (w : β → ℕ) (e : γ ≃ β) :
    (full K r (fun j => w (e j))).card = (full K r w).card := by
  classical
  let E : ↥(full K r (fun j => w (e j))) ≃ ↥(full K r w) :=
    { toFun := fun A => ⟨fun i j => A.1 i (e.symm j), by
        obtain ⟨ha,h⟩ := mem_full.mp A.2
        apply mem_full.mpr
        exact ⟨mem_total.mpr (fun i =>
          (Fintype.sum_equiv e.symm _ _ (by intro j; simp)).trans (mem_total.mp ha i)),
          fun j => h (e.symm j)⟩⟩
      invFun := fun A => ⟨fun i j => A.1 i (e j), by
        obtain ⟨ha,h⟩ := mem_full.mp A.2
        apply mem_full.mpr
        exact ⟨mem_total.mpr (fun i =>
          (Fintype.sum_equiv e _ _ (by intro j; rfl)).trans (mem_total.mp ha i)),
          fun j => h (e j)⟩⟩
      left_inv := fun A => Subtype.ext (by funext i j; simp)
      right_inv := fun A => Subtype.ext (by funext i j; simp) }
  simpa using Fintype.card_congr E

-- Pass a relation to full-support counts by induction on the number of columns.
private lemma relation_full (k : ℕ) (g : Idx k → ℂ)
    (h : ∀ {β : Type} [Fintype β] (w : β → ℕ), (∀ j, 0 < w j) →
      (∑ j : β, w j) ≤ k → (∑ p : Idx k, g p * ((total k (size p) w).card : ℂ)) = 0) :
    ∀ {β : Type} [Fintype β] (w : β → ℕ), (∀ j, 0 < w j) →
      (∑ j : β, w j) ≤ k → (∑ p : Idx k, g p * ((full k (size p) w).card : ℂ)) = 0 := by
  classical
  suffices H : ∀ n : ℕ, ∀ {β : Type} [Fintype β] (w : β → ℕ), Fintype.card β = n →
      (∀ j, 0 < w j) → (∑ j : β, w j) ≤ k →
      (∑ p : Idx k, g p * ((full k (size p) w).card : ℂ)) = 0 by
    intro β _ w wp wk
    exact H _ w rfl wp wk
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro β inst w he wp wk
    have rel := h w wp wk
    simp_rw [total_eq_sum_full, Nat.cast_sum, mul_sum] at rel
    rw [Finset.sum_comm, Finset.sum_eq_single (Finset.univ : Finset β)] at rel
    · convert rel using 1
      apply Finset.sum_congr rfl
      intro p _
      congr 1
      exact_mod_cast by
        let e : ↥(Finset.univ : Finset β) ≃ β := Equiv.subtypeUnivEquiv Finset.mem_univ
        exact (full_reindex k (size p) w e).symm
    · intro S hs hne
      have hcard : Fintype.card ↥S < n := by
        rw [← he, Fintype.card_coe, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
      have hsum : (∑ j : S, w j) ≤ k := by
        change (∑ j ∈ S.attach, w j) ≤ k
        rw [Finset.sum_attach S w]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)).trans wk
      exact ih _ hcard (fun j : S => w j) rfl (fun j => wp j) hsum
    · simp


private lemma row_multiset {k : ℕ} (p : Idx k) :
    (Finset.univ : Finset (Row p)).val.map (size p) = p.2.parts := by
  rw [← OMA.R_mo_66311_R1.list_coe_eq_univ_map_get (shapeList p.2)]
  exact Multiset.sort_eq _ _

-- Test at the partition of greatest size and then fewest parts among nonzero coefficients.
private lemma independent_on_full (k : ℕ) (hk : 0 < k) (g : Idx k → ℂ)
    (h : ∀ {β : Type} [Fintype β] (w : β → ℕ), (∀ j, 0 < w j) →
      (∑ j : β, w j) ≤ k →
      (∑ p : Idx k, g p * ((full k (size p) w).card : ℂ)) = 0) :
    ∀ p, g p = 0 := by
  classical
  intro p
  by_contra hp
  let support := (Finset.univ : Finset (Idx k)).filter fun i => g i ≠ 0
  have pm : p ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
  obtain ⟨q,hq,maxq⟩ := support.exists_max_image (fun x => x.1.val) ⟨p,pm⟩
  let peak := support.filter (fun x => x.1.val = q.1.val)
  have qm : q ∈ peak := Finset.mem_filter.mpr ⟨hq,rfl⟩
  obtain ⟨a,ha,mina⟩ := peak.exists_min_image (fun x => (shapeList x.2).length) ⟨q,qm⟩
  obtain ⟨asup,ae⟩ := Finset.mem_filter.mp ha
  have ag : g a ≠ 0 := (Finset.mem_filter.mp asup).2
  have hw : (∑ j : Row a, size a j) ≤ k := by
    rw [shape_sum]
    exact Nat.le_of_lt_succ a.1.isLt
  have H := h (size a) (size_pos a) hw
  rw [Finset.sum_eq_single a] at H
  · have hn : (0 : ℂ) ≠ ((full k (size a) (size a)).card : ℂ) := by
      exact_mod_cast (Ne.symm (Nat.ne_of_gt (full_diag_pos k hk (size a))))
    exact (mul_ne_zero ag hn.symm) H
  · intro j _ hja
    by_cases hj : g j = 0
    · simp [hj]
    have jm : j ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have leD : j.1.val ≤ a.1.val := ae ▸ maxq j jm
    have hz : (full k (size j) (size a)).card = 0 := by
      by_contra nc
      obtain ⟨A,hA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero nc)
      have ld := full_nonempty_le k (size j) (size a) hA
      rw [shape_sum, shape_sum] at ld
      have eqD := le_antisymm leD ld
      have haeq : (∑ u : Row a, size a u) = (∑ u : Row j, size j u) := by
        rw [shape_sum, shape_sum, eqD]
      obtain ⟨f,hf,hel⟩ := nonempty_align k (size j) (size a) (size_pos j) (size_pos a) haeq hA
      have hlen := Fintype.card_le_of_surjective f hf
      have jp : j ∈ peak := Finset.mem_filter.mpr ⟨jm,eqD.trans ae⟩
      have hmin := mina j jp
      have lengths : Fintype.card (Row j) = Fintype.card (Row a) :=
        le_antisymm hlen (by simpa using hmin)
      have hms := alignment_eqms (size j) (size a) lengths hf hel
      rw [row_multiset, row_multiset] at hms
      apply hja
      have hD : j.1 = a.1 := Fin.ext eqD
      apply Sigma.ext hD
      rcases a with ⟨ad,ap⟩
      rcases j with ⟨jd,jp⟩
      change jd = ad at hD
      subst jd
      exact heq_of_eq (Nat.Partition.ext hms)
    simp [hz]
  · simp

private theorem solve : OMA.R_mo_66311_R1.H2 := by
  classical
  intro k
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have rel (β : Type) [Fintype β] (w : β → ℕ) (hw : ∀ j, 0 < w j)
      (hs : ∑ j : β, w j = 2*k) :
      ∑ p : Idx k, g p * ((total k (size p) w).card : ℂ) = 0 := by
    let e : Vert w ≃ Fin (2*k) := Fintype.equivFinOfCardEq (by simpa using hs)
    let σ := e.permCongr (rotate w)
    have hσ := congrFun hg σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hσ
    convert hσ using 1
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    have hp : p.1.val ≤ k := Nat.le_of_lt_succ p.1.isLt
    have ht := total_eq_trace p.2 hp w hw hs
    change (total k (size p) w).card =
      (p.2.parts.map fun v => ((Finset.univ : Finset (Sym (Fin (2*k)) v)).filter
        fun s => Sym.map σ s = s).card).prod at ht
    rw [ht]
    push_cast
    simp [Multiset.map_map]
  by_cases hk0 : k = 0
  · subst k
    intro p
    have hs : ∑ j : PEmpty, (fun _ : PEmpty => 0) j = 2*0 := by simp
    have H := rel PEmpty (fun _ => 0) (fun j => isEmptyElim j) hs
    rw [Finset.sum_eq_single p] at H
    · have hlist : (shapeList p.2).length = 0 := by
        have hsum := p.2.parts_sum
        have hp : p.1.val = 0 := by have := p.1.isLt; omega
        have hz : p.2.parts = 0 := by
          apply Multiset.eq_zero_of_forall_notMem
          intro d hd
          have hd' := p.2.parts_pos hd
          have hle := Multiset.le_sum_of_mem hd
          omega
        simp [shapeList,hz]
      let _ : IsEmpty (Row p) := ⟨fun i => by have hi := i.isLt; omega⟩
      simpa [card_of_empty_rows] using H
    · intro q _ hqp
      exfalso
      apply hqp
      have eq : q.1 = p.1 := by
        apply Fin.ext
        have hq := q.1.isLt
        have hp := p.1.isLt
        omega
      rcases p with ⟨d,p⟩
      rcases q with ⟨e,q⟩
      change e = d at eq
      subst e
      apply congrArg (Sigma.mk d)
      apply Nat.Partition.ext
      have hd : d.val = 0 := by have := d.isLt; omega
      have hz (u : Nat.Partition d.val) : u.parts = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro a ha
        have hpos := u.parts_pos ha
        have hle := Multiset.le_sum_of_mem ha
        rw [u.parts_sum, hd] at hle
        omega
      exact (hz q).trans (hz p).symm
    · simp
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  -- Remove the only partition with a part as large as the padding cycle.
  let r := topIndex k hk
  have gtop : g r = 0 := by
    have h₁ := rel Unit (fun _ => 2*k) (fun _ => by omega) (by simp)
    have h₂ := rel (Fin 2) (fun _ => k) (fun _ => hk) (by simp [Nat.mul_comm])
    have hdiff : ∑ p : Idx k,
        (g p * ((total k (size p) (fun _ : Fin 2 => k)).card : ℂ) -
        g p * ((total k (size p) (fun _ : Unit => 2*k)).card : ℂ)) = 0 := by
      rw [Finset.sum_sub_distrib,h₁,h₂,sub_self]
    rw [Finset.sum_eq_single r] at hdiff
    · have hrp : 0 < (total k (size r) (fun _ : Fin 2 => k)).card := top_card_pos hk
      have haz : (total k (size r) (fun _ : Unit => 2*k)).card = 0 := by
        have hl : (shapeList r.2).length = 1 := by simp [r,topIndex,shapeList]
        let i : Row r := ⟨0,by omega⟩
        apply empty_if_large _ _ i (size_pos r i)
        intro _
        have := size_le r i
        change size r i ≤ k at this
        omega
      rw [haz] at hdiff
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hdiff
      have hh : ((total k (size r) (fun _ : Fin 2 => k)).card : ℂ) ≠ 0 := by
        exact_mod_cast hrp.ne'
      exact (mul_eq_zero.mp hdiff).resolve_right hh
    · intro p _ hne
      rw [nonTop_card_eq hk p hne,sub_self]
    · simp
  apply independent_on_full k hk g
  apply relation_full
  intro β inst w wp wk
  let L := 2*k - ∑ j : β, w j
  have hL : k ≤ L := by dsimp [L]; omega
  let W : β ⊕ Unit → ℕ := Sum.elim w fun _ => L
  have hwP : ∀ j, 0 < W j := by
    intro j
    cases j with
    | inl j => exact wp j
    | inr j => change 0 < L; omega
  have hwS : ∑ j : β ⊕ Unit, W j = 2*k := by
    rw [Fintype.sum_sum_type]
    simp [W,L]
    omega
  have H := rel (β ⊕ Unit) W hwP hwS
  convert H using 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : p = r
  · subst p
    simp [gtop]
  have ltL (i : Row p) : size p i < L := by
    apply lt_of_lt_of_le _ hL
    have hle := (size_le p i).trans (show (p.1.val) ≤ k by have := p.1.isLt; omega)
    exact lt_of_le_of_ne hle fun e => he (top_of_size_eq hk p i e)
  rw [show (total k (size p) W).card = (total k (size p) w).card from
    total_add_large k (size p) w L ltL]

end
end SchurCycleTest

theorem OMA.solution : OMA.R_mo_66311_R1.H2 := SchurCycleTest.solve
