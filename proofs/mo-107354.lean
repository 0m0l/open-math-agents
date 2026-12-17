import OMAStatements.S_mo_107354
import Mathlib

namespace OMA107

open OMA.S_mo_107354 PiNat Set

abbrev C := ℕ → Bool

lemma cyl_sub_of_open {U : Set C} (hU : IsOpen U) {x : C} (hx : x ∈ U) :
    ∃ n, cylinder x n ⊆ U := by
  obtain ⟨v, ⟨y, n, rfl⟩, hxv, hvU⟩ :=
    (isTopologicalBasis_cylinders (E := fun _ : ℕ => Bool)).exists_subset_of_mem_open hx hU
  refine ⟨n, ?_⟩
  rw [mem_cylinder_iff_eq.mp hxv]
  exact hvU

lemma escape {G : Set C} (hG : IsClosed G) (hint : interior G = ∅) (x : C) (L : ℕ) :
    ∃ y : C, ∃ L', L ≤ L' ∧ y ∈ cylinder x L ∧ ∀ z ∈ cylinder y L', z ∉ G := by
  have hns : ¬ cylinder x L ⊆ G := by
    intro h
    have := interior_maximal h (isOpen_cylinder (E := fun _ : ℕ => Bool) x L)
    rw [hint] at this
    exact this (self_mem_cylinder x L)
  obtain ⟨y, hy, hyG⟩ := not_subset.mp hns
  obtain ⟨n, hn⟩ := cyl_sub_of_open hG.isOpen_compl hyG
  exact ⟨y, max n L, le_max_right _ _, hy, fun z hz => hn (cylinder_anti y (le_max_left _ _) hz)⟩

lemma uescape {G : Set C} (hG : IsClosed G) (hint : interior G = ∅) (L : ℕ) :
    ∃ L', L < L' ∧ ∀ x : C, ∃ y ∈ cylinder x L, ∀ z ∈ cylinder y L', z ∉ G := by
  classical
  have h := fun s : Fin L → Bool =>
    escape hG hint (fun i => if h : i < L then s ⟨i, h⟩ else false) L
  choose y L' hL' hy hz using h
  refine ⟨(Finset.univ.sup L') + L + 1, by omega, fun x => ?_⟩
  let s : Fin L → Bool := fun i => x i
  refine ⟨y s, ?_, fun z hzc => hz s z ?_⟩
  · rw [mem_cylinder_iff]
    intro i hi
    have := (mem_cylinder_iff.mp (hy s)) i hi
    rw [this]
    simp [s, hi]
  · apply cylinder_anti (y s) _ hzc
    have := Finset.le_sup (f := L') (Finset.mem_univ s)
    omega

/-- Talagrand-type partition for a meagre downward closed family. -/
lemma core (M : Set C) (hM : IsMeagre M)
    (hdown : ∀ f g : C, (∀ i, g i = true → f i = true) → f ∈ M → g ∈ M) :
    ∃ q : ℕ → ℕ, q 0 = 0 ∧ StrictMono q ∧
      ∀ f : C, (∀ N, ∃ n ≥ N, ∀ i ∈ block q n, f i = true) → f ∉ M := by
  classical
  obtain ⟨S, hSnd, hSc, hMS⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  obtain ⟨F, hF⟩ := (hSc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hFnd : ∀ j, IsNowhereDense (F j) := by
    intro j
    have : F j ∈ insert ∅ S := by rw [hF]; exact mem_range_self j
    rcases this with h | h
    · rw [h]; exact isNowhereDense_empty
    · exact hSnd _ h
  let G : ℕ → Set C := fun k => Nat.rec (closure (F 0)) (fun j acc => acc ∪ closure (F (j + 1))) k
  have hG0 : G 0 = closure (F 0) := rfl
  have hGs : ∀ j, G (j + 1) = G j ∪ closure (F (j + 1)) := fun j => rfl
  have hGc : ∀ k, IsClosed (G k) := by
    intro k
    induction k with
    | zero => exact isClosed_closure
    | succ j ih => rw [hGs]; exact ih.union isClosed_closure
  have hGi : ∀ k, interior (G k) = ∅ := by
    intro k
    induction k with
    | zero => exact hFnd 0
    | succ j ih =>
      rw [hGs, union_comm, interior_union_isClosed_of_interior_empty isClosed_closure ih]
      exact hFnd (j + 1)
  have hGmono : Monotone G := by
    apply monotone_nat_of_le_succ
    intro j
    rw [hGs]
    exact subset_union_left
  have hFG : ∀ j, F j ⊆ G j := by
    intro j
    cases j with
    | zero => exact subset_closure
    | succ j => rw [hGs]; exact subset_closure.trans subset_union_right
  have hMG : M ⊆ ⋃ k, G k := by
    intro f hf
    obtain ⟨t, ht, hft⟩ := mem_sUnion.mp (hMS hf)
    have : t ∈ range F := by rw [← hF]; exact mem_insert_of_mem _ ht
    obtain ⟨j, rfl⟩ := this
    exact mem_iUnion.mpr ⟨j, hFG j hft⟩
  have hU := fun k L => uescape (hGc k) (hGi k) L
  choose Lf hLf yf hyf hzf using hU
  let q : ℕ → ℕ := fun n => Nat.rec 0 (fun k acc => Lf k acc) n
  have hq0 : q 0 = 0 := rfl
  have hqs : ∀ n, q (n + 1) = Lf n (q n) := fun n => rfl
  have hqm : StrictMono q := strictMono_nat_of_lt_succ fun n => by rw [hqs]; exact hLf n (q n)
  refine ⟨q, hq0, hqm, fun f hf hfM => ?_⟩
  choose sel hsel htrue using hf
  let nj : ℕ → ℕ := fun j => Nat.rec (sel 0) (fun _ acc => sel (acc + 1)) j
  have hnjs : ∀ j, nj (j + 1) = sel (nj j + 1) := fun j => rfl
  have hnjlt : ∀ j, nj j < nj (j + 1) := fun j => by
    rw [hnjs]; have := hsel (nj j + 1); omega
  have hnjm : StrictMono nj := strictMono_nat_of_lt_succ hnjlt
  have hnjtrue : ∀ j, ∀ i ∈ block q (nj j), f i = true := by
    intro j
    cases j with
    | zero => exact htrue 0
    | succ j => rw [hnjs]; exact htrue _
  have hqid : ∀ n, n ≤ q n := fun n => hqm.id_le n
  have hnjid : ∀ j, j ≤ nj j := fun j => hnjm.id_le j
  -- the modified sequence
  let H : ℕ → C := fun j => Nat.rec f (fun j acc => fun i =>
    if i < q (nj j + 1) then yf (nj j) (q (nj j)) acc i else acc i) j
  have hHs : ∀ j i, H (j + 1) i =
      if i < q (nj j + 1) then yf (nj j) (q (nj j)) (H j) i else H j i := fun j i => rfl
  have hHf : ∀ j i, H j i = true → f i = true := by
    intro j
    induction j with
    | zero => intro i h; exact h
    | succ j ih =>
      intro i h
      rw [hHs] at h
      split_ifs at h with h1
      · rcases lt_or_ge i (q (nj j)) with h2 | h2
        · have := (mem_cylinder_iff.mp (hyf (nj j) (q (nj j)) (H j))) i h2
          rw [this] at h
          exact ih i h
        · exact hnjtrue j i (by simp only [block, mem_Ico]; omega)
      · exact ih i h
  have hstab : ∀ j i, i < q (nj j + 1) → ∀ a, j + 1 ≤ a → H a i = H (j + 1) i := by
    intro j i hi a ha
    induction a, ha using Nat.le_induction with
    | base => rfl
    | succ a hja ih =>
      rw [hHs, ← ih]
      have hle : q (nj j + 1) ≤ q (nj a) := hqm.monotone (show nj j + 1 ≤ nj a by
        have := hnjm.monotone (show j + 1 ≤ a by omega)
        have := hnjlt j
        omega)
      split_ifs
      · exact (mem_cylinder_iff.mp (hyf (nj a) (q (nj a)) (H a))) i (by omega)
      · rfl
  let h : C := fun i => H (i + 1) i
  have hcyl : ∀ j, h ∈ cylinder (H (j + 1)) (q (nj j + 1)) := by
    intro j
    rw [mem_cylinder_iff]
    intro i hi
    show H (i + 1) i = H (j + 1) i
    rcases le_or_gt j i with hji | hij
    · exact hstab j i hi (i + 1) (by omega)
    · have hi' : i < q (nj i + 1) := by
        have := hqid (nj i + 1)
        have := hnjid i
        omega
      exact (hstab i i hi' (j + 1) (by omega)).symm
  have hcyl2 : ∀ j, H (j + 1) ∈ cylinder (yf (nj j) (q (nj j)) (H j)) (q (nj j + 1)) := by
    intro j
    rw [mem_cylinder_iff]
    intro i hi
    rw [hHs, if_pos hi]
  have hnotG : ∀ j, h ∉ G (nj j) := by
    intro j
    apply hzf (nj j) (q (nj j)) (H j) h
    rw [mem_cylinder_iff]
    intro i hi
    have h1 := (mem_cylinder_iff.mp (hcyl j)) i (by rw [hqs] at *; exact hi)
    have h2 := (mem_cylinder_iff.mp (hcyl2 j)) i (by rw [hqs] at *; exact hi)
    rw [h1, h2]
  have hhM : h ∈ M := hdown f h (fun i hi => hHf (i + 1) i hi) hfM
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hMG hhM)
  exact hnotG k (hGmono (hnjid k) hk)

end OMA107

open OMA107 OMA.S_mo_107354 in
theorem OMA.solution : type_of% @OMA.S_mo_107354.main := by
  classical
  intro I J hI hJ
  let MI : Set C := {f | {n | f n = true} ∈ I}
  let MJ : Set C := ⋃ x, {f : C | {n | f n = true} ∈ J x}
  have hMJ : IsMeagre MJ := isMeagre_iUnion hJ
  obtain ⟨p, hp0, hpm, hpI⟩ := core MI hI (fun f g hgf hf => I.lower
    (show {n | g n = true} ≤ {n | f n = true} from fun i hi => hgf i hi) hf)
  obtain ⟨q, hq0, hqm, hqJ⟩ := core MJ hMJ (fun f g hgf hf => by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hf
    exact Set.mem_iUnion.mpr ⟨x, (J x).lower
      (show {n | g n = true} ≤ {n | f n = true} from fun i hi => hgf i hi) hx⟩)
  refine ⟨p, q, hp0, hq0, hpm, hqm, fun A hA => ?_⟩
  have key := hpI (fun x => decide (x ∈ largeRows J A)) ?_
  · intro hmem
    apply key
    show {n | decide (n ∈ largeRows J A) = true} ∈ I
    simpa using hmem
  · intro N
    obtain ⟨m, hm, hmA⟩ := hA N
    refine ⟨m, hm, fun x hx => ?_⟩
    simp only [decide_eq_true_eq]
    show {y | (x, y) ∈ A} ∉ J x
    intro hfib
    apply hqJ (fun y => decide ((x, y) ∈ A)) ?_
    · exact Set.mem_iUnion.mpr ⟨x, by simpa using hfib⟩
    · intro N'
      obtain ⟨n, hn, hsub⟩ := hmA N'
      exact ⟨n, hn, fun y hy => by simpa using hsub (Set.mk_mem_prod hx hy)⟩
