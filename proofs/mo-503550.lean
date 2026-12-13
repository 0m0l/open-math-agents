import OMAStatements.S_mo_503550
import Mathlib

open Set Filter
open OMA.S_mo_503550

private def envelope (a : Equiv.Perm ℕ) (x : ℕ) : ℕ :=
  (Finset.range (a x + 1)).sup a.symm

private theorem pat_bound (a : Equiv.Perm ℕ) (U : Set ℕ) (hU : U.Infinite) (n : ℕ) :
    Nat.nth (· ∈ U) (pattern a U n) ≤ envelope a (Nat.nth (· ∈ U) n) := by
  classical
  let x := Nat.nth (· ∈ U) n
  let S := (a '' U) ∩ Iio (a x)
  have hx : x ∈ U := Nat.nth_mem n (fun hf => (hU hf).elim)
  have hfin : S.Finite := (Set.finite_lt_nat (a x)).subset inter_subset_right
  by_contra! h
  let T := U ∩ Iio (Nat.nth (· ∈ U) (pattern a U n))
  have hsub : insert (a x) S ⊆ a '' T := by
    intro y hy
    have hyU : y ∈ a '' U := by
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact mem_image_of_mem a hx
      · exact hy.1
    have hya : y ≤ a x := by
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact le_rfl
      · exact le_of_lt hy.2
    obtain ⟨z, hz, rfl⟩ := hyU
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    have hh := Finset.le_sup (f := a.symm) (s := Finset.range (a x + 1)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hya))
    exact lt_of_le_of_lt (by simpa [envelope] using hh) h
  have hT : T.Finite := (Set.finite_lt_nat _).subset inter_subset_right
  have hc := Set.ncard_le_ncard hsub (hT.image a)
  rw [Set.ncard_image_of_injective _ a.injective, Set.ncard_insert_of_notMem (by simp [S]) hfin] at hc
  have ht : T.ncard = pattern a U n := by
    let m := Nat.nth (· ∈ U) (pattern a U n)
    have heq : T = ↑((Finset.range m).filter (· ∈ U)) := by ext; simp [T, m, and_comm]
    rw [heq, Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth (fun hf => (hU hf).elim)
  change pattern a U n + 1 ≤ T.ncard at hc
  omega

private theorem swaps (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ b : Equiv.Perm ℕ, ∀ i, b (2 * v i) = 2 * v (i+1) + 1 := by
  classical
  let l : ℕ → ℕ := fun i => 2 * v i
  let r : ℕ → ℕ := fun i => 2 * v (i+1) + 1
  have hl : Function.Injective l := fun i j h => hv.injective (by dsimp [l] at h; omega)
  have hr : Function.Injective r := by
    intro i j h
    have hh : v (i+1) = v (j+1) := by dsimp [r] at h; omega
    have := hv.injective hh
    omega
  have hd (i j : ℕ) : l i ≠ r j := by dsimp [l, r]; omega
  let f : ℕ → ℕ := fun x => if h : ∃ i, l i = x then r (Classical.choose h)
    else if h : ∃ i, r i = x then l (Classical.choose h) else x
  have fl (i : ℕ) : f (l i) = r i := by
    have h : ∃ j, l j = l i := ⟨i, rfl⟩
    rw [show f (l i) = _ from dif_pos h, hl (Classical.choose_spec h)]
  have fr (i : ℕ) : f (r i) = l i := by
    have h : ∃ j, r j = r i := ⟨i, rfl⟩
    have hn : ¬ ∃ j, l j = r i := fun ⟨j, hj⟩ => hd j i hj
    simp only [f, dif_neg hn, dif_pos h, hr (Classical.choose_spec h)]
  have hf : Function.Involutive f := by
    intro x
    by_cases h : ∃ i, l i = x
    · obtain ⟨i, rfl⟩ := h
      rw [fl, fr]
    by_cases h' : ∃ i, r i = x
    · obtain ⟨i, rfl⟩ := h'
      rw [fr, fl]
    have he : f x = x := by simp [f, h, h']
    rw [he, he]
  exact ⟨⟨f, f, hf, hf⟩, fl⟩

theorem OMA.solution : type_of% @OMA.S_mo_503550.main := by
  classical
  unfold frakO
  apply le_csInf
  · refine ⟨Cardinal.mk (Set.univ : Set (Equiv.Perm ℕ)), Set.univ, rfl, ?_⟩
    intro b
    refine ⟨b, mem_univ _, univ, Set.infinite_univ, ?_⟩
    intro n
    simp [pattern, Nat.nth_true, Set.image_univ_of_surjective b.surjective, Set.ncard_Iio_nat]
  rintro κ ⟨A, rfl, hA⟩
  let F := envelope '' A
  have hCard : Cardinal.mk F ≤ Cardinal.mk A := Cardinal.mk_image_le
  refine le_trans (csInf_le (OrderBot.bddBelow _) ⟨F, rfl, ?_⟩) hCard
  rintro ⟨g, hg⟩
  let G : ℕ → ℕ := fun x => x + 1 + (Finset.range (x+1)).sup g
  have hgG (x : ℕ) : g x ≤ G x := by
    have hh : g x ≤ (Finset.range (x+1)).sup g := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self x))
    dsimp [G]
    omega
  have hGx (x : ℕ) : x < G x := by dsimp [G]; omega
  have hG : Monotone G := by
    intro x y h
    have hh : (Finset.range (x+1)).sup g ≤ (Finset.range (y+1)).sup g :=
      Finset.sup_mono (Finset.range_mono (by omega))
    dsimp [G]
    omega
  let v : ℕ → ℕ := fun i => G^[i] i
  have hv : StrictMono v := strictMono_nat_of_lt_succ (fun i => by
    change G^[i] i < G^[i+1] (i+1)
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_lt ((hG.iterate i) (Nat.le_succ i)) (hGx _))
  obtain ⟨b, hb⟩ := swaps v hv
  obtain ⟨a, ha, U, hU, hpat⟩ := hA b
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg (envelope a) ⟨a, ha, rfl⟩)
  let K := max N ((Finset.range N).sup (envelope a))
  have hglob (x : ℕ) : envelope a x ≤ G (max x K) := by
    by_cases hx : N ≤ x
    · exact (hN x hx).trans ((hgG x).trans (hG (le_max_left _ _)))
    · have hs := Finset.le_sup (f := envelope a) (Finset.mem_range.mpr (by omega : x < N))
      exact hs.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hGx _).le))
  let e := Nat.nth (· ∈ U)
  have he : StrictMono e := Nat.nth_strictMono hU
  let M := max (e (2 * v 0)) K + 1
  have aux (i : ℕ) : max (e (2 * v i)) K ≤ G^[i] M := by
    induction i with
    | zero => exact Nat.le_succ _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hs := pat_bound a U hU (2 * v i)
      rw [← hpat, hb] at hs
      change e (2 * v (i+1) + 1) ≤ envelope a (e (2 * v i)) at hs
      apply max_le
      · exact (he.monotone (Nat.le_succ _)).trans (hs.trans ((hglob _).trans (hG ih)))
      · exact (le_max_right _ _).trans (ih.trans (hGx _).le)
  have hh := (le_max_left (e (2 * v M)) K).trans (aux M)
  have hlow : 2 * v M ≤ e (2 * v M) := he.id_le _
  have hpos : 0 < v M := lt_of_lt_of_le (Nat.succ_pos _) (hv.id_le M)
  change e (2 * v M) ≤ v M at hh
  omega
