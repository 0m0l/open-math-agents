import OMAReductions.R_mo_197894_R1

/-!
The first-row result of Marciniak–Maślanka–Śniady (arXiv:2005.13824,
Lemma 2.4) implies this concavity via Schensted's theorem. Here we give a
pointwise proof by splicing two increasing subsequences, and average it
using the order-preserving standardization of a deleted permutation.
-/

namespace OMASolution
open Finset OMA.S_mo_197894
open scoped Classical

private noncomputable def best {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (s : Finset α) : ℕ :=
  s.powerset.sup (fun t => if StrictMonoOn f (t : Set α) then t.card else 0)

private theorem card_le_best {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {s t : Finset α} (ht : t ⊆ s) (h : StrictMonoOn f (t : Set α)) :
    t.card ≤ best f s := by
  have b := Finset.le_sup (f := fun u : Finset α =>
    if StrictMonoOn f (u : Set α) then u.card else 0) (Finset.mem_powerset.mpr ht)
  simpa [best, h] using b

private theorem best_witness {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (s : Finset α) :
    ∃ t ⊆ s, StrictMonoOn f (t : Set α) ∧ t.card = best f s := by
  let F := fun t : Finset α => if StrictMonoOn f (t : Set α) then t.card else 0
  obtain ⟨t, ht, h⟩ := s.powerset.exists_mem_eq_sup ⟨∅, Finset.mem_powerset.mpr (empty_subset _)⟩ F
  by_cases hm : StrictMonoOn f (t : Set α)
  · exact ⟨t, Finset.mem_powerset.mp ht, hm, by simpa [best, F, hm] using h.symm⟩
  · refine ⟨∅, empty_subset _, by intro a ha; simp at ha, ?_⟩
    simpa [best, F, hm] using h.symm

private theorem best_mono {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) {s t : Finset α} (hst : s ⊆ t) : best f s ≤ best f t := by
  obtain ⟨u, h, hm, he⟩ := best_witness f s
  rw [← he]
  exact card_le_best (h.trans hst) hm

private theorem best_erase {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (s : Finset α) (x : α) : best f s ≤ best f (s.erase x) + 1 := by
  obtain ⟨t, ht, hm, he⟩ := best_witness f s
  have h := card_le_best (Finset.erase_subset_erase x ht)
    (hm.mono (show (↑(t.erase x) : Set α) ⊆ t from erase_subset _ _))
  have hh : t.card ≤ (t.erase x).card + 1 := by
    by_cases hx : x ∈ t
    · rw [Finset.card_erase_of_mem hx]; omega
    · simp [Finset.erase_eq_of_notMem hx]
  omega

private theorem chain_le_best {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {s : Finset α} {k : ℕ} (u : Fin k → α)
    (hu : StrictMono u) (hv : StrictMono (f ∘ u)) (hs : ∀ j, u j ∈ s) :
    k ≤ best f s := by
  have E : (Finset.univ.image u).card = k := by
    rw [Finset.card_image_of_injective _ hu.injective, Finset.card_univ, Fintype.card_fin]
  rw [← E]
  apply card_le_best
  · intro j hj
    obtain ⟨i, -, rfl⟩ := mem_image.mp hj
    exact hs i
  · intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    exact hv (hu.lt_iff_lt.mp hab)

private theorem stitch_left {α : Type*} [LinearOrder α] {k : ℕ}
    {p : Fin (k+1) → α} {q : Fin k → α} (hp : StrictMono p) (hq : StrictMono q)
    (i : Fin k) (hc : p i.castSucc < q i) :
    StrictMono (fun j : Fin (k+1) =>
      if h : j.val ≤ i.val then p j else q ⟨j.val-1, by omega⟩) := by
  intro a b hab
  dsimp only
  split_ifs with ha hb hb
  · exact hp hab
  · exact (hp.monotone (show a ≤ i.castSucc from ha)).trans_lt
      (hc.trans_le (hq.monotone (show i ≤ (⟨b.val-1, by omega⟩ : Fin k) from by
        change i.val ≤ b.val-1; omega)))
  · change a.val < b.val at hab
    omega
  · apply hq
    change a.val - 1 < b.val - 1
    change a.val < b.val at hab
    omega

private theorem stitch_right {α : Type*} [LinearOrder α] {k : ℕ}
    {p : Fin (k+1) → α} {q : Fin k → α} (hp : StrictMono p) (hq : StrictMono q)
    (i : Fin k) (hc : q i < p i.succ) :
    StrictMono (fun j : Fin (k+1) =>
      if h : j.val ≤ i.val then q ⟨j.val, by omega⟩ else p j) := by
  intro a b hab
  dsimp only
  split_ifs with ha hb hb
  · exact hq (show a.val < b.val from hab)
  · exact (hq.monotone (show (⟨a.val, by omega⟩ : Fin k) ≤ i from ha)).trans_lt
      (hc.trans_le (hp.monotone (show i.succ ≤ b from by
        change i.val+1 ≤ b.val; omega)))
  · change a.val < b.val at hab
    omega
  · exact hp hab

private theorem four_scores {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+2) → β) :
    best f univ + best f ((univ.erase (0 : Fin (n+2))).erase (Fin.last (n+1))) ≤
      best f (univ.erase (0 : Fin (n+2))) + best f (univ.erase (Fin.last (n+1))) := by
  let l : Fin (n+2) := 0
  let r : Fin (n+2) := Fin.last (n+1)
  let sl := univ.erase r
  let sr := univ.erase l
  let sm := sr.erase r
  change best f univ + best f sm ≤ best f sr + best f sl
  have rl : sm ⊆ sl := by
    intro j hj
    exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ _⟩
  have rm : sm ⊆ sr := erase_subset _ _
  have hl := best_mono f rl
  have hr := best_mono f rm
  have eu : best f univ ≤ best f sr + 1 := best_erase f univ l
  have ev : best f univ ≤ best f sl + 1 := best_erase f univ r
  by_contra! hbad
  let k := best f sm
  have hfull : best f univ = k+1 := by dsimp [k]; omega
  have hleft : best f sl = k := by dsimp [k]; omega
  have hright : best f sr = k := by dsimp [k]; omega
  have hne : l ≠ r := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = n+1 at hv
    omega
  have single : 1 ≤ best f sl := by
    have hh := card_le_best (f := f) (s := sl) (t := {l})
      (by simp [sl, hne]) (by simp [StrictMonoOn])
    simpa using hh
  have hk : 0 < k := by omega
  obtain ⟨T, _, hT, hTc⟩ := best_witness f (Finset.univ : Finset (Fin (n+2)))
  obtain ⟨U, hU, hUm, hUc⟩ := best_witness f sm
  let p := T.orderEmbOfFin (hTc.trans hfull)
  let q := U.orderEmbOfFin hUc
  have tp (i : Fin (k+1)) : p i ∈ T := Finset.orderEmbOfFin_mem _ _ _
  have uq (i : Fin k) : q i ∈ sm := hU (Finset.orderEmbOfFin_mem _ _ _)
  have hp : StrictMono p := p.strictMono
  have hq : StrictMono q := q.strictMono
  have hpf : StrictMono (f ∘ p) := fun i j h => hT (tp i) (tp j) (hp h)
  have hqf : StrictMono (f ∘ q) := fun i j h =>
    hUm (Finset.orderEmbOfFin_mem _ _ _) (Finset.orderEmbOfFin_mem _ _ _) (hq h)
  have both (x : Fin (n+2)) (hx : best f (univ.erase x) = k) : x ∈ T := by
    by_contra hh
    have hs : T ⊆ univ.erase x := fun i hi => mem_erase.mpr
      ⟨fun he => hh (he ▸ hi), mem_univ _⟩
    have hb := card_le_best hs hT
    omega
  have lT := both l hright
  have rT := both r hleft
  have pl : p 0 = l := by
    have H := T.range_orderEmbOfFin (hTc.trans hfull)
    change Set.range (fun i => p i) = (T : Set (Fin (n+2))) at H
    obtain ⟨i, hi⟩ : ∃ i, p i = l := by
      rw [← Set.mem_range, H]
      exact lT
    exact le_antisymm ((hp.monotone (Fin.zero_le i)).trans_eq hi) (Fin.zero_le _)
  have pr : p (Fin.last k) = r := by
    have H := T.range_orderEmbOfFin (hTc.trans hfull)
    change Set.range (fun i => p i) = (T : Set (Fin (n+2))) at H
    obtain ⟨i, hi⟩ : ∃ i, p i = r := by
      rw [← Set.mem_range, H]
      exact rT
    exact le_antisymm (Fin.le_last _) (hi.symm.trans_le (hp.monotone (Fin.le_last i)))
  have nol (i : Fin k) (h1 : p i.castSucc < q i) (h2 : f (p i.castSucc) < f (q i)) : False := by
    let z : Fin (k+1) → Fin (n+2) := fun j =>
      if h : j.val ≤ i.val then p j else q ⟨j.val-1, by omega⟩
    have hz : StrictMono z := stitch_left hp hq i h1
    have hzf : StrictMono (f ∘ z) := by
      have he : f ∘ z = (fun j : Fin (k+1) =>
          if h : j.val ≤ i.val then (f ∘ p) j else (f ∘ q) ⟨j.val-1, by omega⟩) := by
        funext j
        by_cases hj : j.val ≤ i.val <;> simp [z, hj]
      rw [he]
      exact stitch_left hpf hqf i h2
    have hm (j : Fin (k+1)) : z j ∈ sl := by
      dsimp [z]
      split_ifs with hj
      · have hk' : j < Fin.last k := by change j.val < k; omega
        exact mem_erase.mpr ⟨(show p j < r from (hp hk').trans_eq pr).ne, mem_univ _⟩
      · exact rl (uq _)
    have hh := chain_le_best z hz hzf hm
    omega
  have nor (i : Fin k) (h1 : q i < p i.succ) (h2 : f (q i) < f (p i.succ)) : False := by
    let z : Fin (k+1) → Fin (n+2) := fun j =>
      if h : j.val ≤ i.val then q ⟨j.val, by omega⟩ else p j
    have hz : StrictMono z := stitch_right hp hq i h1
    have hzf : StrictMono (f ∘ z) := by
      have he : f ∘ z = (fun j : Fin (k+1) =>
          if h : j.val ≤ i.val then (f ∘ q) ⟨j.val, by omega⟩ else (f ∘ p) j) := by
        funext j
        by_cases hj : j.val ≤ i.val <;> simp [z, hj]
      rw [he]
      exact stitch_right hpf hqf i h2
    have hm (j : Fin (k+1)) : z j ∈ sr := by
      dsimp [z]
      split_ifs with hj
      · exact rm (uq _)
      · have hk' : 0 < j := by change 0 < j.val; omega
        exact mem_erase.mpr ⟨(show l < p j from pl.symm.trans_lt (hp hk')).ne', mem_univ _⟩
    have hh := chain_le_best z hz hzf hm
    omega
  have advance (j : ℕ) (hj : j < k) : p ⟨j+1, by omega⟩ ≤ q ⟨j,hj⟩ := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      let i : Fin k := ⟨j,hj⟩
      have hpq : p i.castSucc < q i := by
        cases j with
        | zero =>
          have hni := (mem_erase.mp (rm (uq i))).1
          change p 0 < q i
          rw [pl]
          exact lt_of_le_of_ne (Fin.zero_le _) hni.symm
        | succ j =>
          have H := ih j (by omega) (by omega)
          exact H.trans_lt (hq (show (⟨j, by omega⟩ : Fin k) < i from by
            change j < j+1; omega))
      have hc : f (q i) ≤ f (p i.castSucc) := le_of_not_gt (fun h => nol i hpq h)
      have hc' : f (q i) < f (p i.succ) := hc.trans_lt (hpf (show i.castSucc < i.succ from by
        change i.val < i.val+1; omega))
      exact le_of_not_gt (fun h => nor i h hc')
  have hv := advance (k-1) (by omega)
  have hh : (⟨k-1+1, by omega⟩ : Fin (k+1)) = Fin.last k := by ext; simp; omega
  rw [hh, pr] at hv
  have hn := (mem_erase.mp (uq ⟨k-1,by omega⟩)).1
  exact hn (le_antisymm (Fin.le_last _) hv)

private def deletePerm {n : ℕ} (j : Fin (n+1)) (p : Equiv.Perm (Fin (n+1))) :
    Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv j).trans <|
    (Equiv.subtypeEquiv p (fun _ => (not_congr p.injective.eq_iff).symm)).trans
      (finSuccAboveEquiv (p j)).symm

private theorem delete_apply {n : ℕ} (j : Fin (n+1))
    (p : Equiv.Perm (Fin (n+1))) (a : Fin n) :
    (p j).succAbove (deletePerm j p a) = p (j.succAbove a) := by
  have h := (finSuccAboveEquiv (p j)).apply_symm_apply
    ((Equiv.subtypeEquiv p (fun _ => (not_congr p.injective.eq_iff).symm)) (finSuccAboveEquiv j a))
  have := congrArg Subtype.val h
  simpa only [deletePerm, Equiv.trans_apply, finSuccAboveEquiv_apply, Equiv.subtypeEquiv_apply]
    using this

private def insertPerm {n : ℕ} (j t : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' j).trans ((Equiv.optionCongr p).trans (finSuccEquiv' t).symm)

private theorem insert_at {n : ℕ} (j t : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    insertPerm j t p j = t := by simp [insertPerm]

private theorem insert_above {n : ℕ} (j t : Fin (n+1)) (p : Equiv.Perm (Fin n))
    (a : Fin n) : insertPerm j t p (j.succAbove a) = t.succAbove (p a) := by
  simp [insertPerm]

private def splitPerm {n : ℕ} (j : Fin (n+1)) :
    Equiv.Perm (Fin (n+1)) ≃ Fin (n+1) × Equiv.Perm (Fin n) where
  toFun p := (p j, deletePerm j p)
  invFun z := insertPerm j z.1 z.2
  left_inv p := by
    apply Equiv.ext
    intro x
    change insertPerm j (p j) (deletePerm j p) x = p x
    refine Fin.succAboveCases j ?_ (fun a => ?_) x
    · exact insert_at _ _ _
    · rw [insert_above, delete_apply]
  right_inv := by
    rintro ⟨t,p⟩
    apply Prod.ext
    · exact insert_at j t p
    · apply Equiv.ext
      intro a
      change deletePerm j (insertPerm j t p) a = p a
      have E := delete_apply j (insertPerm j t p) a
      rw [insert_at, insert_above] at E
      exact (Fin.succAbove_right_injective (p := t)) E

private theorem sum_delete {n : ℕ} (j : Fin (n+1)) (F : Equiv.Perm (Fin n) → ℝ) :
    (∑ p : Equiv.Perm (Fin (n+1)), F (deletePerm j p)) =
      (n+1 : ℝ) * ∑ p : Equiv.Perm (Fin n), F p := by
  calc
    _ = ∑ z : Fin (n+1) × Equiv.Perm (Fin n), F z.2 :=
      Fintype.sum_equiv (splitPerm j) _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul]

private theorem best_image {α β γ δ : Type*}
    [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]
    (e : α ↪o β) (g : α → γ) (f : β → δ) (s : Finset α)
    (h : ∀ a b, g a < g b ↔ f (e a) < f (e b)) : best f (s.image e) = best g s := by
  have grows (t : Finset α) : StrictMonoOn f (↑(t.image e) : Set β) ↔ StrictMonoOn g (t : Set α) := by
    constructor
    · intro hm a ha b hb ha'
      exact (h a b).mpr (hm (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) (e.strictMono ha'))
    · intro hm a ha b hb hab
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      exact (h a b).mp (hm ha' hb' (e.lt_iff_lt.mp hab))
  apply le_antisymm
  · obtain ⟨t, ht, hm, E⟩ := best_witness f (s.image e)
    obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.mp ht
    rw [← E, Finset.card_image_of_injective _ e.injective]
    exact card_le_best hv ((grows v).mp hm)
  · obtain ⟨t, ht, hm, E⟩ := best_witness g s
    rw [← E, ← Finset.card_image_of_injective t e.injective]
    exact card_le_best (Finset.image_subset_image ht) ((grows t).mpr hm)

private theorem best_delete {n : ℕ} (p : Equiv.Perm (Fin (n+1)))
    (j : Fin (n+1)) (s : Finset (Fin n)) :
    best p (s.image j.succAbove) = best (deletePerm j p) s := by
  apply best_image (Fin.succAboveOrderEmb j)
  intro a b
  have h := (Fin.succAboveOrderEmb (p j)).lt_iff_lt
    (a := deletePerm j p a) (b := deletePerm j p b)
  change (p j).succAbove (deletePerm j p a) < (p j).succAbove (deletePerm j p b) ↔ _ at h
  change deletePerm j p a < deletePerm j p b ↔ p (j.succAbove a) < p (j.succAbove b)
  simpa only [delete_apply] using h.symm

private theorem best_lis {n : ℕ} (p : Equiv.Perm (Fin n)) : best p univ = lis p := by
  have h : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
  unfold best lis
  apply Finset.sup_congr h
  intro t _
  split_ifs <;> simp_all

private theorem univ_image_above {n : ℕ} (j : Fin (n+1)) :
    (Finset.univ : Finset (Fin n)).image j.succAbove = univ.erase j := by
  ext a
  simp

private theorem middle_image (n : ℕ) :
    ((Finset.univ : Finset (Fin (n+1))).erase (Fin.last n)).image
        (0 : Fin (n+2)).succAbove =
      (univ.erase (0 : Fin (n+2))).erase (Fin.last (n+1)) := by
  have H := univ_image_above (0 : Fin (n+2))
  rw [Finset.image_erase (Fin.succAbove_right_injective (p := (0 : Fin (n+2))))]
  rw [H]
  simp

private theorem adjacent_mean (n : ℕ) : mean (n+2) + mean n ≤ 2 * mean (n+1) := by
  let j : Fin (n+2) := 0
  let t : Fin (n+2) := Fin.last (n+1)
  let r : Fin (n+1) := Fin.last n
  have point (p : Equiv.Perm (Fin (n+2))) :
      (lis p : ℝ) + lis (deletePerm r (deletePerm j p)) ≤
        (lis (deletePerm j p) : ℝ) + lis (deletePerm t p) := by
    have H := four_scores (⇑p)
    change best p univ + best p ((univ.erase j).erase t) ≤ _ + _ at H
    have A (a : Fin (n+2)) : best p (univ.erase a) = lis (deletePerm a p) := by
      rw [← univ_image_above, best_delete, best_lis]
    have B : best p ((univ.erase j).erase t) = lis (deletePerm r (deletePerm j p)) := by
      rw [← middle_image n, best_delete]
      change best (deletePerm j p) (univ.erase r) = _
      rw [← univ_image_above, best_delete, best_lis]
    rw [best_lis, B, A j, A t] at H
    exact_mod_cast H
  have H := Finset.sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin (n+2)))))
    (fun p _ => point p)
  simp only [Finset.sum_add_distrib] at H
  rw [sum_delete j (fun p => (lis (deletePerm r p) : ℝ)),
    sum_delete r (fun p => (lis p : ℝ)), sum_delete j (fun p => (lis p : ℝ)),
    sum_delete t (fun p => (lis p : ℝ))] at H
  let b := ∑ p : Equiv.Perm (Fin n), (lis p : ℝ)
  let c := ∑ p : Equiv.Perm (Fin (n+1)), (lis p : ℝ)
  let d := ∑ p : Equiv.Perm (Fin (n+2)), (lis p : ℝ)
  change d + (↑(n+1)+1) * ((↑n+1) * b) ≤ (↑(n+1)+1) * c + (↑(n+1)+1) * c at H
  have hp : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  change d / ((n+2).factorial : ℝ) + b / (n.factorial : ℝ) ≤
    2 * (c / ((n+1).factorial : ℝ))
  rw [Nat.factorial_succ (n+1), Nat.factorial_succ n]
  push_cast
  have hp₁ : (0 : ℝ) < (n:ℝ)+1 := by positivity
  have hp₂ : (0 : ℝ) < (n:ℝ)+1+1 := by positivity
  field_simp
  push_cast at H
  nlinarith only [H]

end OMASolution

theorem OMA.solution : OMA.R_mo_197894_R1.H3 := by
  unfold OMA.R_mo_197894_R1.H3
  apply antitone_nat_of_succ_le
  intro n
  have h := OMASolution.adjacent_mean n
  linarith
