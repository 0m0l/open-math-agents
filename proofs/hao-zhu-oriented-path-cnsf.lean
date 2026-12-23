import OMAStatements.S_hao_zhu_oriented_path_cnsf
import Mathlib.Data.Fintype.Prod

/-!
# Proof of `hao-zhu-oriented-path-cnsf`

We prove that the chromatic noncommutative symmetric function (represented by
its signed coefficients in the first-kind power sum basis) determines an
oriented path up to isomorphism.

In fact, only the length-2 (single-cut) and length-3 (two-cut) coefficients are
needed:
1. For any orientation `orient` and cut set `keep`, each retained block `[a, b]`
   has telescoping total degree `(if b < n then ±1 else 0) - (if a > 0 then ±1 else 0)`,
   and the length of `composition orient keep` is `n + 1 - |keep|`, so there is
   no sign cancellation in `coeff` and `n = m` follows immediately from the sum
   of parts (or the length-1 composition `[n + 1]`).
2. The length-2 compositions `[i + 1, n - i]` classify every edge `i` as either
   anti-symmetric (`orient i ≠ orient i.rev`, in which case its exact direction
   is determined) or symmetric (`orient i = orient i.rev`).
3. If there is no symmetric edge, the two paths are equal. Otherwise, let `k₀` be
   the least symmetric edge. Replacing either path by its reversed-and-bit-flipped
   isomorphic copy fixes every anti-symmetric edge and flips every symmetric edge,
   so we may assume `orient k₀ = orient k₀.rev = true`. Now the two paths agree
   on every edge `i` with `i ≤ k₀` or `k₀.rev ≤ i`.
4. For every edge `j` with `k₀ < j ≤ j.rev`, consider the length-3 composition
   `target = [k₀ + 1, j - k₀, n - j]`. Because `j - k₀ < n - j` and `k₀ + 1 < n - j`,
   every pair `(i₁, j₁) ≠ (k₀, j)` with `i₁ < j₁` producing `target` satisfies
   `i₁ ≤ k₀` and `k₀.rev ≤ j₁` (where the two paths already agree), while
   `(k₀, j)` produces `target` iff `orient j = true`. Hence the length-3 counts
   force `orient j` to agree for all `j`.
-/

open scoped BigOperators
open OMA.S_hao_zhu_oriented_path_cnsf

namespace HaoZhuPathCnsf

/-! ## Basic definitions -/

/-- Reverse the path and flip every edge orientation (the unique non-trivial isomorphism). -/
private def revFlip {n : ℕ} (o : Fin n → Bool) : Fin n → Bool :=
  fun i => !(o i.rev)

/-- Reverse the retained edge mask. -/
private def keepRev {n : ℕ} (k : Fin n → Bool) : Fin n → Bool :=
  fun i => k i.rev

/-- The ordering predicate used by `composition`. -/
private def blockLe (a b : ℤ × ℕ) : Bool :=
  decide (b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2))

/-- Signed edge contribution: `+1` for `true`, `-1` for `false`. -/
private def edgeDeg {n : ℕ} (o : Fin n → Bool) (i : Fin n) : ℤ :=
  if o i then 1 else -1

/-- Out-degree minus in-degree of vertex `v` in the oriented path `o`. -/
private def outMinusIn {n : ℕ} (o : Fin n → Bool) (v : Fin (n + 1)) : ℤ :=
  (if h : v.val < n then edgeDeg o ⟨v.val, h⟩ else 0) -
  (if h : 0 < v.val then edgeDeg o ⟨v.val - 1, by omega⟩ else 0)

/-- The 2-part composition arising from deleting a single edge `i`. -/
private def comp2 {n : ℕ} (o : Fin n → Bool) (i : Fin n) : List ℕ :=
  if o i then [i.val + 1, n - i.val] else [n - i.val, i.val + 1]

/-- The 3-part composition arising from deleting two edges `i < j`. -/
private def comp3 {n : ℕ} (o : Fin n → Bool) (i j : Fin n) : List ℕ :=
  let a := i.val + 1
  let b := j.val - i.val
  let c := n - j.val
  match o i, o j with
  | true, true   => [a, b, c]
  | false, false => [c, b, a]
  | true, false  => [max a c, min a c, b]
  | false, true  => [b, max a c, min a c]

/-- Retained edge mask keeping every edge except `i`. -/
private def keepCut1 {n : ℕ} (i : Fin n) : Fin n → Bool :=
  fun k => decide (k ≠ i)

/-- Retained edge mask keeping every edge except `i` and `j`. -/
private def keepCut2 {n : ℕ} (i j : Fin n) : Fin n → Bool :=
  fun k => decide (k ≠ i ∧ k ≠ j)

private noncomputable def countComp {n : ℕ} (o : Fin n → Bool) (parts : List ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun keep : Fin n → Bool => composition o keep = parts).card

private def count2 {n : ℕ} (o : Fin n → Bool) (parts : List ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => comp2 o i = parts).card

private def count3 {n : ℕ} (o : Fin n → Bool) (parts : List ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ comp3 o p.1 p.2 = parts).card

/-! ## Symmetry under `revFlip` -/

private lemma revFlip_revFlip {n : ℕ} (o : Fin n → Bool) : revFlip (revFlip o) = o := by
  funext i
  simp [revFlip, Fin.rev_rev]

private lemma keepRev_keepRev {n : ℕ} (k : Fin n → Bool) : keepRev (keepRev k) = k := by
  funext i
  simp [keepRev, Fin.rev_rev]

private lemma arrow_revFlip_iff {n : ℕ} (o : Fin n → Bool) (u v : Fin (n + 1)) :
    Arrow (revFlip o) u v ↔ Arrow o u.rev v.rev := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [revFlip] at hi
    cases h : o i.rev <;> simp_all [Fin.val_rev] <;> omega
  · rintro ⟨i, hi⟩
    refine ⟨i.rev, ?_⟩
    simp only [revFlip, Fin.rev_rev]
    cases h : o i <;> simp_all [Fin.val_rev] <;> omega

private lemma sameBlock_keepRev_iff {n : ℕ} (keep : Fin n → Bool) (u v : Fin (n + 1)) :
    SameBlock (keepRev keep) u.rev v.rev ↔ SameBlock keep u v := by
  constructor
  · intro h i hmin hmax
    have h1 := h i.rev
      (by simp only [Fin.val_rev, Nat.min_def, Nat.max_def] at hmin hmax ⊢; split_ifs at hmin hmax ⊢ <;> omega)
      (by simp only [Fin.val_rev, Nat.min_def, Nat.max_def] at hmin hmax ⊢; split_ifs at hmin hmax ⊢ <;> omega)
    simpa [keepRev, Fin.rev_rev] using h1
  · intro h i hmin hmax
    have h1 := h i.rev
      (by simp only [Fin.val_rev, Nat.min_def, Nat.max_def] at hmin hmax ⊢; split_ifs at hmin hmax ⊢ <;> omega)
      (by simp only [Fin.val_rev, Nat.min_def, Nat.max_def] at hmin hmax ⊢; split_ifs at hmin hmax ⊢ <;> omega)
    simpa [keepRev] using h1

private lemma sameBlock_refl {n : ℕ} (keep : Fin n → Bool) (u : Fin (n + 1)) :
    SameBlock keep u u := by
  intro i hmin hmax
  omega

private lemma sameBlock_symm {n : ℕ} {keep : Fin n → Bool} {u v : Fin (n + 1)}
    (h : SameBlock keep u v) : SameBlock keep v u := by
  intro i hmin hmax
  rw [Nat.min_comm] at hmin
  rw [Nat.max_comm] at hmax
  exact h i hmin hmax

private lemma sameBlock_trans {n : ℕ} {keep : Fin n → Bool} {u v w : Fin (n + 1)}
    (h1 : SameBlock keep u v) (h2 : SameBlock keep v w) : SameBlock keep u w := by
  intro i hmin hmax
  by_cases hc : min u.val v.val ≤ i.val ∧ i.val < max u.val v.val
  · exact h1 i hc.1 hc.2
  · exact h2 i
      (by simp only [Nat.min_def, Nat.max_def] at hmin hmax hc ⊢; split_ifs at hmin hmax hc ⊢ <;> omega)
      (by simp only [Nat.min_def, Nat.max_def] at hmin hmax hc ⊢; split_ifs at hmin hmax hc ⊢ <;> omega)

private lemma blockLe_trans (a b c : ℤ × ℕ) (h1 : blockLe a b = true) (h2 : blockLe b c = true) :
    blockLe a c = true := by
  simp only [blockLe, decide_eq_true_eq] at *
  omega

private lemma blockLe_total (a b : ℤ × ℕ) : (blockLe a b || blockLe b a) = true := by
  simp only [blockLe, Bool.or_eq_true, decide_eq_true_eq]
  omega

private lemma blockLe_antisymm (a b : ℤ × ℕ) (h1 : blockLe a b = true) (h2 : blockLe b a = true) :
    a = b := by
  simp only [blockLe, decide_eq_true_eq] at *
  ext <;> omega

private lemma mergeSort_perm_eq {l₁ l₂ : List (ℤ × ℕ)} (hp : l₁.Perm l₂) :
    l₁.mergeSort blockLe = l₂.mergeSort blockLe := by
  have hs₁ : (l₁.mergeSort blockLe).Pairwise (fun a b => blockLe a b = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => blockLe_trans a b c h1 h2)
      (fun a b => blockLe_total a b) l₁
  have hs₂ : (l₂.mergeSort blockLe).Pairwise (fun a b => blockLe a b = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => blockLe_trans a b c h1 h2)
      (fun a b => blockLe_total a b) l₂
  have hp' : (l₁.mergeSort blockLe).Perm (l₂.mergeSort blockLe) :=
    (List.mergeSort_perm l₁ blockLe).trans (hp.trans (List.mergeSort_perm l₂ blockLe).symm)
  exact hp'.eq_of_pairwise (fun a b _ _ h1 h2 => blockLe_antisymm a b h1 h2) hs₁ hs₂

private lemma blockData_revFlip {n : ℕ} (o keep : Fin n → Bool) (u : Fin (n + 1)) :
    blockData (revFlip o) (keepRev keep) u.rev = blockData o keep u := by
  classical
  unfold blockData
  have hcard :
      (Finset.univ.filter (SameBlock (keepRev keep) u.rev)).card =
      (Finset.univ.filter (SameBlock keep u)).card := by
    refine Finset.card_bij (fun v _ => v.rev) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (sameBlock_keepRev_iff keep u v.rev).mp (by simpa [Fin.rev_rev] using hv)
    · intro v₁ _ v₂ _ h
      exact Fin.rev_injective h
    · intro v hv
      refine ⟨v.rev, ?_, Fin.rev_rev v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (sameBlock_keepRev_iff keep u v).mpr hv
  have hsum :
      (∑ v ∈ Finset.univ.filter (SameBlock (keepRev keep) u.rev),
        (((Finset.univ.filter (Arrow (revFlip o) v)).card : ℤ) -
         ((Finset.univ.filter (fun w => Arrow (revFlip o) w v)).card : ℤ))) =
      (∑ v ∈ Finset.univ.filter (SameBlock keep u),
        (((Finset.univ.filter (Arrow o v)).card : ℤ) -
         ((Finset.univ.filter (fun w => Arrow o w v)).card : ℤ))) := by
    refine Finset.sum_bij (fun v _ => v.rev) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (sameBlock_keepRev_iff keep u v.rev).mp (by simpa [Fin.rev_rev] using hv)
    · intro v₁ _ v₂ _ h
      exact Fin.rev_injective h
    · intro v hv
      refine ⟨v.rev, ?_, Fin.rev_rev v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (sameBlock_keepRev_iff keep u v).mpr hv
    · intro v _
      have hout :
          (Finset.univ.filter (Arrow (revFlip o) v)).card =
          (Finset.univ.filter (Arrow o v.rev)).card := by
        refine Finset.card_bij (fun w _ => w.rev) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact (arrow_revFlip_iff o v w).mp hw
        · intro w₁ _ w₂ _ h
          exact Fin.rev_injective h
        · intro w hw
          refine ⟨w.rev, ?_, Fin.rev_rev w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact (arrow_revFlip_iff o v w.rev).mpr (by simpa [Fin.rev_rev] using hw)
      have hin :
          (Finset.univ.filter (fun w => Arrow (revFlip o) w v)).card =
          (Finset.univ.filter (fun w => Arrow o w v.rev)).card := by
        refine Finset.card_bij (fun w _ => w.rev) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact (arrow_revFlip_iff o w v).mp hw
        · intro w₁ _ w₂ _ h
          exact Fin.rev_injective h
        · intro w hw
          refine ⟨w.rev, ?_, Fin.rev_rev w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact (arrow_revFlip_iff o w.rev v).mpr (by simpa [Fin.rev_rev] using hw)
      rw [hout, hin]
  exact Prod.ext hsum hcard

private lemma isStart_iff {n : ℕ} (keep : Fin n → Bool) (u : Fin (n + 1)) :
    IsStart keep u ↔ ∀ h : 0 < u.val, keep ⟨u.val - 1, by omega⟩ = false := by
  constructor
  · intro hs hpos
    by_contra hne
    have htrue : keep ⟨u.val - 1, by omega⟩ = true := by
      cases hk : keep ⟨u.val - 1, by omega⟩ <;> simp_all
    have hsb : SameBlock keep u ⟨u.val - 1, by omega⟩ := by
      intro i hmin hmax
      have hi : i = ⟨u.val - 1, by omega⟩ := Fin.ext (by
        simp only [Nat.min_def, Nat.max_def] at hmin hmax
        dsimp only
        split_ifs at hmin hmax <;> omega)
      rw [hi, htrue]
    have hle : u.val ≤ u.val - 1 := hs ⟨u.val - 1, by omega⟩ hsb
    omega
  · intro hfalse v hsb
    by_contra hgt
    have hpos : 0 < u.val := by omega
    have htrue := hsb ⟨u.val - 1, by omega⟩
      (by simp only [Nat.min_def]; split_ifs <;> omega)
      (by simp only [Nat.max_def]; split_ifs <;> omega)
    have := hfalse hpos
    rw [this] at htrue
    cases htrue

private lemma blockData_congr_sameBlock {n : ℕ} (o keep : Fin n → Bool)
    {u v : Fin (n + 1)} (h : SameBlock keep u v) :
    blockData o keep u = blockData o keep v := by
  classical
  have hfilt :
      Finset.univ.filter (SameBlock keep u) = Finset.univ.filter (SameBlock keep v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hw => sameBlock_trans (sameBlock_symm h) hw, fun hw => sameBlock_trans h hw⟩
  unfold blockData
  simp only [hfilt]

private lemma finset_exists_min {m : ℕ} (S : Finset (Fin m)) (hne : S.Nonempty) :
    ∃ k ∈ S, ∀ x ∈ S, k.val ≤ x.val := by
  classical
  have hex : ∃ t : ℕ, ∃ ht : t < m, (⟨t, ht⟩ : Fin m) ∈ S := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x.val, x.isLt, hx⟩
  let t := Nat.find hex
  obtain ⟨ht, hmem⟩ := Nat.find_spec hex
  refine ⟨⟨t, ht⟩, hmem, ?_⟩
  intro x hx
  exact Nat.find_min' hex ⟨x.isLt, hx⟩

private lemma exists_start_sameBlock {n : ℕ} (keep : Fin n → Bool) (u : Fin (n + 1)) :
    ∃ s : Fin (n + 1), IsStart keep s ∧ SameBlock keep s u := by
  classical
  let S := Finset.univ.filter (SameBlock keep u)
  have hne : S.Nonempty := ⟨u, by simp [S, sameBlock_refl]⟩
  obtain ⟨s, hs_mem, hs_min⟩ := finset_exists_min S hne
  have hs_sb : SameBlock keep u s := (Finset.mem_filter.mp hs_mem).2
  refine ⟨s, ?_, sameBlock_symm hs_sb⟩
  intro v hvs
  have hv_mem : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, sameBlock_trans hs_sb hvs⟩
  exact hs_min v hv_mem

private lemma isStart_eq_of_sameBlock {n : ℕ} {keep : Fin n → Bool} {s₁ s₂ : Fin (n + 1)}
    (h1 : IsStart keep s₁) (h2 : IsStart keep s₂) (hsb : SameBlock keep s₁ s₂) : s₁ = s₂ := by
  have le1 := h1 s₂ hsb
  have le2 := h2 s₁ (sameBlock_symm hsb)
  exact Fin.ext (le_antisymm le1 le2)

private lemma composition_revFlip {n : ℕ} (o keep : Fin n → Bool) :
    composition (revFlip o) (keepRev keep) = composition o keep := by
  classical
  unfold composition
  let starts₁ := (List.ofFn (fun u : Fin (n + 1) => u)).filter (fun u => decide (IsStart (keepRev keep) u))
  let starts₂ := (List.ofFn (fun u : Fin (n + 1) => u)).filter (fun u => decide (IsStart keep u))
  -- Map each start s of `keep` to the start of `s.rev` in `keepRev keep`
  have hnodup₁ : starts₁.Nodup := (List.nodup_ofFn.mpr fun _ _ h => h).filter _
  have hnodup₂ : starts₂.Nodup := (List.nodup_ofFn.mpr fun _ _ h => h).filter _
  -- Build a bijection between Finset of starts₁ and Finset of starts₂
  let f : Fin (n + 1) → Fin (n + 1) := fun s₁ =>
    (exists_start_sameBlock keep s₁.rev).choose
  have hf_start : ∀ s₁, IsStart keep (f s₁) := fun s₁ =>
    (exists_start_sameBlock keep s₁.rev).choose_spec.1
  have hf_sb : ∀ s₁, SameBlock keep (f s₁) s₁.rev := fun s₁ =>
    (exists_start_sameBlock keep s₁.rev).choose_spec.2
  have hmem₁ : ∀ u, u ∈ starts₁ ↔ IsStart (keepRev keep) u := by
    intro u
    simp only [starts₁, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨u, rfl⟩, h⟩⟩
  have hmem₂ : ∀ u, u ∈ starts₂ ↔ IsStart keep u := by
    intro u
    simp only [starts₂, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨u, rfl⟩, h⟩⟩
  have hf_inj : ∀ s₁ ∈ starts₁, ∀ s₂ ∈ starts₁, f s₁ = f s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    have hsb1 : SameBlock (keepRev keep) (f s₁).rev s₁ := by
      have := (sameBlock_keepRev_iff keep (f s₁) s₁.rev).mpr (hf_sb s₁)
      simpa [Fin.rev_rev] using this
    have hsb2 : SameBlock (keepRev keep) (f s₂).rev s₂ := by
      have := (sameBlock_keepRev_iff keep (f s₂) s₂.rev).mpr (hf_sb s₂)
      simpa [Fin.rev_rev] using this
    rw [hfeq] at hsb1
    exact isStart_eq_of_sameBlock ((hmem₁ s₁).mp hs₁) ((hmem₁ s₂).mp hs₂)
      (sameBlock_trans (sameBlock_symm hsb1) hsb2)
  have hf_surj : ∀ s₂ ∈ starts₂, ∃ s₁ ∈ starts₁, f s₁ = s₂ := by
    intro s₂ hs₂
    obtain ⟨s₁, hs₁_start, hs₁_sb⟩ := exists_start_sameBlock (keepRev keep) s₂.rev
    refine ⟨s₁, (hmem₁ s₁).mpr hs₁_start, ?_⟩
    have hsb : SameBlock keep s₁.rev s₂ := by
      have h' : SameBlock (keepRev keep) s₁.rev.rev s₂.rev := by
        simpa [Fin.rev_rev] using hs₁_sb
      exact (sameBlock_keepRev_iff keep s₁.rev s₂).mp h'
    exact isStart_eq_of_sameBlock (hf_start s₁) ((hmem₂ s₂).mp hs₂)
      (sameBlock_trans (hf_sb s₁) hsb)
  have hperm_starts : (starts₁.map f).Perm starts₂ := by
    have hnd : (starts₁.map f).Nodup :=
      hnodup₁.map_on (fun a ha b hb h => hf_inj a ha b hb h)
    refine (List.perm_ext_iff_of_nodup hnd hnodup₂).mpr ?_
    intro x
    simp only [List.mem_map]
    constructor
    · rintro ⟨s₁, _, rfl⟩
      exact (hmem₂ _).mpr (hf_start s₁)
    · intro hx
      exact hf_surj x hx
  have hmap_eq :
      starts₁.map (blockData (revFlip o) (keepRev keep)) =
      (starts₁.map f).map (blockData o keep) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s₁ _
    have h1 := blockData_revFlip o keep s₁.rev
    simp only [Fin.rev_rev] at h1
    rw [h1]
    exact blockData_congr_sameBlock o keep (sameBlock_symm (hf_sb s₁))
  have hperm_data :
      (starts₁.map (blockData (revFlip o) (keepRev keep))).Perm
      (starts₂.map (blockData o keep)) := by
    rw [hmap_eq]
    exact hperm_starts.map (blockData o keep)
  have hsort := mergeSort_perm_eq hperm_data
  change ((starts₁.map (blockData (revFlip o) (keepRev keep))).mergeSort blockLe).map Prod.snd =
         ((starts₂.map (blockData o keep)).mergeSort blockLe).map Prod.snd
  exact congrArg (List.map Prod.snd) hsort

private lemma coeff_revFlip {n : ℕ} (o : Fin n → Bool) (parts : List ℕ) :
    coeff (revFlip o) parts = coeff o parts := by
  classical
  unfold coeff
  refine Fintype.sum_equiv
    { toFun := keepRev
      invFun := keepRev
      left_inv := keepRev_keepRev
      right_inv := keepRev_keepRev } _ _ ?_
  intro keep
  have hcomp : composition (revFlip o) keep = composition o (keepRev keep) := by
    have := composition_revFlip o (keepRev keep)
    simpa [keepRev_keepRev] using this
  have hcard :
      (Finset.univ.filter fun i : Fin n => keep i = true).card =
      (Finset.univ.filter fun i : Fin n => keepRev keep i = true).card := by
    refine Finset.card_bij (fun i _ => i.rev) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by simpa [keepRev, Fin.rev_rev] using hi.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.rev_injective h
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [keepRev] using hi.2⟩,
        Fin.rev_rev i⟩
  dsimp only [Equiv.coe_fn_mk]
  rw [hcomp, hcard]

/-! ## Vertex and block degree computation -/

open Classical in
private lemma card_filter_outArrow {n : ℕ} (o : Fin n → Bool) (v : Fin (n + 1)) :
    (Finset.univ.filter (Arrow o v)).card =
      (if h : v.val < n then (if o ⟨v.val, h⟩ then 1 else 0) else 0) +
      (if h : 0 < v.val then (if o ⟨v.val - 1, by omega⟩ then 0 else 1) else 0) := by
  let sR : Finset (Fin (n + 1)) :=
    if h : v.val < n then (if o ⟨v.val, h⟩ then {⟨v.val + 1, by omega⟩} else ∅) else ∅
  let sL : Finset (Fin (n + 1)) :=
    if h : 0 < v.val then (if o ⟨v.val - 1, by omega⟩ then ∅ else {⟨v.val - 1, by omega⟩}) else ∅
  have heq : Finset.univ.filter (Arrow o v) = sR ∪ sL := by
    ext w
    rw [Finset.mem_filter, Finset.mem_union]
    simp only [Finset.mem_univ, true_and, Arrow]
    constructor
    · rintro ⟨i, hi⟩
      cases ho : o i
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hi
        right
        simp only [sL]
        have hpos : 0 < v.val := by omega
        have hi_eq : i = ⟨v.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp [hpos, ← hi_eq, ho, Fin.ext_iff]
        omega
      · simp only [ho, ↓reduceIte] at hi
        left
        simp only [sR]
        have hlt : v.val < n := by omega
        have hi_eq : i = ⟨v.val, hlt⟩ := Fin.ext (by dsimp only; omega)
        simp [hlt, ← hi_eq, ho, Fin.ext_iff]
        omega
    · intro hw
      rcases hw with hw | hw
      · simp only [sR] at hw
        split_ifs at hw with hlt ho
        · simp only [Finset.mem_singleton] at hw
          refine ⟨⟨v.val, hlt⟩, ?_⟩
          simp [ho, hw]
        · simp at hw
        · simp at hw
      · simp only [sL] at hw
        split_ifs at hw with hpos ho
        · simp at hw
        · simp only [Finset.mem_singleton] at hw
          refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
          simp [ho, hw]
          omega
        · simp at hw
  have hdisj : Disjoint sR sL := by
    rw [Finset.disjoint_left]
    intro w hwR hwL
    simp only [sR] at hwR
    simp only [sL] at hwL
    split_ifs at hwR hwL <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty] at hwR hwL
    all_goals first | contradiction | (subst hwR; simp only [Fin.ext_iff] at hwL; omega)
  rw [heq, Finset.card_union_of_disjoint hdisj]
  have hR : sR.card = if h : v.val < n then (if o ⟨v.val, h⟩ then 1 else 0) else 0 := by
    simp only [sR]; split_ifs <;> simp
  have hL : sL.card = if h : 0 < v.val then (if o ⟨v.val - 1, by omega⟩ then 0 else 1) else 0 := by
    simp only [sL]; split_ifs <;> simp
  rw [hR, hL]

open Classical in
private lemma card_filter_inArrow {n : ℕ} (o : Fin n → Bool) (v : Fin (n + 1)) :
    (Finset.univ.filter (fun w => Arrow o w v)).card =
      (if h : v.val < n then (if o ⟨v.val, h⟩ then 0 else 1) else 0) +
      (if h : 0 < v.val then (if o ⟨v.val - 1, by omega⟩ then 1 else 0) else 0) := by
  let sR : Finset (Fin (n + 1)) :=
    if h : v.val < n then (if o ⟨v.val, h⟩ then ∅ else {⟨v.val + 1, by omega⟩}) else ∅
  let sL : Finset (Fin (n + 1)) :=
    if h : 0 < v.val then (if o ⟨v.val - 1, by omega⟩ then {⟨v.val - 1, by omega⟩} else ∅) else ∅
  have heq : Finset.univ.filter (fun w => Arrow o w v) = sR ∪ sL := by
    ext w
    rw [Finset.mem_filter, Finset.mem_union]
    simp only [Finset.mem_univ, true_and, Arrow]
    constructor
    · rintro ⟨i, hi⟩
      cases ho : o i
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hi
        left
        simp only [sR]
        have hlt : v.val < n := by omega
        have hi_eq : i = ⟨v.val, hlt⟩ := Fin.ext (by dsimp only; omega)
        simp [hlt, ← hi_eq, ho, Fin.ext_iff]
        omega
      · simp only [ho, ↓reduceIte] at hi
        right
        simp only [sL]
        have hpos : 0 < v.val := by omega
        have hi_eq : i = ⟨v.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp [hpos, ← hi_eq, ho, Fin.ext_iff]
        omega
    · intro hw
      rcases hw with hw | hw
      · simp only [sR] at hw
        split_ifs at hw with hlt ho
        · simp at hw
        · simp only [Finset.mem_singleton] at hw
          refine ⟨⟨v.val, hlt⟩, ?_⟩
          simp [ho, hw]
        · simp at hw
      · simp only [sL] at hw
        split_ifs at hw with hpos ho
        · simp only [Finset.mem_singleton] at hw
          refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
          simp [ho, hw]
          omega
        · simp at hw
        · simp at hw
  have hdisj : Disjoint sR sL := by
    rw [Finset.disjoint_left]
    intro w hwR hwL
    simp only [sR] at hwR
    simp only [sL] at hwL
    split_ifs at hwR hwL <;>
      simp only [Finset.mem_singleton, Finset.notMem_empty] at hwR hwL
    all_goals first | contradiction | (subst hwR; simp only [Fin.ext_iff] at hwL; omega)
  rw [heq, Finset.card_union_of_disjoint hdisj]
  have hR : sR.card = if h : v.val < n then (if o ⟨v.val, h⟩ then 0 else 1) else 0 := by
    simp only [sR]; split_ifs <;> simp
  have hL : sL.card = if h : 0 < v.val then (if o ⟨v.val - 1, by omega⟩ then 1 else 0) else 0 := by
    simp only [sL]; split_ifs <;> simp
  rw [hR, hL]

open Classical in
private lemma outCard_sub_inCard {n : ℕ} (o : Fin n → Bool) (v : Fin (n + 1)) :
    ((Finset.univ.filter (Arrow o v)).card : ℤ) -
    ((Finset.univ.filter (fun w => Arrow o w v)).card : ℤ) = outMinusIn o v := by
  rw [card_filter_outArrow, card_filter_inArrow]
  unfold outMinusIn edgeDeg
  by_cases hR : v.val < n <;> by_cases hL : 0 < v.val <;>
    simp only [hR, hL, ↓reduceDIte]
  · cases o ⟨v.val, hR⟩ <;> cases o ⟨v.val - 1, by omega⟩ <;> simp
  · cases o ⟨v.val, hR⟩ <;> simp
  · cases o ⟨v.val - 1, by omega⟩ <;> simp
  · simp

private lemma sum_Icc_outMinusIn {n : ℕ} (o : Fin n → Bool) (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin (n + 1) => a ≤ v.val ∧ v.val ≤ b), outMinusIn o v) =
      (if h : b < n then edgeDeg o ⟨b, h⟩ else 0) -
      (if h : 0 < a then edgeDeg o ⟨a - 1, by omega⟩ else 0) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    have hfilt : Finset.univ.filter (fun v : Fin (n + 1) => 0 ≤ v.val ∧ v.val ≤ 0) = {0} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]
      omega
    rw [hfilt, Finset.sum_singleton]
    simp only [outMinusIn, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero]
    rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq
      have hfilt : Finset.univ.filter (fun v : Fin (n + 1) => b + 1 ≤ v.val ∧ v.val ≤ b + 1) =
          {⟨b + 1, by omega⟩} := by
        ext v; simp [Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_singleton]
      simp [outMinusIn]
    · have hab' : a ≤ b := by omega
      have hbn' : b ≤ n := by omega
      let Sprev := Finset.univ.filter (fun v : Fin (n + 1) => a ≤ v.val ∧ v.val ≤ b)
      let vlast : Fin (n + 1) := ⟨b + 1, by omega⟩
      have hnotmem : vlast ∉ Sprev := by simp [Sprev, vlast]
      have hfilt :
          Finset.univ.filter (fun v : Fin (n + 1) => a ≤ v.val ∧ v.val ≤ b + 1) =
          insert vlast Sprev := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Sprev, vlast,
          Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_insert hnotmem, ih hab' hbn']
      have hblt : b < n := by omega
      simp only [outMinusIn, vlast, hblt, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel]
      omega

private lemma blockData_interval {n : ℕ} (o keep : Fin n → Bool) (a b : ℕ)
    (hab : a ≤ b) (hbn : b ≤ n)
    (hin : ∀ i : Fin n, a ≤ i.val → i.val < b → keep i = true)
    (hleft : ∀ h : 0 < a, keep ⟨a - 1, by omega⟩ = false)
    (hright : ∀ h : b < n, keep ⟨b, h⟩ = false) :
    blockData o keep ⟨a, by omega⟩ =
      ((if h : b < n then edgeDeg o ⟨b, h⟩ else 0) -
       (if h : 0 < a then edgeDeg o ⟨a - 1, by omega⟩ else 0),
       b - a + 1) := by
  classical
  have hfilt :
      Finset.univ.filter (SameBlock keep ⟨a, by omega⟩) =
      Finset.univ.filter (fun v : Fin (n + 1) => a ≤ v.val ∧ v.val ≤ b) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsb
      constructor
      · by_contra hlt
        have hpos : 0 < a := by omega
        have ht := hsb ⟨a - 1, by omega⟩
          (by change min a v.val ≤ a - 1; rw [Nat.min_eq_right (by omega)]; omega)
          (by change a - 1 < max a v.val; rw [Nat.max_eq_left (by omega)]; omega)
        rw [hleft hpos] at ht
        cases ht
      · by_contra hgt
        have hblt : b < n := by omega
        have ht := hsb ⟨b, hblt⟩
          (by change min a v.val ≤ b; exact le_trans (Nat.min_le_left a v.val) hab)
          (by change b < max a v.val; exact lt_of_lt_of_le (by omega) (Nat.le_max_right a v.val))
        rw [hright hblt] at ht
        cases ht
    · rintro ⟨h1, h2⟩ i hmin hmax
      have hmin' : min a v.val ≤ i.val := hmin
      have hmax' : i.val < max a v.val := hmax
      rw [Nat.min_eq_left h1] at hmin'
      rw [Nat.max_eq_right h1] at hmax'
      exact hin i hmin' (lt_of_lt_of_le hmax' h2)
  have hcard :
      (Finset.univ.filter (fun v : Fin (n + 1) => a ≤ v.val ∧ v.val ≤ b)).card = b - a + 1 := by
    have hbij :
        (Finset.univ.filter (fun v : Fin (n + 1) => a ≤ v.val ∧ v.val ≤ b)).card =
        (Finset.univ : Finset (Fin (b - a + 1))).card := by
      refine Finset.card_bij (fun (v : Fin (n + 1)) hv =>
        ⟨v.val - a, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega⟩) ?_ ?_ ?_
      · intro _ _; simp
      · intro v₁ hv₁ v₂ hv₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        simp only [Fin.ext_iff] at h
        exact Fin.ext (by omega)
      · intro x _
        refine ⟨⟨a + x.val, by omega⟩, by simp; omega, Fin.ext (by dsimp only; omega)⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  unfold blockData
  rw [hfilt]
  refine Prod.ext ?_ hcard
  dsimp only
  have hsum :
      (∑ v ∈ Finset.univ.filter (fun v : Fin (n + 1) => a ≤ v.val ∧ v.val ≤ b),
        (((Finset.univ.filter (Arrow o v)).card : ℤ) -
         ((Finset.univ.filter (fun w => Arrow o w v)).card : ℤ))) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin (n + 1) => a ≤ v.val ∧ v.val ≤ b),
        outMinusIn o v := by
    apply Finset.sum_congr rfl
    intro v _
    exact outCard_sub_inCard o v
  rw [hsum, sum_Icc_outMinusIn o a b hab hbn]

/-! ## Composition length, sum, and no-cancellation extraction -/

private lemma composition_length_add_kept {n : ℕ} (o keep : Fin n → Bool) :
    (composition o keep).length + (Finset.univ.filter (fun i : Fin n => keep i = true)).card =
      n + 1 := by
  classical
  unfold composition
  simp only [List.length_map, List.length_mergeSort]
  have hnodup :
      ((List.ofFn (fun u : Fin (n + 1) => u)).filter (fun u => decide (IsStart keep u))).Nodup :=
    (List.nodup_ofFn.mpr fun _ _ h => h).filter _
  have hlen_card :
      ((List.ofFn (fun u : Fin (n + 1) => u)).filter (fun u => decide (IsStart keep u))).length =
      (Finset.univ.filter (IsStart keep)).card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext u
    simp only [List.mem_toFinset, List.mem_filter, List.mem_ofFn, decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨u, rfl⟩, h⟩⟩
  rw [hlen_card]
  have hstarts_card :
      (Finset.univ.filter (IsStart keep)).card =
      1 + (Finset.univ.filter (fun i : Fin n => keep i = false)).card := by
    have hsplit :
        Finset.univ.filter (IsStart keep) =
        insert (0 : Fin (n + 1))
          ((Finset.univ.filter (fun i : Fin n => keep i = false)).image
            (fun i => ⟨i.val + 1, by omega⟩)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image, isStart_iff]
      constructor
      · intro h
        by_cases hu : u.val = 0
        · left; exact Fin.ext hu
        · right
          have hpos : 0 < u.val := by omega
          exact ⟨⟨u.val - 1, by omega⟩, h hpos, Fin.ext (by dsimp; omega)⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · intro hpos; simp at hpos
        · intro _
          simpa using hi
    have h0 : (0 : Fin (n + 1)) ∉
        (Finset.univ.filter (fun i : Fin n => keep i = false)).image
          (fun i => ⟨i.val + 1, by omega⟩) := by
      simp [Fin.ext_iff]
    rw [hsplit, Finset.card_insert_of_notMem h0, Finset.card_image_of_injective]
    · omega
    · intro i₁ i₂ h
      exact Fin.ext (by simpa [Fin.ext_iff] using h)
  rw [hstarts_card]
  have hpart :
      (Finset.univ.filter (fun i : Fin n => keep i = false)).card +
      (Finset.univ.filter (fun i : Fin n => keep i = true)).card = n := by
    have hunion :
        Finset.univ.filter (fun i : Fin n => keep i = false) ∪
        Finset.univ.filter (fun i : Fin n => keep i = true) = Finset.univ := by
      ext i; cases keep i <;> simp
    have hdisj :
        Disjoint (Finset.univ.filter (fun i : Fin n => keep i = false))
                 (Finset.univ.filter (fun i : Fin n => keep i = true)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      cases h2.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

private lemma composition_allTrue {n : ℕ} (o : Fin n → Bool) :
    composition o (fun _ => true) = [n + 1] := by
  classical
  unfold composition
  have hstarts :
      (List.ofFn (fun u : Fin (n + 1) => u)).filter (fun u => decide (IsStart (fun _ => true) u)) =
      [0] := by
    have hmem : ∀ u : Fin (n + 1), IsStart (fun _ => true) u ↔ u = 0 := by
      intro u
      rw [isStart_iff]
      constructor
      · intro h
        by_contra hne
        have hpos : 0 < u.val := Nat.pos_of_ne_zero (fun hz => hne (Fin.ext hz))
        have := h hpos
        cases this
      · rintro rfl hpos; simp at hpos
    have hnd :
        ((List.ofFn (fun u : Fin (n + 1) => u)).filter
          (fun u => decide (IsStart (fun _ => true) u))).Nodup :=
      (List.nodup_ofFn.mpr fun _ _ h => h).filter _
    have hperm :
        ((List.ofFn (fun u : Fin (n + 1) => u)).filter
          (fun u => decide (IsStart (fun _ => true) u))).Perm [0] := by
      refine (List.perm_ext_iff_of_nodup hnd (by simp)).mpr ?_
      intro u
      simp [List.mem_ofFn, hmem]
    exact List.perm_singleton.mp hperm
  have hbd : blockData o (fun _ => true) 0 = (0, n + 1) := by
    have h := blockData_interval o (fun _ => true) 0 n (Nat.zero_le n) le_rfl
      (fun _ _ _ => rfl) (fun h => by omega) (fun h => by omega)
    simpa using h
  rw [hstarts]
  simp [hbd]

private lemma coeff_singleton {n : ℕ} (o : Fin n → Bool) :
    coeff o [n + 1] = (-1 : ℤ) ^ n := by
  classical
  unfold coeff
  have hkeep : ∀ keep : Fin n → Bool, composition o keep = [n + 1] ↔ keep = fun _ => true := by
    intro keep
    constructor
    · intro hcomp
      have hlen := composition_length_add_kept o keep
      rw [hcomp] at hlen
      simp only [List.length_singleton] at hlen
      have hcard : (Finset.univ.filter (fun i : Fin n => keep i = true)).card = n := by omega
      have hall : Finset.univ.filter (fun i : Fin n => keep i = true) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hcard, Fintype.card_fin]
      funext i
      have : i ∈ Finset.univ.filter (fun i : Fin n => keep i = true) := by rw [hall]; simp
      exact (Finset.mem_filter.mp this).2
    · rintro rfl
      exact composition_allTrue o
  have hsum :
      (∑ keep : Fin n → Bool,
        if composition o keep = [n + 1] then
          (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => keep i = true)).card
        else 0) =
      (-1 : ℤ) ^ (Finset.univ.filter (fun _ : Fin n => true = true)).card := by
    rw [Finset.sum_eq_single (fun _ => true)]
    · simp [composition_allTrue]
    · intro keep _ hne
      simp [hkeep, hne]
    · simp
  rw [hsum]
  simp

private lemma coeff_eq_signed_countComp {n : ℕ} (o : Fin n → Bool) (parts : List ℕ) :
    coeff o parts = (-1 : ℤ) ^ (n + 1 - parts.length) * (countComp o parts : ℤ) := by
  classical
  unfold coeff countComp
  have h1 :
      (∑ keep : Fin n → Bool,
        if composition o keep = parts then
          (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => keep i = true)).card
        else 0) =
      ∑ keep ∈ Finset.univ.filter (fun keep : Fin n → Bool => composition o keep = parts),
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => keep i = true)).card := by
    rw [Finset.sum_filter]
  rw [h1]
  have h2 :
      (∑ keep ∈ Finset.univ.filter (fun keep : Fin n → Bool => composition o keep = parts),
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin n => keep i = true)).card) =
      ∑ _keep ∈ Finset.univ.filter (fun keep : Fin n → Bool => composition o keep = parts),
        (-1 : ℤ) ^ (n + 1 - parts.length) := by
    apply Finset.sum_congr rfl
    intro keep hkeep
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkeep
    have hlen := composition_length_add_kept o keep
    rw [hkeep] at hlen
    have hk : (Finset.univ.filter (fun i : Fin n => keep i = true)).card = n + 1 - parts.length := by
      omega
    rw [hk]
  rw [h2, Finset.sum_const, Int.nsmul_eq_mul, Int.mul_comm]

private lemma neg_one_pow_ne_zero (k : ℕ) : (-1 : ℤ) ^ k ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · omega

private lemma countComp_eq_of_coeff_eq {n : ℕ} {left right : Fin n → Bool}
    (h : ∀ parts, coeff left parts = coeff right parts) (parts : List ℕ) :
    countComp left parts = countComp right parts := by
  have heq := h parts
  rw [coeff_eq_signed_countComp, coeff_eq_signed_countComp] at heq
  have hne : (-1 : ℤ) ^ (n + 1 - parts.length) ≠ 0 := neg_one_pow_ne_zero _
  have hcast : (countComp left parts : ℤ) = (countComp right parts : ℤ) :=
    Int.eq_of_mul_eq_mul_left hne heq
  exact Int.ofNat.inj hcast

private lemma length_eq_of_coeff_eq {n m : ℕ} {left : Fin n → Bool} {right : Fin m → Bool}
    (h : ∀ parts, coeff left parts = coeff right parts) : n = m := by
  by_contra hne
  have h1 := h [n + 1]
  rw [coeff_singleton left] at h1
  have hpos : coeff right [n + 1] ≠ 0 := by rw [← h1]; exact neg_one_pow_ne_zero _
  -- Show any composition of `right` sums to `m + 1`
  have hzero : coeff right [n + 1] = 0 := by
    classical
    unfold coeff
    apply Finset.sum_eq_zero
    intro keep _
    split_ifs with hcomp
    · exfalso
      -- Sum of block sizes equals m + 1
      have hsum_eq : (composition right keep).sum = m + 1 := by
        unfold composition
        have hperm := List.mergeSort_perm
          (((List.ofFn (fun u : Fin (m + 1) => u)).filter
            (fun u => decide (IsStart keep u))).map (blockData right keep))
          (fun a b => decide (b.1 < a.1 ∨ (a.1 = b.1 ∧ b.2 ≤ a.2)))
        rw [(hperm.map Prod.snd).sum_eq, List.map_map]
        have hnd :
            ((List.ofFn (fun u : Fin (m + 1) => u)).filter
              (fun u => decide (IsStart keep u))).Nodup :=
          (List.nodup_ofFn.mpr fun _ _ h => h).filter _
        rw [← List.sum_toFinset _ hnd]
        have hsum_cards :
            ∑ s ∈ ((List.ofFn (fun u : Fin (m + 1) => u)).filter
              (fun u => decide (IsStart keep u))).toFinset,
              (Finset.univ.filter (SameBlock keep s)).card =
            (Finset.univ : Finset (Fin (m + 1))).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext v
            simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_filter, List.mem_ofFn,
              decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            obtain ⟨s, hs, hsb⟩ := exists_start_sameBlock keep v
            exact ⟨s, ⟨⟨s, rfl⟩, hs⟩, hsb⟩
          · intro s₁ hs₁ s₂ hs₂ hne_s
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_ofFn,
              decide_eq_true_eq] at hs₁ hs₂
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
            exact hne_s (isStart_eq_of_sameBlock hs₁.2 hs₂.2
              (sameBlock_trans hv1 (sameBlock_symm hv2)))
        have hcongr :
            ∑ s ∈ ((List.ofFn (fun u : Fin (m + 1) => u)).filter
              (fun u => decide (IsStart keep u))).toFinset,
              (Prod.snd ∘ blockData right keep) s =
            ∑ s ∈ ((List.ofFn (fun u : Fin (m + 1) => u)).filter
              (fun u => decide (IsStart keep u))).toFinset,
              (Finset.univ.filter (SameBlock keep s)).card := by
          apply Finset.sum_congr rfl
          intro s _
          dsimp only [Function.comp_apply, blockData]
        rw [hcongr, hsum_cards, Finset.card_univ, Fintype.card_fin]
      rw [hcomp] at hsum_eq
      simp at hsum_eq
      omega
    · rfl
  exact hpos hzero

/-! ## Exact formulas for `keepCut1` and `keepCut2` -/

private lemma mergeSort_pair (a b : ℤ × ℕ) :
    [a, b].mergeSort blockLe = if blockLe a b then [a, b] else [b, a] := by
  by_cases h : blockLe a b = true
  · rw [if_pos h]
    have hs : ([a, b] : List (ℤ × ℕ)).Pairwise (fun x y => blockLe x y = true) := by simp [h]
    have hsr : ([a, b].mergeSort blockLe).Pairwise (fun x y => blockLe x y = true) :=
      List.pairwise_mergeSort blockLe_trans blockLe_total [a, b]
    exact (List.mergeSort_perm [a, b] blockLe).eq_of_pairwise
      (fun x y _ _ h1 h2 => blockLe_antisymm x y h1 h2) hsr hs
  · rw [if_neg h]
    have hba : blockLe b a = true := by
      have ht := blockLe_total a b
      simp [h] at ht
      exact ht
    have hs : ([b, a] : List (ℤ × ℕ)).Pairwise (fun x y => blockLe x y = true) := by simp [hba]
    have hsr : ([a, b].mergeSort blockLe).Pairwise (fun x y => blockLe x y = true) :=
      List.pairwise_mergeSort blockLe_trans blockLe_total [a, b]
    have hp : ([a, b].mergeSort blockLe).Perm [b, a] :=
      (List.mergeSort_perm [a, b] blockLe).trans (List.Perm.swap b a [])
    exact hp.eq_of_pairwise (fun x y _ _ h1 h2 => blockLe_antisymm x y h1 h2) hsr hs

private lemma mergeSort_triple_eq {l : List (ℤ × ℕ)} {a b c : ℤ × ℕ}
    (hp : l.Perm [a, b, c]) (h1 : blockLe a b = true) (h2 : blockLe b c = true) :
    l.mergeSort blockLe = [a, b, c] := by
  have hs : ([a, b, c] : List (ℤ × ℕ)).Pairwise (fun x y => blockLe x y = true) := by
    simp [h1, h2, blockLe_trans a b c h1 h2]
  have hsr : (l.mergeSort blockLe).Pairwise (fun x y => blockLe x y = true) :=
    List.pairwise_mergeSort blockLe_trans blockLe_total l
  have hp' : (l.mergeSort blockLe).Perm [a, b, c] :=
    (List.mergeSort_perm l blockLe).trans hp
  exact hp'.eq_of_pairwise (fun x y _ _ hx hy => blockLe_antisymm x y hx hy) hsr hs

private lemma composition_keepCut1 {n : ℕ} (o : Fin n → Bool) (i : Fin n) :
    composition o (keepCut1 i) = comp2 o i := by
  classical
  unfold composition
  let s0 : Fin (n + 1) := 0
  let s1 : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  have hstarts_perm :
      ((List.ofFn (fun u : Fin (n + 1) => u)).filter
        (fun u => decide (IsStart (keepCut1 i) u))).Perm [s0, s1] := by
    have hnd1 : ((List.ofFn (fun u : Fin (n + 1) => u)).filter
        (fun u => decide (IsStart (keepCut1 i) u))).Nodup :=
      (List.nodup_ofFn.mpr fun _ _ h => h).filter _
    have hnd2 : ([s0, s1] : List (Fin (n + 1))).Nodup := by
      simp [s0, s1, Fin.ext_iff]
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
    intro u
    simp only [List.mem_filter, List.mem_ofFn, decide_eq_true_eq, isStart_iff, keepCut1,
      decide_eq_false_iff_not, ne_eq, not_not, List.mem_cons, List.not_mem_nil, or_false,
      s0, s1, Fin.ext_iff]
    constructor
    · rintro ⟨_, h⟩
      by_cases hu : u.val = 0
      · left; exact hu
      · right
        have hpos : 0 < u.val := by omega
        have := h hpos
        omega
    · intro hu
      refine ⟨⟨u, rfl⟩, fun hpos => ?_⟩
      rcases hu with hu | hu
      · change u.val = 0 at hu; omega
      · omega
  have hbd0 : blockData o (keepCut1 i) s0 = (edgeDeg o i, i.val + 1) := by
    have h := blockData_interval o (keepCut1 i) 0 i.val (Nat.zero_le _) (le_of_lt i.isLt)
      (fun k hk1 hk2 => by simp [keepCut1, Fin.ext_iff]; omega)
      (fun h => by omega)
      (fun h => by simp [keepCut1])
    simpa [s0, i.isLt] using h
  have hbd1 : blockData o (keepCut1 i) s1 = (-edgeDeg o i, n - i.val) := by
    have h := blockData_interval o (keepCut1 i) (i.val + 1) n (by omega) le_rfl
      (fun k hk1 hk2 => by simp [keepCut1, Fin.ext_iff]; omega)
      (fun _ => by simp [keepCut1])
      (fun h => by omega)
    simpa [s1, show n - (i.val + 1) + 1 = n - i.val by omega] using h
  have hperm_data :
      (((List.ofFn (fun u : Fin (n + 1) => u)).filter
        (fun u => decide (IsStart (keepCut1 i) u))).map (blockData o (keepCut1 i))).Perm
      [(edgeDeg o i, i.val + 1), (-edgeDeg o i, n - i.val)] := by
    simpa [hbd0, hbd1] using hstarts_perm.map (blockData o (keepCut1 i))
  change ((((List.ofFn (fun u : Fin (n + 1) => u)).filter
    (fun u => decide (IsStart (keepCut1 i) u))).map (blockData o (keepCut1 i))).mergeSort
    blockLe).map Prod.snd = comp2 o i
  rw [mergeSort_perm_eq hperm_data, mergeSort_pair]
  cases ho : o i <;> simp [edgeDeg, ho, blockLe, comp2]

private lemma composition_keepCut2 {n : ℕ} (o : Fin n → Bool) {i j : Fin n} (hij : i < j) :
    composition o (keepCut2 i j) = comp3 o i j := by
  classical
  unfold composition
  let s0 : Fin (n + 1) := 0
  let s1 : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  let s2 : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  have hijv : i.val < j.val := hij
  have hstarts_perm :
      ((List.ofFn (fun u : Fin (n + 1) => u)).filter
        (fun u => decide (IsStart (keepCut2 i j) u))).Perm [s0, s1, s2] := by
    have hnd1 : ((List.ofFn (fun u : Fin (n + 1) => u)).filter
        (fun u => decide (IsStart (keepCut2 i j) u))).Nodup :=
      (List.nodup_ofFn.mpr fun _ _ h => h).filter _
    have hnd2 : ([s0, s1, s2] : List (Fin (n + 1))).Nodup := by
      simp [s0, s1, s2, Fin.ext_iff]; omega
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr ?_
    intro u
    simp only [List.mem_filter, List.mem_ofFn, decide_eq_true_eq, isStart_iff, keepCut2,
      decide_eq_false_iff_not, not_and_or, not_not, List.mem_cons, List.not_mem_nil, or_false,
      s0, s1, s2, Fin.ext_iff]
    constructor
    · rintro ⟨_, h⟩
      by_cases hu : u.val = 0
      · left; exact hu
      · rcases h (by omega) with h1 | h2
        · right; left; omega
        · right; right; omega
    · intro hu
      refine ⟨⟨u, rfl⟩, fun hpos => ?_⟩
      rcases hu with hu | hu | hu
      · change u.val = 0 at hu; omega
      · left; omega
      · right; omega
  have hbd0 : blockData o (keepCut2 i j) s0 = (edgeDeg o i, i.val + 1) := by
    have h := blockData_interval o (keepCut2 i j) 0 i.val (Nat.zero_le _) (le_of_lt i.isLt)
      (fun k hk1 hk2 => by simp [keepCut2, Fin.ext_iff]; omega)
      (fun h => by omega)
      (fun _ => by simp [keepCut2])
    simpa [s0, i.isLt] using h
  have hbd1 : blockData o (keepCut2 i j) s1 = (edgeDeg o j - edgeDeg o i, j.val - i.val) := by
    have h := blockData_interval o (keepCut2 i j) (i.val + 1) j.val (by omega) (le_of_lt j.isLt)
      (fun k hk1 hk2 => by simp [keepCut2, Fin.ext_iff]; omega)
      (fun _ => by simp [keepCut2, Fin.ext_iff])
      (fun _ => by simp [keepCut2])
    simpa [s1, j.isLt, show j.val - (i.val + 1) + 1 = j.val - i.val by omega] using h
  have hbd2 : blockData o (keepCut2 i j) s2 = (-edgeDeg o j, n - j.val) := by
    have h := blockData_interval o (keepCut2 i j) (j.val + 1) n (by omega) le_rfl
      (fun k hk1 hk2 => by simp [keepCut2, Fin.ext_iff]; omega)
      (fun _ => by simp [keepCut2, Fin.ext_iff])
      (fun h => by omega)
    simpa [s2, show n - (j.val + 1) + 1 = n - j.val by omega] using h
  have hperm_data :
      (((List.ofFn (fun u : Fin (n + 1) => u)).filter
        (fun u => decide (IsStart (keepCut2 i j) u))).map (blockData o (keepCut2 i j))).Perm
      [(edgeDeg o i, i.val + 1), (edgeDeg o j - edgeDeg o i, j.val - i.val),
       (-edgeDeg o j, n - j.val)] := by
    simpa [hbd0, hbd1, hbd2] using hstarts_perm.map (blockData o (keepCut2 i j))
  change ((((List.ofFn (fun u : Fin (n + 1) => u)).filter
    (fun u => decide (IsStart (keepCut2 i j) u))).map (blockData o (keepCut2 i j))).mergeSort
    blockLe).map Prod.snd = comp3 o i j
  cases hi : o i <;> cases hj : o j
  · -- (false, false): (-1, a), (0, b), (1, c) -> [c, b, a]
    have hp : [(edgeDeg o i, i.val + 1), (edgeDeg o j - edgeDeg o i, j.val - i.val),
        (-edgeDeg o j, n - j.val)].Perm
        [(-edgeDeg o j, n - j.val), (edgeDeg o j - edgeDeg o i, j.val - i.val),
         (edgeDeg o i, i.val + 1)] := by
      refine (List.Perm.cons _ (List.Perm.swap _ _ _)).trans ?_
      refine (List.Perm.swap _ _ _).trans ?_
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
    have h := mergeSort_triple_eq
      (hperm_data.trans hp)
      (by simp [edgeDeg, hi, hj, blockLe])
      (by simp [edgeDeg, hi, hj, blockLe])
    rw [h]; simp [comp3, hi, hj]
  · -- (false, true): (-1, a), (2, b), (-1, c) -> [b, max a c, min a c]
    by_cases hac : n - j.val ≤ i.val + 1
    · have hp : [(edgeDeg o i, i.val + 1), (edgeDeg o j - edgeDeg o i, j.val - i.val),
          (-edgeDeg o j, n - j.val)].Perm
          [(edgeDeg o j - edgeDeg o i, j.val - i.val), (edgeDeg o i, i.val + 1),
           (-edgeDeg o j, n - j.val)] := List.Perm.swap _ _ _
      rw [mergeSort_triple_eq (hperm_data.trans hp)
        (by simp [edgeDeg, hi, hj, blockLe])
        (by simp [edgeDeg, hi, hj, blockLe, hac])]
      simp [comp3, hi, hj, max_eq_left hac, min_eq_right hac]
    · have hca : i.val + 1 ≤ n - j.val := by omega
      have hp : [(edgeDeg o i, i.val + 1), (edgeDeg o j - edgeDeg o i, j.val - i.val),
          (-edgeDeg o j, n - j.val)].Perm
          [(edgeDeg o j - edgeDeg o i, j.val - i.val), (-edgeDeg o j, n - j.val),
           (edgeDeg o i, i.val + 1)] :=
        (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      rw [mergeSort_triple_eq (hperm_data.trans hp)
        (by simp [edgeDeg, hi, hj, blockLe])
        (by simp [edgeDeg, hi, hj, blockLe, hca])]
      simp [comp3, hi, hj, max_eq_right hca, min_eq_left hca]
  · -- (true, false): (1, a), (-2, b), (1, c) -> [max a c, min a c, b]
    by_cases hac : n - j.val ≤ i.val + 1
    · have hp : [(edgeDeg o i, i.val + 1), (edgeDeg o j - edgeDeg o i, j.val - i.val),
          (-edgeDeg o j, n - j.val)].Perm
          [(edgeDeg o i, i.val + 1), (-edgeDeg o j, n - j.val),
           (edgeDeg o j - edgeDeg o i, j.val - i.val)] :=
        List.Perm.cons _ (List.Perm.swap _ _ _)
      rw [mergeSort_triple_eq (hperm_data.trans hp)
        (by simp [edgeDeg, hi, hj, blockLe, hac])
        (by simp [edgeDeg, hi, hj, blockLe])]
      simp [comp3, hi, hj, max_eq_left hac, min_eq_right hac]
    · have hca : i.val + 1 ≤ n - j.val := by omega
      have hp : [(edgeDeg o i, i.val + 1), (edgeDeg o j - edgeDeg o i, j.val - i.val),
          (-edgeDeg o j, n - j.val)].Perm
          [(-edgeDeg o j, n - j.val), (edgeDeg o i, i.val + 1),
           (edgeDeg o j - edgeDeg o i, j.val - i.val)] :=
        (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      rw [mergeSort_triple_eq (hperm_data.trans hp)
        (by simp [edgeDeg, hi, hj, blockLe, hca])
        (by simp [edgeDeg, hi, hj, blockLe])]
      simp [comp3, hi, hj, max_eq_right hca, min_eq_left hca]
  · -- (true, true): (1, a), (0, b), (-1, c) -> [a, b, c]
    rw [mergeSort_triple_eq hperm_data
      (by simp [edgeDeg, hi, hj, blockLe])
      (by simp [edgeDeg, hi, hj, blockLe])]
    simp [comp3, hi, hj]

private lemma count2_eq_countComp {n : ℕ} (o : Fin n → Bool) (a b : ℕ) :
    count2 o [a, b] = countComp o [a, b] := by
  classical
  unfold count2 countComp
  refine Finset.card_bij (fun i _ => keepCut1 i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [composition_keepCut1, hi]
  · intro i₁ _ i₂ _ h
    by_contra hne
    have := congrFun h i₁
    simp [keepCut1, hne] at this
  · intro keep hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hlen := composition_length_add_kept o keep
    rw [hk] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    have hfc : (Finset.univ.filter (fun i : Fin n => keep i = false)).card = 1 := by
      have hpart :
          (Finset.univ.filter (fun i : Fin n => keep i = false)).card +
          (Finset.univ.filter (fun i : Fin n => keep i = true)).card = n := by
        have hunion :
            Finset.univ.filter (fun i : Fin n => keep i = false) ∪
            Finset.univ.filter (fun i : Fin n => keep i = true) = Finset.univ := by
          ext i; cases keep i <;> simp
        have hdisj :
            Disjoint (Finset.univ.filter (fun i : Fin n => keep i = false))
                     (Finset.univ.filter (fun i : Fin n => keep i = true)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hfc
    have hkeep_eq : keep = keepCut1 i := by
      funext k
      have hkmem : k ∈ Finset.univ.filter (fun j : Fin n => keep j = false) ↔ k = i := by
        rw [hi]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
      cases hv : keep k <;> simp_all [keepCut1]
    refine ⟨i, ?_, hkeep_eq.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hkeep_eq, composition_keepCut1] at hk
    exact hk

private lemma count3_eq_countComp {n : ℕ} (o : Fin n → Bool) (a b c : ℕ) :
    count3 o [a, b, c] = countComp o [a, b, c] := by
  classical
  unfold count3 countComp
  refine Finset.card_bij (fun (p : Fin n × Fin n) _ => keepCut2 p.1 p.2) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [composition_keepCut2 o hp.1, hp.2]
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hi1 : i₁ = i₂ ∨ i₁ = j₂ := by
      have := congrFun heq i₁; simp [keepCut2] at this; exact or_iff_not_imp_left.mpr this
    have hj1 : j₁ = i₂ ∨ j₁ = j₂ := by
      have := congrFun heq j₁; simp [keepCut2] at this; exact or_iff_not_imp_left.mpr this
    rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl
    · exact absurd h₁.1 (lt_irrefl _)
    · rfl
    · exact absurd (lt_trans h₁.1 h₂.1) (lt_irrefl _)
    · exact absurd h₁.1 (lt_irrefl _)
  · intro keep hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hlen := composition_length_add_kept o keep
    rw [hk] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    have hfc : (Finset.univ.filter (fun i : Fin n => keep i = false)).card = 2 := by
      have hpart :
          (Finset.univ.filter (fun i : Fin n => keep i = false)).card +
          (Finset.univ.filter (fun i : Fin n => keep i = true)).card = n := by
        have hunion :
            Finset.univ.filter (fun i : Fin n => keep i = false) ∪
            Finset.univ.filter (fun i : Fin n => keep i = true) = Finset.univ := by
          ext i; cases keep i <;> simp
        have hdisj :
            Disjoint (Finset.univ.filter (fun i : Fin n => keep i = false))
                     (Finset.univ.filter (fun i : Fin n => keep i = true)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hfc
    have hord : ∃ i j : Fin n, i < j ∧
        Finset.univ.filter (fun k : Fin n => keep k = false) = {i, j} := by
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, y, h, hset⟩
      · exact ⟨y, x, h, by rw [hset, Finset.pair_comm]⟩
    obtain ⟨i, j, hij, hijset⟩ := hord
    have hkeep_eq : keep = keepCut2 i j := by
      funext k
      have hkmem : k ∈ Finset.univ.filter (fun r : Fin n => keep r = false) ↔ (k = i ∨ k = j) := by
        rw [hijset]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
      cases hv : keep k
      · rcases hkmem.mp hv with rfl | rfl <;> simp [keepCut2]
      · have hnot : ¬ (k = i ∨ k = j) := fun hc => by
          have := hkmem.mpr hc; rw [hv] at this; cases this
        simp only [not_or] at hnot
        simp [keepCut2, hnot.1, hnot.2]
    refine ⟨(i, j), ?_, hkeep_eq.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hkeep_eq, composition_keepCut2 o hij] at hk
    exact ⟨hij, hk⟩

/-! ## Step 1: Symmetry classification from length-2 coefficients -/

private lemma count2_pair_formula {n : ℕ} (o : Fin n → Bool) {i : Fin n} (hne : i ≠ i.rev) :
    count2 o [i.val + 1, n - i.val] =
      (if o i then 1 else 0) + (if o i.rev then 0 else 1) := by
  classical
  unfold count2
  have heq :
      Finset.univ.filter (fun k : Fin n => comp2 o k = [i.val + 1, n - i.val]) =
      (if o i then {i} else ∅) ∪ (if o i.rev then ∅ else {i.rev}) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hk
      cases ho : o k
      · simp only [comp2, ho, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true] at hk
        right
        have hk_eq : k = i.rev := Fin.ext (by simp [Fin.val_rev]; omega)
        subst hk_eq
        simp [ho]
      · simp only [comp2, ho, ↓reduceIte, List.cons.injEq, and_true] at hk
        left
        have hk_eq : k = i := Fin.ext (by omega)
        subst hk_eq
        simp [ho]
    · intro hk
      rcases hk with hk | hk
      · split_ifs at hk with ho
        · simp only [Finset.mem_singleton] at hk
          subst hk; simp [comp2, ho]
        · simp at hk
      · split_ifs at hk with ho
        · simp at hk
        · simp only [Finset.mem_singleton] at hk
          subst hk
          simp only [comp2, ho, Bool.false_eq_true, ↓reduceIte, Fin.val_rev]
          have := i.isLt
          exact congrArg₂ List.cons (by omega) (congrArg₂ List.cons (by omega) rfl)
  have hdisj :
      Disjoint (if o i then ({i} : Finset (Fin n)) else ∅)
               (if o i.rev then ∅ else {i.rev}) := by
    split_ifs <;> simp [hne]
  rw [heq, Finset.card_union_of_disjoint hdisj]
  split_ifs <;> simp

private lemma sym_and_anti_of_count2 {n : ℕ} {left right : Fin n → Bool}
    (hc2 : ∀ a b, count2 left [a, b] = count2 right [a, b]) :
    (∀ i : Fin n, (left i = left i.rev) ↔ (right i = right i.rev)) ∧
    (∀ i : Fin n, left i ≠ left i.rev → left i = right i) := by
  have hpair : ∀ i : Fin n, i ≠ i.rev →
      (if left i then 1 else 0) + (if left i.rev then 0 else 1) =
      (if right i then 1 else 0) + (if right i.rev then 0 else 1) := by
    intro i hne
    rw [← count2_pair_formula left hne, ← count2_pair_formula right hne]
    exact hc2 (i.val + 1) (n - i.val)
  constructor
  · intro i
    by_cases hne : i = i.rev
    · simp [← hne]
    · have hp := hpair i hne
      cases hl1 : left i <;> cases hl2 : left i.rev <;>
        cases hr1 : right i <;> cases hr2 : right i.rev <;> simp_all
  · intro i hne_val
    have hne : i ≠ i.rev := fun heq => hne_val (congrArg left heq)
    have hp := hpair i hne
    cases hl1 : left i <;> cases hl2 : left i.rev <;>
      cases hr1 : right i <;> cases hr2 : right i.rev <;> simp_all

/-! ## Step 2: Reconstructing symmetric edges from length-3 coefficients -/

private lemma eq_or_revFlip_of_coeff_eq {n : ℕ} {left right : Fin n → Bool}
    (hcoeff : ∀ parts, coeff left parts = coeff right parts) :
    left = right ∨ left = revFlip right := by
  have hc2 : ∀ a b, count2 left [a, b] = count2 right [a, b] := by
    intro a b
    rw [count2_eq_countComp, count2_eq_countComp]
    exact countComp_eq_of_coeff_eq hcoeff [a, b]
  obtain ⟨hSym, hAnti⟩ := sym_and_anti_of_count2 hc2
  classical
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => left i = left i.rev)
  by_cases hT : T.Nonempty
  · obtain ⟨k₀, hk₀_mem, hk₀_min⟩ := finset_exists_min T hT
    have hk₀_L : left k₀ = left k₀.rev := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_R : right k₀ = right k₀.rev := (hSym k₀).mp hk₀_L
    have hk₀_rev_mem : k₀.rev ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
      exact hk₀_L.symm
    have hk₀_le_rev : k₀.val ≤ k₀.rev.val := hk₀_min k₀.rev hk₀_rev_mem
    -- Normalize both paths so edge k₀ is `true`.
    let L : Fin n → Bool := if left k₀ then left else revFlip left
    let R : Fin n → Bool := if right k₀ then right else revFlip right
    have hcoeffL : ∀ parts, coeff L parts = coeff left parts := by
      intro parts; dsimp only [L]; split_ifs
      · rfl
      · exact coeff_revFlip left parts
    have hcoeffR : ∀ parts, coeff R parts = coeff right parts := by
      intro parts; dsimp only [R]; split_ifs
      · rfl
      · exact coeff_revFlip right parts
    have hc3_LR : ∀ a b c, count3 L [a, b, c] = count3 R [a, b, c] := by
      intro a b c
      rw [count3_eq_countComp, count3_eq_countComp]
      exact countComp_eq_of_coeff_eq (fun parts => by rw [hcoeffL, hcoeffR, hcoeff]) [a, b, c]
    have hL_k0 : L k₀ = true := by
      dsimp only [L]; cases h : left k₀ <;> simp [revFlip, ← hk₀_L, h]
    have hL_rk0 : L k₀.rev = true := by
      dsimp only [L]; cases h : left k₀ <;> simp [revFlip, Fin.rev_rev, ← hk₀_L, h]
    have hR_k0 : R k₀ = true := by
      dsimp only [R]; cases h : right k₀ <;> simp [revFlip, ← hk₀_R, h]
    have hR_rk0 : R k₀.rev = true := by
      dsimp only [R]; cases h : right k₀ <;> simp [revFlip, Fin.rev_rev, ← hk₀_R, h]
    have hrevFlip_anti : ∀ (o : Fin n → Bool) (i : Fin n), o i ≠ o i.rev → revFlip o i = o i := by
      intro o i hne
      simp only [revFlip]
      cases h1 : o i <;> cases h2 : o i.rev <;> simp_all
    have hL_anti : ∀ i : Fin n, left i ≠ left i.rev → L i = left i := by
      intro i hne
      dsimp only [L]
      split_ifs
      · rfl
      · exact hrevFlip_anti left i hne
    have hR_anti : ∀ i : Fin n, right i ≠ right i.rev → R i = right i := by
      intro i hne
      dsimp only [R]
      split_ifs
      · rfl
      · exact hrevFlip_anti right i hne
    have hLR_outer : ∀ i : Fin n, (i.val ≤ k₀.val ∨ k₀.rev.val ≤ i.val) → L i = R i := by
      intro i hi
      rcases hi with hle | hge
      · by_cases heq : i = k₀
        · subst heq; rw [hL_k0, hR_k0]
        · have hlt : i < k₀ := lt_of_le_of_ne hle heq
          have hnotT : i ∉ T := fun hm => not_le_of_gt hlt (hk₀_min i hm)
          have hneL : left i ≠ left i.rev := by simpa [T] using hnotT
          have hneR : right i ≠ right i.rev := fun hr => hneL ((hSym i).mpr hr)
          rw [hL_anti i hneL, hR_anti i hneR, hAnti i hneL]
      · by_cases heq : i = k₀.rev
        · subst heq; rw [hL_rk0, hR_rk0]
        · have hlt : i.rev < k₀ := by
            have : k₀.rev.val < i.val := lt_of_le_of_ne hge (fun h => heq (Fin.ext h.symm))
            change i.rev.val < k₀.val
            simp only [Fin.val_rev] at this ⊢; omega
          have hnotT : i.rev ∉ T := fun hm => not_le_of_gt hlt (hk₀_min i.rev hm)
          have hneL : left i ≠ left i.rev := by
            intro h; apply hnotT; simp [T, Fin.rev_rev, h.symm]
          have hneR : right i ≠ right i.rev := fun hr => hneL ((hSym i).mpr hr)
          rw [hL_anti i hneL, hR_anti i hneR, hAnti i hneL]
    have hLR_sym : ∀ i : Fin n, (L i = L i.rev) ↔ (R i = R i.rev) := by
      have hrf : ∀ (o : Fin n → Bool) (i : Fin n), (revFlip o i = revFlip o i.rev) ↔ (o i = o i.rev) := by
        intro o i; simp [revFlip, Fin.rev_rev, eq_comm]
      intro i
      dsimp only [L, R]
      split_ifs <;> first | exact hSym i | (simp only [hrf]; exact hSym i)
    have hLR_eq : L = R := by
      -- First prove L j = R j for all j with k₀ < j and j ≤ j.rev.
      have hmid : ∀ j : Fin n, k₀.val < j.val → j.val ≤ j.rev.val → L j = R j := by
        intro j hkj hjjr
        have hj_lt_rk0 : j.val < k₀.rev.val := by
          simp only [Fin.val_rev] at hjjr ⊢; omega
        have hk0_lt_j : k₀ < j := hkj
        let a := k₀.val + 1
        let b := j.val - k₀.val
        let c := n - j.val
        have hbc : b < c := by
          simp only [Fin.val_rev] at hjjr; omega
        have hac : a < c := by
          simp only [Fin.val_rev] at hj_lt_rk0; omega
        have htarget_filter :
            ∀ (o : Fin n → Bool), o k₀ = true → o k₀.rev = true →
            count3 o [a, b, c] =
              (Finset.univ.filter fun p : Fin n × Fin n =>
                p.1 < p.2 ∧ p.1.val ≤ k₀.val ∧ k₀.rev.val ≤ p.2.val ∧
                comp3 o p.1 p.2 = [a, b, c]).card +
              (if o j then 1 else 0) := by
          intro o ho_k0 ho_rk0
          unfold count3
          let Sfull := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ comp3 o p.1 p.2 = [a, b, c]
          let Sbase := Finset.univ.filter fun p : Fin n × Fin n =>
            p.1 < p.2 ∧ p.1.val ≤ k₀.val ∧ k₀.rev.val ≤ p.2.val ∧ comp3 o p.1 p.2 = [a, b, c]
          have hnot : (k₀, j) ∉ Sbase := by
            simp only [Sbase, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hsplit : Sfull = if o j then insert (k₀, j) Sbase else Sbase := by
            ext p
            rcases p with ⟨i₁, j₁⟩
            by_cases hoj : o j = true
            · rw [if_pos hoj, Finset.mem_insert]
              simp only [Sfull, Sbase, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
              constructor
              · rintro ⟨hlt, hc⟩
                by_cases hpair : i₁ = k₀ ∧ j₁ = j
                · left; exact hpair
                · right
                  refine ⟨hlt, ?_, ?_, hc⟩ <;> {
                    unfold comp3 at hc
                    cases h1 : o i₁ <;> cases h2 : o j₁ <;>
                      simp only [h1, h2, List.cons.injEq, and_true] at hc
                    · -- (false, false)
                      have hj1_eq : j₁ = k₀.rev := Fin.ext (by simp [Fin.val_rev]; omega)
                      rw [hj1_eq, ho_rk0] at h2; cases h2
                    · -- (false, true)
                      omega
                    · -- (true, false)
                      try simp only [Fin.val_rev]
                      omega
                    · -- (true, true)
                      exfalso; apply hpair
                      constructor <;> exact Fin.ext (by omega)
                  }
              · rintro (⟨rfl, rfl⟩ | ⟨hlt, _, _, hc⟩)
                · exact ⟨hk0_lt_j, by simp [comp3, ho_k0, hoj, a, b, c]⟩
                · exact ⟨hlt, hc⟩
            · have hojf : o j = false := by cases h : o j <;> simp_all
              rw [if_neg hoj]
              simp only [Sfull, Sbase, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, hc⟩
                refine ⟨hlt, ?_, ?_, hc⟩ <;> {
                  unfold comp3 at hc
                  cases h1 : o i₁ <;> cases h2 : o j₁ <;>
                    simp only [h1, h2, List.cons.injEq, and_true] at hc
                  · have hj1_eq : j₁ = k₀.rev := Fin.ext (by simp [Fin.val_rev]; omega)
                    rw [hj1_eq, ho_rk0] at h2; cases h2
                  · omega
                  · try simp only [Fin.val_rev]
                    omega
                  · have hj1_eq : j₁ = j := Fin.ext (by omega)
                    rw [hj1_eq, hojf] at h2; cases h2
                }
              · rintro ⟨hlt, _, _, hc⟩
                exact ⟨hlt, hc⟩
          change Sfull.card = Sbase.card + (if o j then 1 else 0)
          rw [hsplit]
          split_ifs
          · rw [Finset.card_insert_of_notMem hnot]
          · simp
        have hbase_eq :
            (Finset.univ.filter fun p : Fin n × Fin n =>
              p.1 < p.2 ∧ p.1.val ≤ k₀.val ∧ k₀.rev.val ≤ p.2.val ∧
              comp3 L p.1 p.2 = [a, b, c]) =
            (Finset.univ.filter fun p : Fin n × Fin n =>
              p.1 < p.2 ∧ p.1.val ≤ k₀.val ∧ k₀.rev.val ≤ p.2.val ∧
              comp3 R p.1 p.2 = [a, b, c]) := by
          ext ⟨i₁, j₁⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨hlt, hi1, hj1, hc⟩ <;> refine ⟨hlt, hi1, hj1, ?_⟩
          · simp only [comp3, ← hLR_outer i₁ (Or.inl hi1), ← hLR_outer j₁ (Or.inr hj1)] at hc ⊢
            exact hc
          · simp only [comp3, hLR_outer i₁ (Or.inl hi1), hLR_outer j₁ (Or.inr hj1)] at hc ⊢
            exact hc
        have h3 := hc3_LR a b c
        rw [htarget_filter L hL_k0 hL_rk0, htarget_filter R hR_k0 hR_rk0, hbase_eq] at h3
        cases hLj : L j <;> cases hRj : R j <;> simp_all
      funext j
      by_cases houter : j.val ≤ k₀.val ∨ k₀.rev.val ≤ j.val
      · exact hLR_outer j houter
      · have hkj : k₀.val < j.val := by omega
        have hjrk0 : j.val < k₀.rev.val := by omega
        by_cases hle : j.val ≤ j.rev.val
        · exact hmid j hkj hle
        · have hkj' : k₀.val < j.rev.val := by
            simp only [Fin.val_rev] at hjrk0 ⊢; omega
          have hle' : j.rev.val ≤ j.rev.rev.val := by
            rw [Fin.rev_rev]; omega
          have hrev_eq := hmid j.rev hkj' hle'
          by_cases hsym_j : L j = L j.rev
          · rw [hsym_j, hrev_eq, ← (hLR_sym j).mp hsym_j]
          · have hneL : left j ≠ left j.rev := by
              intro h; apply hsym_j
              dsimp only [L]; split_ifs
              · exact h
              · simp [revFlip, Fin.rev_rev, h.symm]
            rw [hL_anti j hneL, hR_anti j (fun hr => hneL ((hSym j).mpr hr)), hAnti j hneL]
    dsimp only [L, R] at hLR_eq
    split_ifs at hLR_eq
    · left; exact hLR_eq
    · right; rw [← hLR_eq]
    · right
      have := congrArg revFlip hLR_eq
      simpa [revFlip_revFlip] using this
    · left
      have := congrArg revFlip hLR_eq
      simpa [revFlip_revFlip] using this
  · -- T is empty: every edge is anti-symmetric, so left = right directly.
    left
    funext i
    have hnot : i ∉ T := fun hm => hT ⟨i, hm⟩
    have hne : left i ≠ left i.rev := by simpa [T] using hnot
    exact hAnti i hne

end HaoZhuPathCnsf

theorem OMA.solution : type_of% @OMA.S_hao_zhu_oriented_path_cnsf.main := by
  intro n m left right hcoeff
  have hnm : n = m := HaoZhuPathCnsf.length_eq_of_coeff_eq hcoeff
  subst hnm
  rcases HaoZhuPathCnsf.eq_or_revFlip_of_coeff_eq hcoeff with rfl | rfl
  · exact ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
  · refine ⟨Fin.revPerm, fun u v => ?_⟩
    exact HaoZhuPathCnsf.arrow_revFlip_iff right u v
