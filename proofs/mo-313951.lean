import OMAStatements.S_mo_313951
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_313951.Pf

open OMA.S_mo_313951

theorem finSumInt_eq : ∀ (m : Nat) (f : Fin m → Int), finSumInt m f = ∑ i, f i
  | 0, f => by simp [finSumInt]
  | m + 1, f => by rw [finSumInt, finSumInt_eq m, Fin.sum_univ_castSucc]; rfl

theorem listSumInt_eq {α : Type} : ∀ (L : List α) (f : α → Int), listSumInt L f = (L.map f).sum
  | [], f => rfl
  | x :: xs, f => by rw [listSumInt, listSumInt_eq xs]; simp

theorem finAll_iff : ∀ (m : Nat) (p : Fin m → Bool), finAll m p = true ↔ ∀ i, p i = true
  | 0, p => by simp [finAll]
  | m + 1, p => by
      rw [finAll, Bool.and_eq_true, finAll_iff m, Fin.forall_fin_succ']; rfl

theorem permEqB_iff (N : Nat) (u v : Fin N → Fin N) : permEqB N u v = true ↔ u = v := by
  unfold permEqB; rw [finAll_iff]; simp [funext_iff]

theorem permEqB_eq (N : Nat) (u v : Fin N → Fin N) :
    permEqB N u v = decide (u = v) := by
  by_cases h : u = v
  · simp [h, (permEqB_iff N v v).2 rfl]
  · have : permEqB N u v ≠ true := fun h' => h ((permEqB_iff N u v).1 h')
    simp [h]; simpa using this

theorem memPerm_iff (N : Nat) (u : Fin N → Fin N) : ∀ L, memPerm N u L ↔ u ∈ L
  | [] => by simp [memPerm]
  | x :: xs => by rw [memPerm, memPerm_iff N u xs, permEqB_iff]; simp

theorem noDupPerm_iff (N : Nat) : ∀ L, noDupPerm N L ↔ L.Nodup
  | [] => by simp [noDupPerm]
  | x :: xs => by rw [noDupPerm, memPerm_iff, noDupPerm_iff N xs]; simp

theorem compSwap_compSwap {N : Nat} (u : Fin N → Fin N) (a b : Fin N) (hab : a ≠ b) :
    compSwap (compSwap u a b) a b = u := by
  funext x; unfold compSwap
  by_cases h1 : x = a
  · subst h1; simp [Ne.symm hab]
  · by_cases h2 : x = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem part1a (N : Nat) (a b c k : Fin N) :
    rootVec N a b k + rootVec N b c k = rootVec N a c k := by
  unfold rootVec; ring

theorem part1b (N : Nat) (a b k : Fin N) (hab : a.val < b.val) :
    rootVec N a b k =
      finSumInt (N - 1) (fun r =>
        if a.val ≤ r.val ∧ r.val < b.val then
          rootVec N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ k
        else 0) := by
  rw [finSumInt_eq]
  set d : ℕ → ℤ := fun r => (if k.val = r then (1:ℤ) else 0) - (if k.val = r + 1 then 1 else 0)
    with hd
  have key : ∀ bb : ℕ, a.val < bb → bb ≤ N - 1 →
      ∑ r ∈ Finset.range (N - 1), (if a.val ≤ r ∧ r < bb then d r else 0) =
        (if k.val = a.val then (1:ℤ) else 0) - (if k.val = bb then 1 else 0) := by
    intro bb h1 h2
    induction bb, h1 using Nat.le_induction with
    | base =>
      have : ∀ r, (if a.val ≤ r ∧ r < a.val + 1 then d r else 0) = if r = a.val then d r else 0 := by
        intro r; congr 1; apply propext; omega
      simp_rw [this]; rw [Finset.sum_ite_eq']; rw [if_pos (by simp; omega)]
    | succ n hn ih =>
      have : ∀ r, (if a.val ≤ r ∧ r < n + 1 then d r else 0) =
          (if a.val ≤ r ∧ r < n then d r else 0) + if r = n then d r else 0 := by
        intro r
        by_cases h3 : r = n
        · subst h3; simp; omega
        · by_cases h4 : a.val ≤ r ∧ r < n
          · rw [if_pos h4, if_pos (by omega), if_neg h3]; simp
          · rw [if_neg h4, if_neg (by omega), if_neg h3]; simp
      simp_rw [this]; rw [Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq',
        if_pos (Finset.mem_range.2 (by omega))]
      simp only [hd]; split_ifs <;> omega
  have := key b.val hab (by omega)
  rw [← Fin.sum_univ_eq_sum_range] at this
  have e1 : rootVec N a b k = (if k.val = a.val then (1:ℤ) else 0) - (if k.val = b.val then 1 else 0) := by
    unfold rootVec; simp [Fin.ext_iff]
  rw [e1, ← this]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp_all [rootVec, hd, Fin.ext_iff]

end OMA.S_mo_313951.Pf
namespace OMA.S_mo_313951.Pf

open OMA.S_mo_313951

/-- Monk-condition for going down from `w`. -/
theorem monkApply_lin (N : Nat) (r : Fin (N - 1)) {ι : Type} (s : Finset ι) (c : ι → Int)
    (F : ι → (Fin N → Fin N) → Int) :
    monkApply N r (fun x => ∑ i ∈ s, c i * F i x) =
      fun w => ∑ i ∈ s, c i * monkApply N r (F i) w := by
  funext w
  unfold monkApply
  simp only [finSumInt_eq]
  simp only [Finset.mul_sum, mul_ite, mul_zero, Finset.ite_sum_zero]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]

theorem monkIter_lin (N : Nat) : ∀ (m : Nat) (r : Fin m → Fin (N - 1)) {ι : Type} (s : Finset ι)
    (c : ι → Int) (F : ι → (Fin N → Fin N) → Int) (w : Fin N → Fin N),
    monkIter N m r (fun x => ∑ i ∈ s, c i * F i x) w =
      ∑ i ∈ s, c i * monkIter N m r (F i) w
  | 0, r, ι, s, c, F, w => by simp [monkIter]
  | m + 1, r, ι, s, c, F, w => by
      simp only [monkIter]
      rw [monkApply_lin]
      exact monkIter_lin N m _ s c _ w

theorem deltaPerm_eq (N : Nat) (u w : Fin N → Fin N) : deltaPerm N u w = if u = w then 1 else 0 := by
  unfold deltaPerm; rw [permEqB_eq]; simp

theorem monkApply_delta (N : Nat) (r : Fin (N - 1)) (u : Fin N → Fin N) :
    monkApply N r (deltaPerm N u) = fun x =>
      ∑ ab ∈ (Finset.univ : Finset (Fin N × Fin N)),
        (if ab.1.val < ab.2.val ∧ ab.1.val ≤ r.val ∧ r.val < ab.2.val ∧
          invCount N (compSwap u ab.1 ab.2) = invCount N u + 1 then 1 else 0) *
        deltaPerm N (compSwap u ab.1 ab.2) x := by
  funext x
  unfold monkApply
  simp only [finSumInt_eq]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  simp only [deltaPerm_eq]
  by_cases hab : a.val < b.val
  · have hne : a ≠ b := fun h => by subst h; omega
    by_cases hx : compSwap u a b = x
    · subst hx
      rw [compSwap_compSwap u a b hne]
      by_cases hc : a.val ≤ r.val ∧ r.val < b.val ∧ invCount N (compSwap u a b) = invCount N u + 1
      · simp [hab, hc]
      · simp only [hab, true_and] at hc ⊢
        by_cases h1 : a.val ≤ r.val ∧ r.val < b.val
        · have h2 : invCount N u + 1 ≠ invCount N (compSwap u a b) := by omega
          simp [h1, h2]; omega
        · simp only [not_and] at h1
          by_cases h3 : a.val ≤ r.val
          · simp [h3, h1 h3]
          · simp [h3]
    · have : u ≠ compSwap x a b := by
        intro h; apply hx; rw [h, compSwap_compSwap x a b hne]
      simp [this, hx]
  · simp [hab]

theorem part2 (N : Nat) (u w : Fin N → Fin N) (m : Nat) (r : Fin m → Fin (N - 1)) :
    monkIter N m r (deltaPerm N u) w = T_skew N u w m r := by
  induction m generalizing u with
  | zero => simp [monkIter, T_skew, deltaPerm]
  | succ m ih =>
    simp only [monkIter]
    rw [monkApply_delta, monkIter_lin]
    simp only [T_skew, finSumInt_eq, ih]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> simp

end OMA.S_mo_313951.Pf
namespace OMA.S_mo_313951.Pf

open OMA.S_mo_313951

theorem listSumInt_fs (N : Nat) (L : List (Fin N → Fin N)) (hL : L.Nodup)
    (f : (Fin N → Fin N) → Int) : listSumInt L f = ∑ y ∈ L.toFinset, f y := by
  rw [listSumInt_eq, List.sum_toFinset _ hL]

theorem T_skew_zero (N : Nat) (u w : Fin N → Fin N) (r : Fin 0 → Fin (N - 1)) :
    T_skew N u w 0 r = if u = w then 1 else 0 := by
  simp only [T_skew, permEqB_eq]; simp

theorem T_skew_step (N : Nat) (L : List (Fin N → Fin N)) (hL : L.Nodup)
    (hcl : ∀ u ∈ L, ∀ a b : Fin N, a.val < b.val → compSwap u a b ∈ L)
    (u w : Fin N → Fin N) (hu : u ∈ L) (m : Nat) (r : Fin (m + 1) → Fin (N - 1)) :
    T_skew N u w (m + 1) r = listSumInt L (fun y =>
      T_skew N u y 1 (fun _ => r ⟨0, Nat.zero_lt_succ m⟩) * T_skew N y w m (fun i => r i.succ)) := by
  rw [listSumInt_fs N L hL]
  simp only [T_skew, finSumInt_eq, T_skew_zero, permEqB_eq, Finset.sum_mul, ite_mul, zero_mul]
  conv_rhs => rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hc : a.val < b.val ∧ a.val ≤ (r ⟨0, Nat.zero_lt_succ m⟩).val ∧
      (r ⟨0, Nat.zero_lt_succ m⟩).val < b.val ∧
      invCount N (compSwap u a b) = invCount N u + 1
  · simp only [if_pos hc]
    have hm : compSwap u a b ∈ L.toFinset := List.mem_toFinset.2 (hcl u hu a b hc.1)
    simp only [decide_eq_true_eq, Bool.decide_eq_true]
    rw [Finset.sum_ite_eq]; simp [hm]
  · simp only [if_neg hc, Finset.sum_const_zero]

end OMA.S_mo_313951.Pf
namespace OMA.S_mo_313951.Pf

open OMA.S_mo_313951

theorem listSumInt_finsum {α β : Type} (s : Finset β) (F : β → α → Int) :
    ∀ (L : List α), listSumInt L (fun p => ∑ u ∈ s, F u p) = ∑ u ∈ s, listSumInt L (F u)
  | [] => by simp [listSumInt]
  | x :: xs => by
      simp only [listSumInt]; rw [listSumInt_finsum s F xs, Finset.sum_add_distrib]

theorem part3 (N : Nat) (basis : List (Fin N → Fin N))
        (c : (Fin N → Fin N) → (Fin N → Fin N) → (Fin N → Fin N) → Int) :
        noDupPerm N basis →
        memPerm N (idPerm N) basis →
        (∀ u, memPerm N u basis → ∀ a b : Fin N, a.val < b.val → memPerm N (compSwap u a b) basis) →
        (∀ v w, memPerm N v basis → memPerm N w basis →
          c (idPerm N) v w = if permEqB N v w then 1 else 0) →
        (∀ u w, memPerm N u basis → memPerm N w basis →
          c u (idPerm N) w = if permEqB N u w then 1 else 0) →
        (∀ u v x w, memPerm N u basis → memPerm N v basis → memPerm N x basis → memPerm N w basis →
          listSumInt basis (fun y => c u v y * c y x w) =
            listSumInt basis (fun y => c v x y * c u y w)) →
        (∀ u w, memPerm N u basis → memPerm N w basis → ∀ r : Fin (N - 1),
          c u (swapPerm N ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) w =
            T_skew N u w 1 (fun _ => r)) →
        (∀ u w, memPerm N u basis → memPerm N w basis →
          ∀ (m : Nat) (r : Fin m → Fin (N - 1)),
            T_skew N u w m r = listSumInt basis (fun v => c u v w * T_perm N v m r)) ∧
        (∀ (m : Nat) (coeff : (Fin N → Fin N) → Int),
          (∀ r : Fin m → Fin (N - 1),
            listSumInt basis (fun v => coeff v * T_perm N v m r) = 0) →
          (∀ v, memPerm N v basis → invCount N v = m →
            ∃ words : List (Int × (Fin m → Fin (N - 1))),
              ∀ u, memPerm N u basis →
                listSumInt words (fun p => p.1 * T_perm N u m p.2) =
                  if permEqB N v u then 1 else 0) →
          ∀ v, memPerm N v basis → invCount N v = m → coeff v = 0) := by
  intro hnd hid hcl hul hur has hmonk
  simp only [memPerm_iff] at hid hcl hul hur has hmonk
  have hL : basis.Nodup := (noDupPerm_iff N basis).1 hnd
  have mt : ∀ {x}, x ∈ basis → x ∈ basis.toFinset := fun h => List.mem_toFinset.2 h
  constructor
  · intro u w hu hw m
    simp only [memPerm_iff] at hu hw
    induction m generalizing u w with
    | zero =>
      intro r
      rw [T_skew_zero, listSumInt_fs N basis hL]
      simp only [T_perm, T_skew_zero, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (mt hid), hur u w hu hw, permEqB_eq]; simp
    | succ m ih =>
      intro r
      have hr1 : (r ⟨0, Nat.zero_lt_succ m⟩).val + 1 < N := by
        have := (r ⟨0, Nat.zero_lt_succ m⟩).isLt; omega
      set s := swapPerm N ⟨(r ⟨0, Nat.zero_lt_succ m⟩).val, by omega⟩
        ⟨(r ⟨0, Nat.zero_lt_succ m⟩).val + 1, hr1⟩ with hs_def
      have hs : s ∈ basis := hcl _ hid _ _ (by simp)
      have hmk : ∀ u' w', u' ∈ basis → w' ∈ basis →
          T_skew N u' w' 1 (fun _ => r ⟨0, Nat.zero_lt_succ m⟩) = c u' s w' := by
        intro u' w' h1 h2; rw [hmonk u' w' h1 h2]
      -- left side
      rw [T_skew_step N basis hL hcl u w hu m r, listSumInt_fs N basis hL]
      have eL : ∀ y ∈ basis.toFinset,
          T_skew N u y 1 (fun _ => r ⟨0, Nat.zero_lt_succ m⟩) * T_skew N y w m (fun i => r i.succ) =
          c u s y * ∑ x ∈ basis.toFinset, c y x w * T_perm N x m (fun i => r i.succ) := by
        intro y hy
        have hy' := List.mem_toFinset.1 hy
        rw [hmk u y hu hy', ih y w hy' hw, listSumInt_fs N basis hL]
      rw [Finset.sum_congr rfl eL]
      -- right side
      have eT : ∀ v ∈ basis.toFinset, T_perm N v (m + 1) r =
          ∑ x ∈ basis.toFinset, c s x v * T_perm N x m (fun i => r i.succ) := by
        intro v hv
        have hv' := List.mem_toFinset.1 hv
        unfold T_perm
        rw [T_skew_step N basis hL hcl _ v hid m r, listSumInt_fs N basis hL]
        have e2 : ∀ y ∈ basis.toFinset,
            T_skew N (idPerm N) y 1 (fun _ => r ⟨0, Nat.zero_lt_succ m⟩) *
              T_skew N y v m (fun i => r i.succ) =
            if s = y then T_skew N y v m (fun i => r i.succ) else 0 := by
          intro y hy
          rw [hmk _ y hid (List.mem_toFinset.1 hy), hul s y hs (List.mem_toFinset.1 hy), permEqB_eq]
          split_ifs <;> simp_all
        rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq, if_pos (mt hs), ih s v hs hv',
          listSumInt_fs N basis hL]
        rfl
      rw [listSumInt_fs N basis hL]
      have eR : ∑ v ∈ basis.toFinset, c u v w * T_perm N v (m + 1) r =
          ∑ v ∈ basis.toFinset, c u v w *
            ∑ x ∈ basis.toFinset, c s x v * T_perm N x m (fun i => r i.succ) :=
        Finset.sum_congr rfl (fun v hv => by rw [eT v hv])
      rw [eR]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x hx
      have ha := has u s x w hu hs (List.mem_toFinset.1 hx) hw
      rw [listSumInt_fs N basis hL, listSumInt_fs N basis hL] at ha
      have e3 : ∑ y ∈ basis.toFinset, c u s y * (c y x w * T_perm N x m (fun i => r i.succ)) =
          (∑ y ∈ basis.toFinset, c u s y * c y x w) * T_perm N x m (fun i => r i.succ) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _; ring
      have e4 : ∑ y ∈ basis.toFinset, c u y w * (c s x y * T_perm N x m (fun i => r i.succ)) =
          (∑ y ∈ basis.toFinset, c s x y * c u y w) * T_perm N x m (fun i => r i.succ) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _; ring
      rw [e3, e4, ha]
  · intro m coeff hz hwords v hv hlen
    obtain ⟨words, hw⟩ := hwords v hv hlen
    rw [memPerm_iff] at hv
    have h1 : coeff v = ∑ u ∈ basis.toFinset, coeff u * (if permEqB N v u then 1 else 0) := by
      simp only [permEqB_eq, mul_ite, mul_one, mul_zero, decide_eq_true_eq]
      rw [Finset.sum_ite_eq, if_pos (mt hv)]
    have h2 : ∑ u ∈ basis.toFinset, coeff u * (if permEqB N v u then 1 else 0) =
        ∑ u ∈ basis.toFinset, listSumInt words (fun p => p.1 * (coeff u * T_perm N u m p.2)) := by
      apply Finset.sum_congr rfl; intro u hu
      rw [← hw u ((memPerm_iff N u basis).2 (List.mem_toFinset.1 hu)), listSumInt_eq,
        listSumInt_eq, ← List.sum_map_mul_left]
      congr 1; apply List.map_congr_left; intro p _; ring
    rw [h1, h2, ← listSumInt_finsum]
    have h3 : ∀ p : Int × (Fin m → Fin (N - 1)),
        ∑ u ∈ basis.toFinset, p.1 * (coeff u * T_perm N u m p.2) = 0 := by
      intro p; rw [← Finset.mul_sum, ← listSumInt_fs N basis hL, hz p.2, mul_zero]
    simp only [h3]
    rw [listSumInt_eq]; simp

end OMA.S_mo_313951.Pf
namespace OMA.S_mo_313951.Pf

open OMA.S_mo_313951

theorem memPerm_any (N : Nat) (u : Fin N → Fin N) :
    ∀ L, memPerm N u L ↔ L.any (fun x => permEqB N u x) = true
  | [] => by simp [memPerm]
  | x :: xs => by rw [memPerm, memPerm_any N u xs]; simp

theorem fb3 (P : (Fin 3 → Fin 3) → Prop)
    (h : P p123 ∧ P p213 ∧ P p132 ∧ P p312 ∧ P p231 ∧ P p321) :
    ∀ u, memPerm 3 u basis3 → P u := by
  intro u hu
  rw [memPerm_iff] at hu
  simp only [basis3, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

theorem b3_nd : noDupPerm 3 basis3 := by
  rw [noDupPerm_iff]; decide

theorem b3_id : memPerm 3 (idPerm 3) basis3 := by
  rw [memPerm_iff]; decide

theorem b3_cl : ∀ u, memPerm 3 u basis3 → ∀ a b : Fin 3, a.val < b.val →
    memPerm 3 (compSwap u a b) basis3 := by
  refine fb3 _ ?_
  simp only [memPerm_any]
  decide

theorem b3_ul : ∀ v w, memPerm 3 v basis3 → memPerm 3 w basis3 →
    cFl3 (idPerm 3) v w = if permEqB 3 v w then 1 else 0 := by
  intro v w hv; revert w; revert v
  refine fb3 _ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (refine fb3 _ ?_; decide)

theorem b3_ur : ∀ u w, memPerm 3 u basis3 → memPerm 3 w basis3 →
    cFl3 u (idPerm 3) w = if permEqB 3 u w then 1 else 0 := by
  intro v w hv; revert w; revert v
  refine fb3 _ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (refine fb3 _ ?_; decide)

theorem b3_monk : ∀ u w, memPerm 3 u basis3 → memPerm 3 w basis3 → ∀ r : Fin (3 - 1),
    cFl3 u (swapPerm 3 ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩) w =
      T_skew 3 u w 1 (fun _ => r) := by
  intro v w hv; revert w; revert v
  refine fb3 _ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (refine fb3 _ ?_; decide)

set_option maxRecDepth 4000 in
theorem b3_as' : ∀ u, memPerm 3 u basis3 → ∀ v, memPerm 3 v basis3 → ∀ x, memPerm 3 x basis3 →
    ∀ w, memPerm 3 w basis3 →
    listSumInt basis3 (fun y => cFl3 u v y * cFl3 y x w) =
      listSumInt basis3 (fun y => cFl3 v x y * cFl3 u y w) := by
  refine fb3 _ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (refine fb3 _ ?_) <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (refine fb3 _ ?_) <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (refine fb3 _ ?_) <;> decide

theorem b3_as : ∀ u v x w, memPerm 3 u basis3 → memPerm 3 v basis3 → memPerm 3 x basis3 →
    memPerm 3 w basis3 →
    listSumInt basis3 (fun y => cFl3 u v y * cFl3 y x w) =
      listSumInt basis3 (fun y => cFl3 v x y * cFl3 u y w) :=
  fun u v x w hu hv hx hw => b3_as' u hu v hv x hx w hw

end OMA.S_mo_313951.Pf
namespace OMA.S_mo_313951.Pf

open OMA.S_mo_313951

theorem expand3 (coeff : (Fin 3 → Fin 3) → Int) (m : Nat) (r : Fin m → Fin (3 - 1)) :
    listSumInt basis3 (fun v => coeff v * T_perm 3 v m r) =
      coeff p123 * T_perm 3 p123 m r + (coeff p213 * T_perm 3 p213 m r +
      (coeff p132 * T_perm 3 p132 m r + (coeff p312 * T_perm 3 p312 m r +
      (coeff p231 * T_perm 3 p231 m r + (coeff p321 * T_perm 3 p321 m r + 0))))) := rfl

theorem part4b : ∀ (m : Nat) (coeff : (Fin 3 → Fin 3) → Int),
        (∀ r : Fin m → Fin 2,
          listSumInt basis3 (fun v => coeff v * T_perm 3 v m r) = 0) →
        ∀ v, memPerm 3 v basis3 → invCount 3 v = m → coeff v = 0 := by
  intro m coeff hz
  refine fb3 _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hm
  · have e : invCount 3 p123 = 0 := by decide
    rw [e] at hm; subst hm
    have h := hz (fun i => i.elim0)
    rw [expand3] at h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ :
      T_perm 3 p123 0 (fun i => i.elim0) = 1 ∧ T_perm 3 p213 0 (fun i => i.elim0) = 0 ∧
      T_perm 3 p132 0 (fun i => i.elim0) = 0 ∧ T_perm 3 p312 0 (fun i => i.elim0) = 0 ∧
      T_perm 3 p231 0 (fun i => i.elim0) = 0 ∧ T_perm 3 p321 0 (fun i => i.elim0) = 0 := by decide
    rw [e1, e2, e3, e4, e5, e6] at h; linarith
  · have e : invCount 3 p213 = 1 := by decide
    rw [e] at hm; subst hm
    have h := hz (fun _ => 0)
    rw [expand3] at h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ :
      T_perm 3 p123 1 (fun _ => 0) = 0 ∧ T_perm 3 p213 1 (fun _ => 0) = 1 ∧
      T_perm 3 p132 1 (fun _ => 0) = 0 ∧ T_perm 3 p312 1 (fun _ => 0) = 0 ∧
      T_perm 3 p231 1 (fun _ => 0) = 0 ∧ T_perm 3 p321 1 (fun _ => 0) = 0 := by decide
    rw [e1, e2, e3, e4, e5, e6] at h; linarith
  · have e : invCount 3 p132 = 1 := by decide
    rw [e] at hm; subst hm
    have h := hz (fun _ => 1)
    rw [expand3] at h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ :
      T_perm 3 p123 1 (fun _ => 1) = 0 ∧ T_perm 3 p213 1 (fun _ => 1) = 0 ∧
      T_perm 3 p132 1 (fun _ => 1) = 1 ∧ T_perm 3 p312 1 (fun _ => 1) = 0 ∧
      T_perm 3 p231 1 (fun _ => 1) = 0 ∧ T_perm 3 p321 1 (fun _ => 1) = 0 := by decide
    rw [e1, e2, e3, e4, e5, e6] at h; linarith
  · have e : invCount 3 p312 = 2 := by decide
    rw [e] at hm; subst hm
    have h := hz (fun _ => 0)
    rw [expand3] at h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ :
      T_perm 3 p123 2 (fun _ => 0) = 0 ∧ T_perm 3 p213 2 (fun _ => 0) = 0 ∧
      T_perm 3 p132 2 (fun _ => 0) = 0 ∧ T_perm 3 p312 2 (fun _ => 0) = 1 ∧
      T_perm 3 p231 2 (fun _ => 0) = 0 ∧ T_perm 3 p321 2 (fun _ => 0) = 0 := by decide
    rw [e1, e2, e3, e4, e5, e6] at h; linarith
  · have e : invCount 3 p231 = 2 := by decide
    rw [e] at hm; subst hm
    have h := hz (fun _ => 1)
    rw [expand3] at h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ :
      T_perm 3 p123 2 (fun _ => 1) = 0 ∧ T_perm 3 p213 2 (fun _ => 1) = 0 ∧
      T_perm 3 p132 2 (fun _ => 1) = 0 ∧ T_perm 3 p312 2 (fun _ => 1) = 0 ∧
      T_perm 3 p231 2 (fun _ => 1) = 1 ∧ T_perm 3 p321 2 (fun _ => 1) = 0 := by decide
    rw [e1, e2, e3, e4, e5, e6] at h; linarith
  · have e : invCount 3 p321 = 3 := by decide
    rw [e] at hm; subst hm
    have h := hz ![0, 0, 1]
    rw [expand3] at h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ :
      T_perm 3 p123 3 ![0, 0, 1] = 0 ∧ T_perm 3 p213 3 ![0, 0, 1] = 0 ∧
      T_perm 3 p132 3 ![0, 0, 1] = 0 ∧ T_perm 3 p312 3 ![0, 0, 1] = 0 ∧
      T_perm 3 p231 3 ![0, 0, 1] = 0 ∧ T_perm 3 p321 3 ![0, 0, 1] = 1 := by decide
    rw [e1, e2, e3, e4, e5, e6] at h; linarith

theorem sol : type_of% @OMA.S_mo_313951.main := by
  refine ⟨⟨part1a, part1b⟩, part2, part3, ?_, part4b⟩
  exact (part3 3 basis3 cFl3 b3_nd b3_id b3_cl b3_ul b3_ur b3_as b3_monk).1

end OMA.S_mo_313951.Pf

theorem OMA.solution : type_of% @OMA.S_mo_313951.main := OMA.S_mo_313951.Pf.sol
