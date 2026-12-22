import OMAReductions.R_mo_496091_R1
import Mathlib

-- mo-496091.R1.H2: projection of the merged statement proof proofs/mo-496091.lean (landed by site claim c202612180430032536223755),
-- reused verbatim below and specialised to H2 of the reduction by @bigdegenenergy (PR #301399).

section

open OMA.S_mo_496091 Finset

namespace Stretch

variable {n : ℕ}

def flow (a : PositiveRoot n → ℤ) (i : Fin n) : ℤ :=
  ∑ p, a p * rootCoord p i

def fiber (m : ℤ) (b : Fin n → ℤ) : Set (PositiveRoot n → ℤ) :=
  {a | (∀ p, 0 ≤ a p) ∧ (∑ p, a p) = m ∧ flow a = b}

lemma count (m : ℕ) (b : Fin n → ℤ) :
    rootWays m b = (fiber m b).ncard := by
  unfold rootWays
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun a _ p => ((a p).val : ℤ))
  · intro a ha
    obtain ⟨_, h, h'⟩ := mem_filter.mp ha
    exact ⟨fun p => Int.natCast_nonneg _, by simp only [← Nat.cast_sum, h], funext h'⟩
  · intro a a' _ _ h
    funext p
    exact Fin.ext (Int.ofNat_injective (congrFun h p))
  · rintro a ⟨h, hm, rfl⟩
    have le (p) : a p ≤ m := hm ▸ single_le_sum (f := a) (fun i _ => h i) (mem_univ p)
    let c : PositiveRoot n → Fin (m+1) := fun p => ⟨(a p).toNat, by have := le p; omega⟩
    have hc (p) : ((c p).val : ℤ) = a p := Int.toNat_of_nonneg (h p)
    refine ⟨c, ?_, funext hc⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, fun i => ?_⟩
    · apply Int.ofNat_injective
      change ((∑ p, (c p).val : ℕ) : ℤ) = (m : ℤ)
      rw [Nat.cast_sum]
      simp only [hc, hm]
    · simp only [hc, flow]

lemma kostka_count (L E : Fin n → ℤ) (m : ℤ) :
    kostkaCoeff L E m =
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
      ((fiber m (fun i => L (σ i) + weylShift (σ i) - (E i + weylShift i))).ncard : ℤ) := by
  unfold kostkaCoeff
  split_ifs with hm
  · have h (b : Fin n → ℤ) : fiber m b = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro a ⟨ha, he, _⟩
      exact (not_le.mpr hm) (he ▸ sum_nonneg (fun i _ => ha i))
    simp [h]
  · simp only [count, Int.toNat_of_nonneg (le_of_not_gt hm)]

def cut (b : Fin n → ℤ) (j : Fin n) := ∑ i ∈ Iic j, b i

def gap (p : PositiveRoot n) : ℤ := (p.val.2.val : ℤ) - p.val.1.val - 1

lemma gap_nn (p : PositiveRoot n) : 0 ≤ gap p := by
  have := p.property
  unfold gap
  omega

lemma cost (a : PositiveRoot n → ℤ) :
    ∑ p, a p * gap p = -rowStat (flow a) - ∑ p, a p := by
  unfold rowStat flow
  simp only [mul_sum]
  rw [sum_comm, ← sum_neg_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  simp [rootCoord, gap, mul_sub, mul_ite]
  ring

lemma cut_flow (a : PositiveRoot n → ℤ) (j : Fin n) :
    cut (flow a) j = ∑ p, if p.val.1 ≤ j ∧ j < p.val.2 then a p else 0 := by
  unfold cut flow
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have := p.property
  simp [rootCoord, mul_sub, mul_ite, sum_sub_distrib]
  split_ifs <;> omega

lemma simple_unique (j : Fin n) (p : PositiveRoot n) (h : gap p = 0)
    (hp : p.val.1 ≤ j ∧ j < p.val.2) :
    p.val.1 = j ∧ p.val.2.val = j.val + 1 := by
  unfold gap at h
  omega

lemma cut_bound {a : PositiveRoot n → ℤ} (ha : ∀ p, 0 ≤ a p)
    (p : PositiveRoot n) (hp : gap p = 0) :
    0 ≤ cut (flow a) p.val.1 ∧
      cut (flow a) p.val.1 ≤ a p + (-rowStat (flow a) - ∑ q, a q) := by
  rw [cut_flow, ← cost]
  constructor
  · exact sum_nonneg fun q _ => by split <;> simp [ha]
  · have e : a p = ∑ q : PositiveRoot n, if p = q then a q else 0 := by simp
    conv_rhs => lhs; rw [e]
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro q _
    have hq := ha q
    have hg := gap_nn q
    have hg' := mul_nonneg hq hg
    by_cases h : p = q
    · subst q
      simp [p.property, hp]
    rw [if_neg h, zero_add]
    split
    · rename_i hc
      by_cases hz : gap q = 0
      · have h1 := simple_unique _ q hz hc
        have h2 := simple_unique _ p hp ⟨le_rfl, p.property⟩
        exact False.elim (h (Subtype.ext (Prod.ext h1.1.symm (Fin.ext (by omega)))))
      · exact le_mul_of_one_le_right hq (by omega)
    · exact hg'

def simple (b : Fin n → ℤ) (p : PositiveRoot n) : ℤ :=
  if gap p = 0 then cut b p.val.1 else 0

lemma cut_ext {b c : Fin n → ℤ} (h : ∀ j, cut b j = cut c j) : b = c := by
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hs : ∑ i ∈ (Iic j).erase j, b i = ∑ i ∈ (Iic j).erase j, c i :=
      sum_congr rfl fun i hi => ih i (lt_of_le_of_ne (mem_Iic.mp (mem_erase.mp hi).2)
        (mem_erase.mp hi).1)
    have he := h j
    unfold cut at he
    rw [← sum_erase_add _ _ (mem_Iic.mpr le_rfl), ← sum_erase_add _ c (mem_Iic.mpr le_rfl), hs] at he
    exact add_left_cancel he

lemma simple_flow {b : Fin n → ℤ} (hb : ∑ i, b i = 0) : flow (simple b) = b := by
  apply cut_ext
  intro j
  rw [cut_flow]
  by_cases hj : j.val + 1 < n
  · let p : PositiveRoot n := ⟨(j, ⟨j.val+1, hj⟩), by simp [Fin.lt_def]⟩
    rw [sum_eq_single p]
    · have hg : gap p = 0 := by simp [gap, p]
      rw [if_pos ⟨le_rfl, p.property⟩, simple, if_pos hg]
    · intro q _ hq
      split
      · rename_i hc
        unfold simple
        split
        · rename_i h
          obtain ⟨h1,h2⟩ := simple_unique _ q h hc
          exact False.elim (hq (Subtype.ext (Prod.ext h1 (Fin.ext h2))))
        · rfl
      · rfl
    · simp
  · have e : Iic j = univ := by ext i; simp; omega
    unfold cut
    rw [e, hb]
    exact sum_eq_zero fun p _ => if_neg (by omega)

lemma simple_mass {b : Fin n → ℤ} (hb : ∑ i, b i = 0) :
    ∑ p, simple b p = -rowStat b := by
  have h := cost (simple b)
  rw [simple_flow hb] at h
  have hz : ∑ p, simple b p * gap p = 0 := by
    apply sum_eq_zero
    intro p _
    unfold simple
    split
    · rename_i he
      rw [he, mul_zero]
    · rw [zero_mul]
  omega

def ray (x y : Fin n → ℤ) (N : ℕ) (i : Fin n) : ℤ := N * x i + y i

lemma row_ray (x y : Fin n → ℤ) (N : ℕ) :
    rowStat (ray x y N) = N * rowStat x + rowStat y := by
  simp only [rowStat, ray, mul_add, sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma cut_ray (x y : Fin n → ℤ) (N : ℕ) (j : Fin n) :
    cut (ray x y N) j = N * cut x j + cut y j := by
  simp only [cut, ray, sum_add_distrib, mul_sum]

lemma shift_bounds (x y : Fin n → ℤ) (z : ℤ) (N d : ℕ)
    (hz : -rowStat y ≤ z) (hN : ∀ j, (cut y j).natAbs + d < N)
    {a : PositiveRoot n → ℤ} (ha : a ∈ fiber (N * (-rowStat x) + z - d) (ray x y N)) :
    ∀ p, 0 ≤ simple x p ∧ simple x p ≤ a p := by
  obtain ⟨ha, hs, he⟩ := ha
  intro p
  unfold simple
  split
  · rename_i hp
    obtain ⟨h1,h2⟩ := cut_bound ha p hp
    rw [he, cut_ray] at h1
    rw [he, cut_ray, row_ray, hs, mul_neg] at h2
    specialize hN p.val.1
    have hn : 0 ≤ cut x p.val.1 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left (show cut x p.val.1 ≤ -1 by omega)
        (Int.natCast_nonneg N)
      omega
    refine ⟨hn, ?_⟩
    by_cases h : cut x p.val.1 = 0
    · rw [h]
      exact ha p
    have : 0 ≤ ((N : ℤ) - 1) * (cut x p.val.1 - 1) :=
      mul_nonneg (by omega) (by omega)
    have hy : (d : ℤ) - cut y p.val.1 ≤ (N : ℤ) - 1 := by omega
    linarith only [hz, h2, this, hy]
  · exact ⟨le_rfl, ha p⟩

lemma shift (x y : Fin n → ℤ) (z : ℤ) (N d : ℕ)
    (hx : ∑ i, x i = 0) (hz : -rowStat y ≤ z)
    (hN : ∀ j, (cut y j).natAbs + d < N) :
    (fiber (N * (-rowStat x) + z - d) (ray x y N)).ncard =
    (fiber (((N+1 : ℕ) : ℤ) * (-rowStat x) + z - d) (ray x y (N+1))).ncard := by
  apply Set.ncard_congr (fun a _ => a + simple x)
  · intro a ha
    have hb := shift_bounds x y z N d hz hN ha
    obtain ⟨ha, hs, he⟩ := ha
    refine ⟨fun p => add_nonneg (ha p) (hb p).1, ?_, ?_⟩
    · simp only [Pi.add_apply, sum_add_distrib, hs, simple_mass hx, Nat.cast_add, Nat.cast_one]
      ring
    · funext i
      change ∑ p, (a p + simple x p) * rootCoord p i = _
      simp only [add_mul, sum_add_distrib]
      change flow a i + flow (simple x) i = _
      rw [he, simple_flow hx]
      simp only [ray, Nat.cast_add, Nat.cast_one]
      ring
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro a ha
    have hb := shift_bounds x y z (N+1) d hz (fun j => Nat.lt_succ_of_lt (hN j)) ha
    obtain ⟨ha, hs, he⟩ := ha
    refine ⟨a - simple x, ⟨fun p => sub_nonneg.mpr (hb p).2, ?_, ?_⟩, sub_add_cancel _ _⟩
    · simp only [Pi.sub_apply, sum_sub_distrib, hs, simple_mass hx, Nat.cast_add, Nat.cast_one]
      ring
    · funext i
      change ∑ p, (a p - simple x p) * rootCoord p i = _
      simp only [sub_mul, sum_sub_distrib]
      change flow a i - flow (simple x) i = _
      rw [he, simple_flow hx]
      simp only [ray, Nat.cast_add, Nat.cast_one]
      ring

lemma empty_of_large (x y : Fin n → ℤ) (t z : ℤ) (N d : ℕ)
    (ht : -rowStat x < t) (hz : -rowStat y ≤ z) (hd : d < N) :
    fiber (N * t + z - d) (ray x y N) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro a ⟨ha, hs, he⟩
  have h : 0 ≤ ∑ p, a p * gap p :=
    sum_nonneg fun p _ => mul_nonneg (ha p) (gap_nn p)
  rw [cost, he, hs, row_ray] at h
  have := mul_le_mul_of_nonneg_left (show -rowStat x + 1 ≤ t by omega)
    (Int.natCast_nonneg N)
  have hd' : (d : ℤ) < N := by omega
  linarith

lemma stable_term (x y : Fin n → ℤ) (t z : ℤ) (N d : ℕ)
    (hx : ∑ i, x i = 0) (ht : -rowStat x ≤ t) (hz : -rowStat y ≤ z)
    (hd : d < N) (hN : ∀ j, (cut y j).natAbs + d < N) :
    (fiber (N * t + z - d) (ray x y N)).ncard =
    (fiber (((N+1 : ℕ) : ℤ) * t + z - d) (ray x y (N+1))).ncard := by
  rcases ht.eq_or_lt with he | hl
  · subst t
    exact shift x y z N d hx hz hN
  · rw [empty_of_large x y t z N d hl hz hd,
      empty_of_large x y t z (N+1) d hl hz (Nat.lt_succ_of_lt hd)]

lemma row_sub (x y : Fin n → ℤ) :
    rowStat (fun i => x i - y i) = rowStat x - rowStat y := by
  simp only [rowStat, mul_sub, sum_sub_distrib]

lemma row_add (x y : Fin n → ℤ) :
    rowStat (fun i => x i + y i) = rowStat x + rowStat y := by
  simp only [rowStat, mul_add, sum_add_distrib]

lemma row_perm (x : Fin n → ℤ) (hx : Antitone x) (σ : Equiv.Perm (Fin n)) :
    rowStat x ≤ rowStat (fun i => x (σ i)) := by
  have hi : Monotone (fun i : Fin n => (i.val : ℤ)) := fun _ _ h => Int.ofNat_le.mpr h
  exact (hi.antivary hx).sum_mul_le_sum_mul_comp_perm (σ := σ)

def offset (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :=
  weylShift (σ i) - (v i + weylShift i)

def limit (v : Fin n → ℤ) : ℕ :=
  univ.sup fun σ : Equiv.Perm (Fin n) => univ.sup fun j => (cut (offset v σ) j).natAbs

lemma limit_bound (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (cut (offset v σ) j).natAbs ≤ limit v := by
  unfold limit
  refine le_trans ?_ (Finset.le_sup (f := fun τ : Equiv.Perm (Fin n) =>
    univ.sup fun i => (cut (offset v τ) i).natAbs) (mem_univ σ))
  exact Finset.le_sup (f := fun i => (cut (offset v σ) i).natAbs) (mem_univ j)

def graded (u v : Fin n → ℤ) (r : ℤ) (N d : ℕ) : ℤ :=
  let L := ray u (fun _ => 0) N
  let E := ray (fun _ => r) v N
  kostkaCoeff L E (rowStat E - rowStat L - d)

lemma graded_sum (u v : Fin n → ℤ) (r : ℤ) (N d : ℕ) :
    graded u v r N d =
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) *
    ((fiber (N * (rowStat (fun _ : Fin n => r) - rowStat u) + rowStat v - d)
      (ray (fun i => u (σ i) - r) (offset v σ) N)).ncard : ℤ) := by
  unfold graded
  rw [kostka_count]
  apply sum_congr rfl
  intro σ _
  have h0 : rowStat (fun _ : Fin n => (0 : ℤ)) = 0 := by simp [rowStat]
  rw [row_ray, row_ray, h0]
  have hm : (N : ℤ) * rowStat (fun _ : Fin n => r) + rowStat v -
      (N * rowStat u + 0) - d =
      N * (rowStat (fun _ : Fin n => r) - rowStat u) + rowStat v - d := by ring
  rw [hm]
  have he : (fun i => ray u (fun _ => 0) N (σ i) + weylShift (σ i) -
      (ray (fun _ => r) v N i + weylShift i)) =
      ray (fun i => u (σ i) - r) (offset v σ) N := by
    funext i
    simp only [ray, offset]
    ring
  rw [he]

lemma stable_graded (u v : Fin n → ℤ) (r : ℤ) (N d : ℕ)
    (hu : Antitone u) (hs : ∑ i, u i = r * n) (hd : limit v + d < N) :
    graded u v r N d = graded u v r (N+1) d := by
  rw [graded_sum, graded_sum]
  apply sum_congr rfl
  intro σ _
  congr 2
  apply stable_term
  · rw [sum_sub_distrib, Equiv.sum_comp σ u, hs]
    simp [mul_comm]
  · rw [row_sub]
    have := row_perm u hu σ
    omega
  · unfold offset
    rw [row_sub, row_add]
    have hs' : Antitone (@weylShift n) := by
      intro i j h
      unfold weylShift
      omega
    have := row_perm _ hs' σ
    omega
  · omega
  · intro j
    have := limit_bound v σ j
    omega

def center (mu : Fin n → ℕ) (r : ℕ) (k : ℤ) (i : Fin n) : ℤ :=
  (mu i : ℤ) - r + k

lemma spherical_graded (lam mu : Fin n → ℕ) (r : ℕ) (k : ℤ) (N d : ℕ) :
    sphericalCoeff lam mu r k N d =
    if ∃ i, ray (fun _ => (r : ℤ)) (center mu r k) N i < 0 then 0
    else graded (fun i => lam i) (center mu r k) r N d := by
  have he : (fun i => (mu i : ℤ) + ((N : ℤ) - 1) * r + k) =
      ray (fun _ => (r : ℤ)) (center mu r k) N := by
    funext i
    unfold ray center
    ring
  have hl : (fun i => (N : ℤ) * lam i) =
      ray (fun i => (lam i : ℤ)) (fun _ => 0) N := by
    funext i
    simp [ray]
  unfold sphericalCoeff graded
  have hei (i : Fin n) : (mu i : ℤ) + ((N : ℤ) - 1) * r + k =
      ray (fun _ => (r : ℤ)) (center mu r k) N i := congrFun he i
  simp only [hl, hei]

lemma negative_iff (mu : Fin n → ℕ) (r : ℕ) (k : ℤ) (N : ℕ)
    (hN : r + k.natAbs ≤ N) :
    (∃ i, ray (fun _ => (r : ℤ)) (center mu r k) N i < 0) ↔
    ∃ i, ray (fun _ => (r : ℤ)) (center mu r k) (N+1) i < 0 := by
  by_cases hr : r = 0
  · simp [hr, ray]
  have aux (m : ℕ) (h : N ≤ m) (i : Fin n) :
      0 ≤ ray (fun _ => (r : ℤ)) (center mu r k) m i := by
    simp only [ray, center]
    have := le_mul_of_one_le_right (Int.natCast_nonneg m) (show (1 : ℤ) ≤ r by omega)
    omega
  exact iff_of_false (not_exists.mpr fun i => not_lt.mpr (aux N le_rfl i))
    (not_exists.mpr fun i => not_lt.mpr (aux (N+1) (Nat.le_succ N) i))

theorem stable_low (lam mu : Fin n → ℕ) (r : ℕ) (k : ℤ) (N d : ℕ)
    (hl : Antitone lam) (hs : ∑ i, lam i = r * n)
    (hN : r + k.natAbs ≤ N) (hd : limit (center mu r k) + d < N) :
    sphericalCoeff lam mu r k N d = sphericalCoeff lam mu r k (N+1) d := by
  simp only [spherical_graded, negative_iff mu r k N hN]
  split
  · rfl
  · apply stable_graded _ _ _ _ _ _ _ hd
    · intro i j h
      exact Int.ofNat_le.mpr (hl h)
    · simp only [← Nat.cast_sum, hs, Nat.cast_mul]

theorem constant (lam mu : Fin n → ℕ) (r : ℕ) (k : ℤ) (N d : ℕ)
    (hl : ∀ i, lam i = r) (hN : r + k.natAbs ≤ N) :
    sphericalCoeff lam mu r k N d = sphericalCoeff lam mu r k (N+1) d := by
  have h (v : Fin n → ℤ) (m : ℕ) : ray (fun _ => 0) v m = v := by
    funext i
    simp [ray]
  simp only [spherical_graded, negative_iff mu r k N hN, graded_sum, hl, sub_self, mul_zero,
    zero_add, h]

lemma cut_nonneg {b : Fin n → ℤ} (h : Antitone b) (hs : ∑ i, b i = 0) (j : Fin n) :
    0 ≤ cut b j := by
  by_cases hj : 0 ≤ b j
  · exact sum_nonneg fun i hi => le_trans hj (h (mem_Iic.mp hi))
  have hc : ∑ i ∈ (Iic j)ᶜ, b i ≤ 0 := by
    apply sum_nonpos
    intro i hi
    simp only [mem_compl, mem_Iic, not_le] at hi
    exact le_trans (h hi.le) (le_of_not_ge hj)
  have := sum_add_sum_compl (Iic j) b
  unfold cut
  omega

lemma top_fiber {b : Fin n → ℤ} (h : Antitone b) (hs : ∑ i, b i = 0) :
    fiber (-rowStat b) b = {simple b} := by
  ext a
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha, hm, he⟩
    have hz := cost a
    rw [hm, he, sub_self] at hz
    funext p
    unfold simple
    split
    · rename_i hp
      have hc := (cut_bound ha p hp).2
      rw [hm, he, sub_self, add_zero] at hc
      refine le_antisymm ?_ hc
      rw [← he, cut_flow]
      let f := fun q : PositiveRoot n => if q.val.1 ≤ p.val.1 ∧ p.val.1 < q.val.2 then a q else 0
      have hle := single_le_sum (f := f) (fun q _ => by unfold f; split <;> simp [ha]) (mem_univ p)
      simpa only [f, le_refl, p.property, and_self, if_true] using hle
    · rename_i hp
      have hle := single_le_sum (f := fun q => a q * gap q)
        (fun q _ => mul_nonneg (ha q) (gap_nn q)) (mem_univ p)
      rw [hz] at hle
      exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg (ha p) (gap_nn p)))).resolve_right hp
  · rintro rfl
    refine ⟨fun p => ?_, simple_mass hs, simple_flow hs⟩
    unfold simple
    split
    · exact cut_nonneg h hs _
    · exact le_rfl

lemma weyl_strict (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    rowStat (@weylShift n) < rowStat (fun i => weylShift (σ i)) := by
  have hs : Antitone (@weylShift n) := by
    intro i j h
    unfold weylShift
    omega
  refine (row_perm _ hs σ).lt_of_ne ?_
  intro he
  have hi : StrictMono (fun i : Fin n => (i.val : ℤ)) := fun _ _ h => Int.ofNat_lt.mpr h
  have ha := ((hi.monotone.antivary hs).sum_mul_eq_sum_mul_comp_perm_iff
    (σ := σ)).mp he.symm
  have hm := hi.trans_antivary ha.symm
  have h : StrictMono σ := by
    intro i j hij
    have hc := hm hij.le
    simp only [Function.comp_apply, weylShift] at hc
    exact lt_of_le_of_ne (by omega) (σ.injective.ne hij.ne)
  exact hσ (Equiv.ext fun _ => h.apply_eq)

lemma top (L : Fin n → ℤ) (r : ℤ) (hL : Antitone L) (hs : ∑ i, L i = r * n) :
    kostkaCoeff L (fun _ => r) (rowStat (fun _ : Fin n => r) - rowStat L) = 1 := by
  rw [kostka_count, sum_eq_single 1]
  · have he : (fun i => L ((1 : Equiv.Perm (Fin n)) i) +
        weylShift ((1 : Equiv.Perm (Fin n)) i) - (r + weylShift i)) =
        (fun i => L i - r) := by
      funext i
      simp
    have hb : Antitone (fun i => L i - r) := fun _ _ h => sub_le_sub (hL h) le_rfl
    have hz : ∑ i, (L i - r) = 0 := by
      rw [sum_sub_distrib, hs]
      simp [mul_comm]
    have hm : rowStat (fun _ : Fin n => r) - rowStat L =
        -rowStat (fun i => L i - r) := by rw [row_sub]; omega
    rw [he, hm, top_fiber hb hz]
    simp
  · intro σ _ hσ
    have he : fiber (rowStat (fun _ : Fin n => r) - rowStat L)
        (fun i => L (σ i) + weylShift (σ i) - (r + weylShift i)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro a ⟨ha, hm, hf⟩
      have hc : 0 ≤ ∑ p, a p * gap p :=
        sum_nonneg fun p _ => mul_nonneg (ha p) (gap_nn p)
      rw [cost, hm, hf, row_sub, row_add, row_add] at hc
      have := row_perm L hL σ
      have := weyl_strict σ hσ
      omega
    simp [he]
  · simp

open Polynomial

/-- A polynomial model for the weight spaces. The polynomials represent
orbits of a one-parameter unipotent subgroup. -/
structure Model (n : ℕ) (K : Type) [Field K] [Algebra ℂ K] where
  orbit : (Fin n → ℤ) → (Fin n → ℤ) → Set (Polynomial K)
  product : ∀ {L E L' E' p q}, p ∈ orbit L E → q ∈ orbit L' E' →
    p * q ∈ orbit (L + L') (E + E')
  layer : (Fin n → ℤ) → (Fin n → ℤ) → ℤ → Submodule ℂ K
  finite : ∀ L E m, Module.Finite ℂ (layer L E m)
  leading : ∀ {L E m x}, x ≠ 0 → (x ∈ layer L E m ↔
    ∃ p ∈ orbit L E, (p.natDegree : ℤ) = m ∧ p.leadingCoeff = x)
  dimension : ∀ {L E}, Antitone L → Antitone E → ∀ m,
    kostkaCoeff L E m = (Module.finrank ℂ (layer L E m) : ℤ)

variable {K : Type} [Field K] [Algebra ℂ K]

lemma Model.mul_mem (M : Model n K) {L E L' E' : Fin n → ℤ} {m m' : ℤ} {x y : K}
    (hx : x ∈ M.layer L E m) (hy : y ∈ M.layer L' E' m') :
    x * y ∈ M.layer (L + L') (E + E') (m + m') := by
  by_cases h : x * y = 0
  · rw [h]
    exact Submodule.zero_mem _
  obtain ⟨p, hp, hm, hx'⟩ := (M.leading (left_ne_zero_of_mul h)).mp hx
  obtain ⟨q, hq, hm', hy'⟩ := (M.leading (right_ne_zero_of_mul h)).mp hy
  have hp' : p ≠ 0 := by
    intro he
    subst p
    simp [← hx'] at h
  have hq' : q ≠ 0 := by
    intro he
    subst q
    simp [← hy'] at h
  apply (M.leading h).mpr
  refine ⟨p*q, M.product hp hq, ?_, ?_⟩
  · rw [natDegree_mul hp' hq', Nat.cast_add, hm, hm']
  · rw [leadingCoeff_mul, hx', hy']

lemma Model.mono (M : Model n K) (L E U : Fin n → ℤ) (r m : ℤ)
    (hL : Antitone L) (hE : Antitone E) (hU : Antitone U)
    (hs : ∑ i, U i = r * n) :
    kostkaCoeff L E m ≤ kostkaCoeff (L + U) (E + fun _ => r)
      (m + (rowStat (fun _ : Fin n => r) - rowStat U)) := by
  let R : Fin n → ℤ := fun _ => r
  let t := rowStat R - rowStat U
  have hr : Antitone R := fun _ _ _ => le_rfl
  have htop : kostkaCoeff U R t = 1 := top U r hU hs
  rw [M.dimension hU hr] at htop
  let _ := M.finite U R t
  have hpos : 0 < Module.finrank ℂ (M.layer U R t) := by omega
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hy' : (y : K) ≠ 0 := fun h => hy (Subtype.ext h)
  let f : M.layer L E m →ₗ[ℂ] M.layer (L + U) (E + R) (m + t) :=
    { toFun := fun x => ⟨(x : K) * y, M.mul_mem x.property y.property⟩
      map_add' := fun a b => Subtype.ext (add_mul (a : K) (b : K) (y : K))
      map_smul' := fun c x => Subtype.ext (smul_mul_assoc c (x : K) (y : K)) }
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (mul_right_cancel₀ hy' (congrArg Subtype.val he))
  let _ := M.finite (L + U) (E + R) (m + t)
  have h₁ : Antitone (L + U) := fun _ _ h => add_le_add (hL h) (hU h)
  have h₂ : Antitone (E + R) := fun _ _ h => add_le_add (hE h) (hr h)
  rw [M.dimension hL hE, M.dimension h₁ h₂]
  exact Int.ofNat_le.mpr (LinearMap.finrank_le_finrank_of_injective hf)

lemma Model.graded_mono (M : Model n K) (u v : Fin n → ℤ) (r : ℤ)
    (hu : Antitone u) (hv : Antitone v) (hs : ∑ i, u i = r * n) (N d : ℕ) :
    graded u v r N d ≤ graded u v r (N+1) d := by
  let L := ray u (fun _ => 0) N
  let E := ray (fun _ => r) v N
  let R : Fin n → ℤ := fun _ => r
  have hL : Antitone L := by
    intro i j h
    simp only [L, ray, add_zero]
    exact mul_le_mul_of_nonneg_left (hu h) (Int.natCast_nonneg N)
  have hE : Antitone E := fun _ _ h => add_le_add le_rfl (hv h)
  have hl : ray u (fun _ => 0) (N+1) = L + u := by
    funext i
    simp [L, ray, add_mul]
  have he : ray R v (N+1) = E + R := by
    funext i
    simp [E, R, ray, add_mul, add_right_comm]
  have hm : rowStat (E + R) - rowStat (L + u) - d =
      rowStat E - rowStat L - d + (rowStat R - rowStat u) := by
    change rowStat (fun i => E i + R i) - rowStat (fun i => L i + u i) - d = _
    rw [row_add, row_add]
    ring
  unfold graded
  change kostkaCoeff L E _ ≤ kostkaCoeff (ray u (fun _ => 0) (N+1)) (ray R v (N+1))
    (rowStat (ray R v (N+1)) - rowStat (ray u (fun _ => 0) (N+1)) - d)
  rw [hl, he, hm]
  exact M.mono L E u r _ hL hE hu hs

theorem Model.spherical_mono (M : Model n K) (lam mu : Fin n → ℕ)
    (hl : Antitone lam) (hm : Antitone mu) (r : ℕ) (k : ℤ)
    (hs : ∑ i, lam i = r * n) (N d : ℕ) :
    sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N+1) d := by
  let u : Fin n → ℤ := fun i => lam i
  let v := center mu r k
  have hu : Antitone u := fun _ _ h => Int.ofNat_le.mpr (hl h)
  have hv : Antitone v := by
    intro i j h
    have := hm h
    simp only [v, center]
    omega
  have hs' : ∑ i, u i = (r : ℤ) * n := by simp only [u, ← Nat.cast_sum, hs, Nat.cast_mul]
  have hn (m : ℕ) : 0 ≤ graded u v r m d := by
    have hL : Antitone (ray u (fun _ => 0) m) :=
      fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (hu h) (Int.natCast_nonneg m)) le_rfl
    have hE : Antitone (ray (fun _ => (r : ℤ)) v m) := fun _ _ h => add_le_add le_rfl (hv h)
    unfold graded
    rw [M.dimension hL hE]
    exact Int.natCast_nonneg _
  rw [spherical_graded, spherical_graded]
  split
  · split
    · exact le_rfl
    · exact hn _
  · rename_i h
    split
    · rename_i he
      obtain ⟨i, hi⟩ := he
      apply False.elim
      apply h
      refine ⟨i, ?_⟩
      simp only [ray, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hi ⊢
      omega
    · exact M.graded_mono u v r hu hv hs' N d

end Stretch

open OMA.S_mo_496091 Finset Equiv

namespace Stretch

def a01 : PositiveRoot 3 := ⟨(0,1), by decide⟩
def a02 : PositiveRoot 3 := ⟨(0,2), by decide⟩
def a12 : PositiveRoot 3 := ⟨(1,2), by decide⟩

lemma roots3 : (univ : Finset (PositiveRoot 3)) = {a01, a02, a12} := by
  ext p
  revert p
  decide

lemma sum3 (a : PositiveRoot 3 → ℤ) : ∑ p, a p = a a01 + a a02 + a a12 := by
  rw [roots3, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

lemma mem3 (b : Fin 3 → ℤ) (m : ℤ) (hs : b 0 + b 1 + b 2 = 0) (a : PositiveRoot 3 → ℤ) :
    a ∈ fiber m b ↔ (0 ≤ m + b 2 ∧ 0 ≤ b 0 - b 2 - m ∧ 0 ≤ m - b 0) ∧
      (a a01 = m + b 2 ∧ a a02 = b 0 - b 2 - m ∧ a a12 = m - b 0) := by
  have h0 : flow a 0 = a a01 + a a02 := by
    rw [flow, sum3]
    simp [rootCoord, a01, a02, a12]
  have h1 : flow a 1 = a a12 - a a01 := by
    rw [flow, sum3]
    simp [rootCoord, a01, a02, a12]
    ring
  have h2 : flow a 2 = -a a02 - a a12 := by
    rw [flow, sum3]
    simp [rootCoord, a01, a02, a12, sub_eq_add_neg]
  constructor
  · rintro ⟨h, hm, he⟩
    rw [he] at h0 h2
    rw [sum3] at hm
    have := h a01
    have := h a02
    have := h a12
    omega
  · rintro ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩
    refine ⟨?_, by rw [sum3]; omega, ?_⟩
    · intro p
      have hp := mem_univ p
      rw [roots3, mem_insert, mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> omega
    · funext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega

lemma card3 (b : Fin 3 → ℤ) (m : ℤ) (hs : b 0 + b 1 + b 2 = 0) :
    ((fiber m b).ncard : ℤ) =
      if 0 ≤ m + b 2 ∧ 0 ≤ b 0 - b 2 - m ∧ 0 ≤ m - b 0 then 1 else 0 := by
  split
  · rename_i h
    let a : PositiveRoot 3 → ℤ := fun p =>
      if p = a01 then m + b 2 else if p = a02 then b 0 - b 2 - m else m - b 0
    have he : fiber m b = {a} := by
      ext c
      rw [mem3 _ _ hs, Set.mem_singleton_iff, and_iff_right h]
      have h₁ : a01 ≠ a02 := by decide
      have h₂ : a01 ≠ a12 := by decide
      have h₃ : a02 ≠ a12 := by decide
      constructor
      · rintro ⟨hc₁,hc₂,hc₃⟩
        funext p
        have hp := mem_univ p
        rw [roots3, mem_insert, mem_insert, mem_singleton] at hp
        rcases hp with rfl|rfl|rfl <;> simp [a, h₁.symm, h₂.symm, h₃.symm, hc₁, hc₂, hc₃]
      · rintro rfl
        simp [a, h₁.symm, h₂.symm, h₃.symm]
    simp [he]
  · rename_i h
    have he : fiber m b = ∅ := Set.eq_empty_of_forall_notMem fun a ha =>
      h ((mem3 _ _ hs a).mp ha).1
    simp [he]

def s01 : Perm (Fin 3) := swap 0 1
def s12 : Perm (Fin 3) := swap 1 2

lemma perm3 (σ : Perm (Fin 3)) (h : σ ∉ ({1, s01, s12} : Finset (Perm (Fin 3)))) :
    σ 0 = 2 ∨ σ 2 = 0 := by
  by_contra! hc
  have h01 := σ.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h12 := σ.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have h02 := σ.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  apply h
  rw [mem_insert, mem_insert, mem_singleton]
  by_cases h0 : σ 0 = 0
  · by_cases h1 : σ 1 = 1
    · left
      ext i
      fin_cases i <;> simp <;> omega
    · right; right
      ext i
      fin_cases i <;> simp [s12, swap_apply_def] <;> omega
  · right; left
    ext i
    fin_cases i <;> simp [s01, swap_apply_def] <;> omega

def test3 (m x y : ℤ) : ℤ :=
  if 0 ≤ m + y ∧ 0 ≤ x - y - m ∧ 0 ≤ m - x then 1 else 0

lemma test3_sum (L E : Fin 3 → ℤ) (m : ℤ) (hs : ∑ i, L i = ∑ i, E i)
    (σ : Perm (Fin 3)) :
    ((fiber m (fun i => L (σ i) + weylShift (σ i) - (E i + weylShift i))).ncard : ℤ) =
    test3 m (L (σ 0) + weylShift (σ 0) - (E 0 + weylShift (0 : Fin 3)))
      (L (σ 2) + weylShift (σ 2) - (E 2 + weylShift (2 : Fin 3))) := by
  apply card3
  have e : ∑ i, (L (σ i) + weylShift (σ i) - (E i + weylShift i)) = 0 := by
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ L,
      Equiv.sum_comp σ weylShift, hs, sub_self]
  simpa only [Fin.sum_univ_three, add_assoc] using e

lemma arithmetic3 (a b c x y z m d : ℤ) (hab : b ≤ a) (hbc : c ≤ b)
    (hxy : y ≤ x) (hyz : z ≤ y) (hs : a+b+c = x+y+z)
    (hd : 0 ≤ d) (hm : m = y+2*z-(b+2*c)-d) :
    test3 m (a-x) (c-z) - test3 m (b-x-1) (c-z) - test3 m (a-x) (b-z+1) =
    if d ≤ a-x ∧ d ≤ z-c ∧ d ≤ a-b ∧ d ≤ b-c then 1 else 0 := by
  unfold test3
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma kostka3 (L E : Fin 3 → ℤ) (d : ℕ) (hl : Antitone L) (he : Antitone E)
    (hs : ∑ i, L i = ∑ i, E i) :
    kostkaCoeff L E (rowStat E - rowStat L - d) =
      if (d : ℤ) ≤ L 0 - E 0 ∧ (d : ℤ) ≤ E 2 - L 2 ∧
        (d : ℤ) ≤ L 0 - L 1 ∧ (d : ℤ) ≤ L 1 - L 2 then 1 else 0 := by
  have hl₀ := hl (show (0 : Fin 3) ≤ 1 by decide)
  have hl₁ := hl (show (1 : Fin 3) ≤ 2 by decide)
  have he₀ := he (show (0 : Fin 3) ≤ 1 by decide)
  have he₁ := he (show (1 : Fin 3) ≤ 2 by decide)
  have ht := hs
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at ht
  rw [kostka_count]
  simp only [test3_sum L E _ hs]
  rw [← sum_subset (subset_univ ({1,s01,s12} : Finset (Perm (Fin 3))))]
  · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have h₁ : Perm.sign s01 = -1 := Perm.sign_swap (by decide)
    have h₂ : Perm.sign s12 = -1 := Perm.sign_swap (by decide)
    have e₁ : s01 0 = 1 := by decide
    have e₂ : s01 2 = 2 := by decide
    have e₃ : s12 0 = 0 := by decide
    have e₄ : s12 2 = 1 := by decide
    simp only [Perm.sign_one, h₁, h₂, e₁, e₂, e₃, e₄, Perm.one_apply,
      Units.val_neg, Units.val_one, one_mul, neg_mul, add_sub_add_right_eq_sub]
    have e₅ : L 1 + weylShift (1 : Fin 3) - (E 0 + weylShift (0 : Fin 3)) = L 1 - E 0 - 1 := by
      norm_num [weylShift]; ring
    have e₆ : L 1 + weylShift (1 : Fin 3) - (E 2 + weylShift (2 : Fin 3)) = L 1 - E 2 + 1 := by
      norm_num [weylShift]; ring
    rw [e₅, e₆, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
    apply arithmetic3 _ _ _ _ _ _ _ _ hl₀ hl₁ he₀ he₁ ht (Int.natCast_nonneg d)
    simp [rowStat, Fin.sum_univ_three]
  · intro σ _ hσ
    apply mul_eq_zero.mpr
    right
    unfold test3
    apply if_neg
    rcases perm3 σ hσ with h|h
    · rw [h]
      norm_num [weylShift]
      omega
    · rw [h]
      norm_num [weylShift]
      omega

lemma kostka2 (L E : Fin 2 → ℤ) (d : ℕ) (hl : Antitone L) (he : Antitone E)
    (hs : ∑ i, L i = ∑ i, E i) :
    kostkaCoeff L E (rowStat E - rowStat L - d) =
      if d = 0 ∧ E 0 ≤ L 0 then 1 else 0 := by
  have hl' := hl (show (0 : Fin 2) ≤ 1 by decide)
  have he' := he (show (0 : Fin 2) ≤ 1 by decide)
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hs
  rw [kostka_count, sum_eq_single 1]
  · have hb : Antitone (fun i => L i - E i) ↔ E 0 ≤ L 0 := by
      constructor
      · intro h
        have h' := h (show (0 : Fin 2) ≤ 1 by decide)
        dsimp at h'
        omega
      · intro h i j hij
        fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta] at * <;> omega
    have hz : ∑ i, (L i - E i) = 0 := by
      rw [Fin.sum_univ_two]
      omega
    have hw : (fun i => L ((1 : Perm (Fin 2)) i) + weylShift ((1 : Perm (Fin 2)) i)
        - (E i + weylShift i)) = (fun i => L i - E i) := by
      funext i
      simp
    rw [hw]
    split
    · rename_i h
      have hm : rowStat E - rowStat L - d = -rowStat (fun i => L i - E i) := by
        rw [row_sub, h.1, Nat.cast_zero]
        omega
      rw [hm, top_fiber (hb.mpr h.2) hz]
      simp
    · rename_i h
      have hzero : fiber (rowStat E - rowStat L - d) (fun i => L i - E i) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro a ⟨ha, hm, hf⟩
        have hc := cost a
        have hg (p : PositiveRoot 2) : gap p = 0 := by
          have := p.property
          unfold gap
          omega
        simp only [hg, mul_zero, sum_const_zero, hf, row_sub, hm] at hc
        have heq : flow a 0 = L 0 - E 0 := congrFun hf 0
        have hn : 0 ≤ flow a 0 := by
          apply sum_nonneg
          intro p _
          have := p.property
          have h' : p.val.1 = 0 := by omega
          have h'' : p.val.2 ≠ 0 := by omega
          simp [rootCoord, h', h'', ha]
        omega
      simp [hzero]
  · intro σ _ hσ
    have h0 : σ 0 = 1 := by
      by_contra h
      have := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
      apply hσ
      ext i
      fin_cases i <;> simp <;> omega
    have hb : fiber (rowStat E - rowStat L - d)
        (fun i => L (σ i) + weylShift (σ i) - (E i + weylShift i)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro a ⟨ha, _, hf⟩
      have hn : 0 ≤ flow a 0 := by
        apply sum_nonneg
        intro p _
        have := p.property
        have h' : p.val.1 = 0 := by omega
        have h'' : p.val.2 ≠ 0 := by omega
        simp [rootCoord, h', h'', ha]
      simp only [hf, h0] at hn
      norm_num [weylShift] at hn
      omega
    simp [hb]
  · simp

lemma step_small {n : ℕ} (hn : n = 2 ∨ n = 3) (L E U : Fin n → ℤ) (r : ℤ) (d : ℕ)
    (hl : Antitone L) (he : Antitone E) (hu : Antitone U)
    (hs : ∑ i, L i = ∑ i, E i) (hr : ∑ i, U i = r * n) :
    kostkaCoeff L E (rowStat E - rowStat L - d) ≤
    kostkaCoeff (L + U) (E + fun _ => r)
      (rowStat (E + fun _ => r) - rowStat (L + U) - d) := by
  have hl' : Antitone (L + U) := fun _ _ h => add_le_add (hl h) (hu h)
  have he' : Antitone (E + fun _ => r) := fun _ _ h => add_le_add (he h) le_rfl
  have hs' : ∑ i, (L + U) i = ∑ i, (E + (fun _ : Fin n => r)) i := by
    simp only [Pi.add_apply, sum_add_distrib, hs, hr, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm]
  rcases hn with rfl|rfl
  · rw [kostka2 _ _ d hl he hs, kostka2 _ _ d hl' he' hs']
    have h := hu (show (0 : Fin 2) ≤ 1 by decide)
    norm_num [Fin.sum_univ_two] at hr
    simp only [Pi.add_apply]
    split_ifs <;> omega
  · rw [kostka3 _ _ d hl he hs, kostka3 _ _ d hl' he' hs']
    have h₁ := hu (show (0 : Fin 3) ≤ 1 by decide)
    have h₂ := hu (show (1 : Fin 3) ≤ 2 by decide)
    norm_num [Fin.sum_univ_three] at hr
    simp only [Pi.add_apply]
    split_ifs <;> omega

theorem small {n : ℕ} (hn : 0 < n) (hn' : n ≤ 3) (lam mu : Fin n → ℕ)
    (hl : Antitone lam) (hm : Antitone mu) (r : ℕ) (k : ℤ)
    (hs : ∑ i, lam i = r * n)
    (hk : (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ d : ℕ,
      sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N+1) d := by
  refine ⟨r + k.natAbs + 1, by omega, ?_⟩
  intro N hN d
  have hN' : r + k.natAbs ≤ N := by omega
  by_cases h1 : n = 1
  · subst n
    apply le_of_eq
    apply constant _ _ _ _ _ _ _ hN'
    intro i
    fin_cases i
    simpa using hs
  have hn'' : n = 2 ∨ n = 3 := by omega
  simp only [spherical_graded, negative_iff mu r k N hN']
  split
  · exact le_rfl
  let U : Fin n → ℤ := fun i => lam i
  let L := ray U (fun _ => 0) N
  let R : Fin n → ℤ := fun _ => r
  let E := ray R (center mu r k) N
  have hU : Antitone U := fun _ _ h => Int.ofNat_le.mpr (hl h)
  have hL : Antitone L := fun _ _ h => add_le_add
    (mul_le_mul_of_nonneg_left (hU h) (Int.natCast_nonneg N)) le_rfl
  have hE : Antitone E := by
    intro i j h
    have := hm h
    simp only [E, R, ray, center]
    omega
  have hr : ∑ i, U i = (r : ℤ) * n := by simp only [U, ← Nat.cast_sum, hs, Nat.cast_mul]
  have hsum : ∑ i, L i = ∑ i, E i := by
    change ∑ i, U i - ∑ i, (mu i : ℤ) = k * n at hk
    simp only [L, E, R, ray, center, add_zero, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hr] at hk ⊢
    linear_combination hk
  have hl' : ray U (fun _ => 0) (N+1) = L + U := by
    funext i
    simp [L, ray, add_mul]
  have he' : ray R (center mu r k) (N+1) = E + R := by
    funext i
    simp [E, ray, add_mul, add_right_comm]
  change graded U (center mu r k) r N d ≤ graded U (center mu r k) r (N+1) d
  unfold graded
  rw [hl', he']
  exact step_small hn'' L E U r d hL hE hU hsum hr

end Stretch

open Polynomial OMA.S_mo_496091

namespace Stretch

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The degree filtration, with zero as the only element at negative indices. -/
def stage (P : Submodule ℂ (Polynomial K)) (m : ℤ) : Submodule ℂ (Polynomial K) where
  carrier := {p | p ∈ P ∧ ∀ j : ℕ, m < j → p.coeff j = 0}
  zero_mem' := ⟨P.zero_mem, fun _ _ => coeff_zero _⟩
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    exact ⟨P.add_mem hp hq, fun j hj => by rw [coeff_add, hp' j hj, hq' j hj, zero_add]⟩
  smul_mem' := by
    rintro c p ⟨hp, hp'⟩
    exact ⟨P.smul_mem c hp, fun j hj => by rw [coeff_smul, hp' j hj, smul_zero]⟩

def extract (P : Submodule ℂ (Polynomial K)) (m : ℤ) : stage P m →ₗ[ℂ] K where
  toFun p := p.val.coeff m.toNat
  map_add' p q := coeff_add p.val q.val _
  map_smul' c p := coeff_smul c p.val _

lemma extract_iff (P : Submodule ℂ (Polynomial K)) (m : ℤ) (x : K) (hx : x ≠ 0) :
    x ∈ LinearMap.range (extract P m) ↔
    ∃ p ∈ P, (p.natDegree : ℤ) = m ∧ p.leadingCoeff = x := by
  constructor
  · rintro ⟨⟨p, hp, hp'⟩, he⟩
    change p.coeff m.toNat = x at he
    have hc : p.coeff m.toNat ≠ 0 := he ▸ hx
    have h1 : m.toNat ≤ p.natDegree := le_natDegree_of_ne_zero hc
    have h2 : (p.natDegree : ℤ) ≤ m := by
      by_contra! h
      have hz : p.leadingCoeff = 0 := hp' _ h
      rw [leadingCoeff_eq_zero.mp hz, coeff_zero] at hc
      exact hc rfl
    refine ⟨p, hp, by omega, ?_⟩
    rw [leadingCoeff, show p.natDegree = m.toNat by omega, he]
  · rintro ⟨p, hp, hm, rfl⟩
    refine ⟨⟨p, hp, fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)⟩, ?_⟩
    change p.coeff m.toNat = _
    rw [show m.toNat = p.natDegree by omega, coeff_natDegree]

def previous (P : Submodule ℂ (Polynomial K)) (m : ℤ) :
    LinearMap.ker (extract P m) ≃ₗ[ℂ] stage P (m-1) where
  toFun p := ⟨p.val.val, p.val.property.1, by
    intro j hj
    by_cases h : m < j
    · exact p.val.property.2 j h
    · rw [show j = m.toNat by omega]
      exact (LinearMap.mem_ker.mp p.property)⟩
  invFun p := ⟨⟨p.val, p.property.1, fun j hj => p.property.2 j (by omega)⟩,
    LinearMap.mem_ker.mpr (p.property.2 m.toNat (by omega))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma jump (P : Submodule ℂ (Polynomial K)) (m : ℤ)
    [Module.Finite ℂ (stage P m)] :
    (Module.finrank ℂ (LinearMap.range (extract P m)) : ℤ) =
      (Module.finrank ℂ (stage P m) : ℤ) - Module.finrank ℂ (stage P (m-1)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (extract P m)
  rw [(previous P m).finrank_eq] at h
  omega

/-- The representation-theoretic input, expressed using polynomial subspaces
and the dimensions of their degree filtrations. -/
structure OrbitSpaces (n : ℕ) (K : Type) [Field K] [Algebra ℂ K] where
  space : (Fin n → ℤ) → (Fin n → ℤ) → Submodule ℂ (Polynomial K)
  product : ∀ {L E L' E' p q}, p ∈ space L E → q ∈ space L' E' →
    p * q ∈ space (L + L') (E + E')
  finite : ∀ L E m, Module.Finite ℂ (stage (space L E) m)
  formula : ∀ {L E}, Antitone L → Antitone E → ∀ m, kostkaCoeff L E m =
    (Module.finrank ℂ (stage (space L E) m) : ℤ) -
      Module.finrank ℂ (stage (space L E) (m-1))

variable {n : ℕ}

noncomputable def OrbitSpaces.model (O : OrbitSpaces n K) : Model n K where
  orbit L E := O.space L E
  product := fun hp hq => O.product hp hq
  layer L E m := LinearMap.range (extract (O.space L E) m)
  finite L E m := by
    let _ := O.finite L E m
    exact Module.Finite.range _
  leading := fun {L E m x} hx => extract_iff (O.space L E) m x hx
  dimension := by
    intro L E hL hE m
    let _ := O.finite L E m
    exact (O.formula hL hE m).trans (jump (O.space L E) m).symm

theorem sufficient
    (H : ∀ n : ℕ, 4 ≤ n → ∃ (K : Type) (_f : Field K) (_a : Algebra ℂ K),
      Nonempty (OrbitSpaces n K)) :
    type_of% @OMA.S_mo_496091.main := by
  intro n hn lam mu hl hm r k hs hk
  by_cases h : n ≤ 3
  · exact small hn h lam mu hl hm r k hs hk
  obtain ⟨K, hK, hA, ⟨O⟩⟩ := H n (by omega)
  exact ⟨1, le_rfl, fun N _ d => O.model.spherical_mono lam mu hl hm r k hs N d⟩

end Stretch

open OMA.S_mo_496091

namespace Stretch

variable {n : ℕ}

def slope (lam : Fin n → ℕ) (r : ℕ) : ℤ :=
  rowStat (fun _ : Fin n => (r : ℤ)) - rowStat (fun i => lam i)

lemma slope_nonneg (lam : Fin n → ℕ) (r : ℕ) (hl : Antitone lam)
    (hs : ∑ i, lam i = r * n) : 0 ≤ slope lam r := by
  have ht := top (fun i => (lam i : ℤ)) r (fun _ _ h => Int.ofNat_le.mpr (hl h))
    (by simp only [← Nat.cast_sum, hs, Nat.cast_mul])
  by_contra! h
  unfold slope at h
  unfold kostkaCoeff at ht
  rw [if_pos h] at ht
  contradiction

lemma zero_above (lam mu : Fin n → ℕ) (r : ℕ) (k : ℤ) (N d : ℕ)
    (hd : (N : ℤ) * slope lam r + rowStat (center mu r k) < d) :
    sphericalCoeff lam mu r k N d = 0 := by
  rw [spherical_graded]
  split
  · rfl
  unfold graded
  rw [kostkaCoeff, row_ray, row_ray]
  apply if_pos
  have h0 : rowStat (fun _ : Fin n => (0 : ℤ)) = 0 := by simp [rowStat]
  unfold slope at hd
  rw [h0]
  linarith

/-- The outstanding range after removing the constant case, the first three
ranks, the stable low degrees and the degrees beyond the support. -/
def Remaining : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ lam mu : Fin n → ℕ, Antitone lam → Antitone mu →
    ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * n →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n →
      (∃ i, lam i ≠ r) →
      ∃ B : ℕ, ∀ N ≥ B, ∀ d : ℕ, N ≤ limit (center mu r k) + d →
        (d : ℤ) ≤ ((N+1 : ℕ) : ℤ) * slope lam r + rowStat (center mu r k) →
        sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N+1) d

theorem of_remaining (h : Remaining) : type_of% @OMA.S_mo_496091.main := by
  intro n hn lam mu hl hm r k hs hk
  by_cases hsmall : n ≤ 3
  · exact small hn hsmall lam mu hl hm r k hs hk
  by_cases hc : ∀ i, lam i = r
  · exact ⟨r + k.natAbs + 1, by omega,
      fun N hN d => le_of_eq (constant lam mu r k N d hc (by omega))⟩
  obtain ⟨B, hB⟩ := h n (by omega) lam mu hl hm r k hs hk (not_forall.mp hc)
  refine ⟨B + r + k.natAbs + 1, by omega, ?_⟩
  intro N hN d
  by_cases hd : limit (center mu r k) + d < N
  · exact le_of_eq (stable_low lam mu r k N d hl hs (by omega) hd)
  by_cases hm' : (d : ℤ) ≤ ((N+1 : ℕ) : ℤ) * slope lam r + rowStat (center mu r k)
  · exact hB N (by omega) d (by omega) hm'
  have hpos := slope_nonneg lam r hl hs
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hm'
  rw [zero_above lam mu r k N d (by omega), zero_above lam mu r k (N+1) d
    (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; omega)]

end Stretch

end

section

/-!
# Flag minors and the vertical Pieri recurrence

The unsigned part of the recurrence reindexes the alternating root counts.
The degree shift comes from reflecting flows that avoid a simple root.
The final section proves the recurrence for the flag-minor spaces.
-/

open OMA.S_mo_496091 Finset Polynomial
open scoped Pointwise

noncomputable section
namespace Stretch.Flag

variable {n : ℕ}

abbrev Coord (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ
abbrev FieldOf (n : ℕ) := FractionRing (Coord n)
abbrev Col (n : ℕ) := {s : Finset (Fin n) // 0 < s.card ∧ s.card < n}

def generic (i j : Fin n) : FieldOf n :=
  algebraMap (Coord n) (FieldOf n) (MvPolynomial.X (i,j))

/-- An entry of the generic matrix times the principal unipotent exponential. -/
def orbitEntry (i j : Fin n) : Polynomial (FieldOf n) :=
  ∑ k ∈ Iic j, C (generic i k / ((j.val - k.val).factorial : FieldOf n)) *
    X ^ (j.val - k.val)

def minor (s : Col n) : Polynomial (FieldOf n) :=
  Matrix.det (Matrix.of fun i j : Fin s.val.card =>
    orbitEntry (Fin.castLE s.property.2.le i) (s.val.orderEmbOfFin rfl j))

def term (a : Col n → ℕ) : Polynomial (FieldOf n) :=
  ∏ s, minor s ^ a s

def bottom [NeZero n] : Fin n := ⟨n - 1, by have := NeZero.ne n; omega⟩

variable [NeZero n]

/-- Multiplicities of nonempty proper columns after removing the determinant twist. -/
def patterns (L E : Fin n → ℤ) : Set (Col n → ℕ) :=
  {a | (∀ i, (∑ s : Col n, if i.val < s.val.card then (a s : ℤ) else 0) =
      L i - L bottom) ∧
    ∀ i, (∑ s : Col n, if i ∈ s.val then (a s : ℤ) else 0) = E i - L bottom}

def space (L E : Fin n → ℤ) : Submodule ℂ (Polynomial (FieldOf n)) :=
  Submodule.span ℂ (term '' patterns L E)

lemma patterns_add {L E U R : Fin n → ℤ} {a b : Col n → ℕ}
    (ha : a ∈ patterns L E) (hb : b ∈ patterns U R) :
    a + b ∈ patterns (L+U) (E+R) := by
  have addIf (P : Prop) [Decidable P] (x y : ℤ) :
      (if P then x+y else 0) = (if P then x else 0) + (if P then y else 0) := by
    split <;> simp
  constructor <;> intro i <;>
    simp only [Pi.add_apply, Nat.cast_add, addIf, sum_add_distrib,
      ha.1, hb.1, ha.2, hb.2] <;> ring

lemma product {L E U R : Fin n → ℤ} {p q : Polynomial (FieldOf n)}
    (hp : p ∈ space L E) (hq : q ∈ space U R) :
    p * q ∈ space (L+U) (E+R) := by
  have h := Submodule.mul_mem_mul hp hq
  unfold space at h ⊢
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a+b, patterns_add ha hb, by simp [term, pow_add, prod_mul_distrib]⟩

lemma patterns_finite (L E : Fin n → ℤ) : (patterns L E).Finite := by
  apply (Set.finite_Iic (fun _ : Col n => (L 0 - L bottom).toNat)).subset
  intro a ha s
  have h := ha.1 0
  have h0 (t : Col n) : (0 : Fin n).val < t.val.card := t.property.1
  simp only [h0, if_true] at h
  have := single_le_sum (f := fun t => (a t : ℤ)) (fun t _ => Int.natCast_nonneg _) (mem_univ s)
  change a s ≤ (L 0 - L bottom).toNat
  omega

lemma finite (L E : Fin n → ℤ) (m : ℤ) : Module.Finite ℂ (stage (space L E) m) := by
  let _ : Module.Finite ℂ (space L E) :=
    Module.Finite.span_of_finite ℂ ((patterns_finite L E).image term)
  have h : stage (space L E) m ≤ space L E := fun _ hp => hp.1
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

def rankJump (L E : Fin n → ℤ) (m : ℤ) : ℤ :=
  (Module.finrank ℂ (stage (space L E) m) : ℤ) - Module.finrank ℂ (stage (space L E) (m-1))

lemma rankJump_nonneg (L E : Fin n → ℤ) (m : ℤ) : 0 ≤ rankJump L E m := by
  let _ := finite L E m
  rw [rankJump, ← jump]
  exact Int.natCast_nonneg _

def realize (h : ∀ L E : Fin n → ℤ, Antitone L → Antitone E →
    ∀ m, kostkaCoeff L E m = rankJump L E m) : OrbitSpaces n (FieldOf n) where
  space := space
  product := fun hp hq => product hp hq
  finite := finite
  formula := fun {L E} => h L E

end Stretch.Flag
end

open OMA.S_mo_496091 Finset Equiv

namespace Stretch.Pieri

variable {n : ℕ}

def strip (a : Fin n → Fin 2) (i : Fin n) : ℤ := (a i).val

/-- Transfer the vertical strip across the alternating partition sum. -/
lemma raw (B E : Fin n → ℤ) (m k : ℤ) :
    (∑ a : Fin n → Fin 2, if ∑ i, strip a i = k then kostkaCoeff (B + strip a) E m else 0) =
    ∑ a : Fin n → Fin 2, if ∑ i, strip a i = k then kostkaCoeff B (E - strip a) m else 0 := by
  simp only [kostka_count, Finset.ite_sum_zero]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    ⟨fun a i => a (σ i), fun a i => a (σ.symm i),
      fun a => by funext i; simp, fun a => by funext i; simp⟩
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have hs : ∑ i, strip (e a) i = ∑ i, strip a i := Equiv.sum_comp σ (strip a)
  have hb : (fun i => (B + strip a) (σ i) + weylShift (σ i) - (E i + weylShift i)) =
      (fun i => B (σ i) + weylShift (σ i) - ((E - strip (e a)) i + weylShift i)) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, show strip (e a) i = strip a (σ i) from rfl]
    ring
  rw [hs, hb]

lemma alt_zero (s : Perm (Fin n)) (hs : Perm.sign s = -1)
    (f : Perm (Fin n) → ℤ) (h : ∀ σ, f (σ * s) = f σ) :
    (∑ σ, (Perm.sign σ : ℤ) * f σ) = 0 := by
  have he := Equiv.sum_comp (Equiv.mulRight s) (fun σ : Perm (Fin n) => (Perm.sign σ : ℤ) * f σ)
  simp only [Equiv.coe_mulRight, map_mul, hs, h, Units.val_neg,
    mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib] at he
  omega

lemma singular (L E : Fin n → ℤ) (m : ℤ) (i j : Fin n) (h : i ≠ j)
    (he : L i + weylShift i = L j + weylShift j) : kostkaCoeff L E m = 0 := by
  rw [kostka_count]
  have ha := Equiv.sum_comp (Equiv.mulLeft (swap i j)) (fun σ : Perm (Fin n) =>
      (Perm.sign σ : ℤ) * ((fiber m (fun x => L (σ x) + weylShift (σ x) -
        (E x + weylShift x))).ncard : ℤ))
  have hb (x : Fin n) : L (swap i j x) + weylShift (swap i j x) = L x + weylShift x := by
    by_cases hx : x = i
    · subst x; simpa using he.symm
    by_cases hy : x = j
    · subst x; simpa using he
    rw [swap_apply_of_ne_of_ne hx hy]
  simp only [Equiv.coe_mulLeft, Perm.mul_apply, hb, map_mul, Perm.sign_swap h,
    Units.val_neg, neg_mul, one_mul, sum_neg_distrib] at ha
  omega

lemma finite_fiber (m : ℤ) (b : Fin n → ℤ) : (fiber m b).Finite := by
  apply (Set.finite_Icc (fun _ : PositiveRoot n => (0 : ℤ)) (fun _ => m)).subset
  rintro a ⟨ha, hm, _⟩
  exact ⟨ha, fun p => hm ▸ single_le_sum (f := a) (fun i _ => ha i) (mem_univ p)⟩

/-- Partitions using no copies of the selected root. -/
def avoid (p : PositiveRoot n) (m : ℤ) (b : Fin n → ℤ) :=
  {a ∈ fiber m b | a p = 0}

lemma split_fiber (p : PositiveRoot n) (m : ℤ) (b : Fin n → ℤ) :
    (fiber m b).ncard = (avoid p m b).ncard + (fiber (m-1) (b - rootCoord p)).ncard := by
  let t := {a ∈ fiber m b | a p ≠ 0}
  have ht : (fiber m b) = avoid p m b ∪ t := by
    ext a
    simp only [avoid, t, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hd : Disjoint (avoid p m b) t :=
    Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
  rw [ht, Set.ncard_union_eq hd ((finite_fiber m b).subset fun _ h => h.1)
    ((finite_fiber m b).subset fun _ h => h.1)]
  congr 1
  let d : PositiveRoot n → ℤ := fun q => if p = q then 1 else 0
  have hd₁ : ∑ q, d q = 1 := by simp [d]
  have hd₂ (i : Fin n) : ∑ q, d q * rootCoord q i = rootCoord p i := by simp [d]
  apply Set.ncard_congr (fun a _ => a - d)
  · rintro a ⟨⟨ha, hm, hf⟩, hp⟩
    refine ⟨fun q => ?_, ?_, ?_⟩
    · by_cases h : p = q
      · subst q; simp only [Pi.sub_apply, d, if_true]; have := ha p; omega
      · simpa [d, h] using ha q
    · simp only [Pi.sub_apply, sum_sub_distrib, hm, hd₁]
    · funext i
      have := congrFun hf i
      simp only [flow, Pi.sub_apply, sub_mul, sum_sub_distrib, hd₂] at this ⊢
      rw [this]
  · exact fun _ _ _ _ h => sub_left_inj.mp h
  · rintro a ⟨ha, hm, hf⟩
    refine ⟨a+d, ⟨⟨?_, ?_, ?_⟩, ?_⟩, add_sub_cancel_right _ _⟩
    · intro q
      exact add_nonneg (ha q) (by unfold d; split <;> simp)
    · simp only [Pi.add_apply, sum_add_distrib, hm, hd₁, sub_add_cancel]
    · funext i
      have := congrFun hf i
      simp only [flow, Pi.sub_apply, Pi.add_apply, add_mul, sum_add_distrib, hd₂] at this ⊢
      rw [this, sub_add_cancel]
    · have := ha p
      simp only [Pi.add_apply, d, if_true]
      omega

section Adjacent

variable (p : PositiveRoot n) (hp : p.val.1.val + 1 = p.val.2.val)

def trans (p : PositiveRoot n) := swap p.val.1 p.val.2

lemma trans_sq (i : Fin n) : trans p (trans p i) = i := by simp [trans]

include hp in
lemma ordered (q : PositiveRoot n) (hq : q ≠ p) :
    trans p q.val.1 < trans p q.val.2 := by
  have h : ¬ (q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) :=
    fun he => hq (Subtype.ext (Prod.ext he.1 he.2))
  have := q.property
  simp only [trans, swap_apply_def]
  split_ifs <;> omega

def reflect (p : PositiveRoot n) (hp : p.val.1.val + 1 = p.val.2.val)
    (q : PositiveRoot n) : PositiveRoot n :=
  if h : q = p then p else ⟨(trans p q.val.1, trans p q.val.2), ordered p hp q h⟩

lemma reflect_fix : reflect p hp p = p := by simp [reflect]

lemma reflect_ne {q : PositiveRoot n} (hq : q ≠ p) : reflect p hp q ≠ p := by
  intro h
  have h₁ := congrArg (fun t : PositiveRoot n => t.val.1) h
  have h₂ := congrArg (fun t : PositiveRoot n => t.val.2) h
  simp only [reflect, dif_neg hq] at h₁ h₂
  have h₃ := congrArg (trans p) h₁
  have h₄ := congrArg (trans p) h₂
  rw [trans_sq] at h₃ h₄
  simp [trans] at h₃ h₄
  have := q.property
  have := p.property
  omega

lemma reflect_sq (q : PositiveRoot n) : reflect p hp (reflect p hp q) = q := by
  by_cases h : q = p
  · subst q; rw [reflect_fix, reflect_fix]
  have hn := reflect_ne p hp h
  apply Subtype.ext
  rw [reflect, dif_neg hn]
  simp only [reflect, dif_neg h, trans_sq]

def reflectPerm (p : PositiveRoot n) (hp : p.val.1.val + 1 = p.val.2.val) :
    Perm (PositiveRoot n) :=
  ⟨reflect p hp, reflect p hp, reflect_sq p hp, reflect_sq p hp⟩

lemma refl_flow (a : PositiveRoot n → ℤ) (ha : a p = 0) (i : Fin n) :
    flow (a ∘ reflect p hp) i = flow a (trans p i) := by
  unfold flow
  refine Fintype.sum_equiv (reflectPerm p hp) _ _ fun q => ?_
  change a (reflect p hp q) * rootCoord q i =
    a (reflect p hp q) * rootCoord (reflect p hp q) (trans p i)
  by_cases h : q = p
  · subst q; simp [reflect_fix, ha]
  simp only [rootCoord, reflect, dif_neg h, Equiv.apply_eq_iff_eq]

include hp in
lemma avoid_equiv (m : ℤ) (b : Fin n → ℤ) :
    (avoid p m b).ncard = (avoid p m (b ∘ trans p)).ncard := by
  have move (c : Fin n → ℤ) (a : PositiveRoot n → ℤ) (ha : a ∈ avoid p m c) :
      a ∘ reflect p hp ∈ avoid p m (c ∘ trans p) := by
    obtain ⟨⟨ha, hm, rfl⟩, hz⟩ := ha
    refine ⟨⟨fun q => ha _, ?_, funext (refl_flow p hp a hz)⟩, ?_⟩
    · exact (Equiv.sum_comp (reflectPerm p hp) a).trans hm
    · simp [reflect_fix, hz]
  apply Set.ncard_congr (fun a _ => a ∘ reflect p hp) (move b)
  · intro a a' _ _ he
    funext q
    simpa only [Function.comp_apply, reflect_sq] using congrFun he (reflect p hp q)
  · intro a ha
    refine ⟨a ∘ reflect p hp, ?_, by funext q; simp [reflect_sq]⟩
    have h : b ∘ trans p ∘ trans p = b := by funext i; simp [trans_sq]
    have h' := move _ _ ha
    rwa [Function.comp_assoc, h] at h'

include hp in
lemma straighten (L E : Fin n → ℤ) (m : ℤ)
    (he : E p.val.2 = E p.val.1 + 1) :
    kostkaCoeff L E m = kostkaCoeff L (E + rootCoord p) (m-1) := by
  let b := fun (σ : Perm (Fin n)) (i : Fin n) =>
    L (σ i) + weylShift (σ i) - (E i + weylShift i)
  have hb (σ : Perm (Fin n)) : b (σ * trans p) = b σ ∘ trans p := by
    funext i
    have hw : E (trans p i) + weylShift (trans p i) = E i + weylShift i := by
      simp only [trans, swap_apply_def, weylShift]
      split_ifs <;> subst_vars <;> omega
    simp only [b, Perm.mul_apply, Function.comp_apply, hw]
  have hz : ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) *
      ((avoid p m (b σ)).ncard : ℤ) = 0 :=
    alt_zero (trans p) (Perm.sign_swap p.property.ne)
      (fun σ => (avoid p m (b σ)).ncard) fun σ => by
        rw [hb, avoid_equiv p hp m (b σ)]
  rw [kostka_count, kostka_count]
  change ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) * ((fiber m (b σ)).ncard : ℤ) = _
  simp only [split_fiber p m, Nat.cast_add, mul_add, sum_add_distrib, hz, zero_add]
  refine sum_congr rfl fun σ _ => ?_
  have heq : b σ - rootCoord p = fun i =>
      L (σ i) + weylShift (σ i) - ((E + rootCoord p) i + weylShift i) := by
    funext i
    simp only [b, Pi.add_apply, Pi.sub_apply]
    ring
  rw [heq]

end Adjacent

lemma adjacent {F : Fin n → ℤ} (h : ¬ Antitone F) :
    ∃ p : PositiveRoot n, p.val.1.val + 1 = p.val.2.val ∧ F p.val.1 < F p.val.2 := by
  cases n with
  | zero => exact False.elim (h (fun i => Fin.elim0 i))
  | succ n =>
    rw [Fin.antitone_iff_succ_le] at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact ⟨⟨(i.castSucc,i.succ), Fin.castSucc_lt_succ⟩, rfl, lt_of_not_ge hi⟩

lemma strip_bounds (a : Fin n → Fin 2) (i : Fin n) :
    0 ≤ strip a i ∧ strip a i ≤ 1 := by unfold strip; omega

lemma bad_plus (B E : Fin n → ℤ) (a : Fin n → Fin 2) (m : ℤ)
    (hb : Antitone B) (h : ¬ Antitone (B + strip a)) :
    kostkaCoeff (B + strip a) E m = 0 := by
  obtain ⟨p, hp, he⟩ := adjacent h
  apply singular _ _ _ _ _ p.property.ne
  have := hb p.property.le
  have := strip_bounds a p.val.1
  have := strip_bounds a p.val.2
  simp only [Pi.add_apply, weylShift] at he ⊢
  omega

/-- Sort the content by swapping adjacent entries whose difference is one. -/
inductive Straight : (Fin n → ℤ) → (Fin n → ℤ) → Prop
  | done {F} : Antitone F → Straight F F
  | step {F G} (p : PositiveRoot n) : p.val.1.val + 1 = p.val.2.val →
    F p.val.2 = F p.val.1 + 1 → Straight (F + rootCoord p) G → Straight F G

lemma Straight.correct {F G : Fin n → ℤ} (h : Straight F G) (L : Fin n → ℤ) (m : ℤ) :
    Antitone G ∧ kostkaCoeff L F m = kostkaCoeff L G (m + rowStat G - rowStat F) := by
  induction h generalizing m with
  | done h => exact ⟨h, by rw [add_sub_cancel_right]⟩
  | @step F G p hp he _ ih =>
    obtain ⟨hG, hK⟩ := ih (m-1)
    have hr : rowStat (rootCoord p) = -1 := by
      simp [rowStat, rootCoord, mul_sub, mul_ite, sum_sub_distrib]
      omega
    have hr' : rowStat (F + rootCoord p) = rowStat F + rowStat (rootCoord p) :=
      row_add F (rootCoord p)
    refine ⟨hG, ?_⟩
    rw [straighten p hp L F m he, hK, show m-1 + rowStat G - rowStat (F + rootCoord p) =
      m + rowStat G - rowStat F by omega]

lemma sortable (E : Fin n → ℤ) (hE : Antitone E) (a : Fin n → Fin 2) :
    ∃ G, Straight (E - strip a) G := by
  generalize hd : (rowStat (fun _ : Fin n => 1) - rowStat (strip a)).toNat = k
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases h : Antitone (E - strip a)
    · exact ⟨_, .done h⟩
    obtain ⟨p, hp, he⟩ := adjacent h
    have := hE p.property.le
    have := strip_bounds a p.val.1
    have := strip_bounds a p.val.2
    simp only [Pi.sub_apply] at he
    have h1 : strip a p.val.1 = 1 := by omega
    have h2 : strip a p.val.2 = 0 := by omega
    let b := a ∘ trans p
    have hs : strip b = fun i => strip a i - rootCoord p i := by
      funext i
      change strip a (swap p.val.1 p.val.2 i) = _
      by_cases hi : i = p.val.1
      · subst i; simp [rootCoord, h1, h2, p.property.ne']
      by_cases hj : i = p.val.2
      · subst i; simp [rootCoord, h1, h2, p.property.ne]
      simp [rootCoord, swap_apply_of_ne_of_ne hi hj, Ne.symm hi, Ne.symm hj]
    have hb : E - strip b = E - strip a + rootCoord p := by
      rw [hs]; funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have ht : rowStat (strip b) = rowStat (strip a) + 1 := by
      rw [hs, row_sub]
      have hr : rowStat (rootCoord p) = -1 := by
        simp [rowStat, rootCoord, mul_sub, mul_ite, sum_sub_distrib]
        omega
      omega
    have hle : rowStat (strip b) ≤ rowStat (fun _ : Fin n => 1) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (strip_bounds b i).2 (by positivity)

    obtain ⟨G, hG⟩ := ih _ (by rw [← hd]; omega) b rfl
    rw [hb] at hG
    exact ⟨G, .step p hp (by simp only [Pi.sub_apply]; omega) hG⟩

end Stretch.Pieri

open OMA.S_mo_496091 Finset Polynomial
noncomputable section

namespace Stretch.Flag

variable {n : ℕ} [NeZero n]

lemma last_le (i : Fin n) : i ≤ bottom := by
  simp only [bottom, Fin.le_def]
  omega

lemma no_term {L E : Fin n → ℤ} (h : ∀ a, a ∉ patterns L E) (m : ℤ) : rankJump L E m = 0 := by
  have hz : space L E = ⊥ := by
    rw [space, Set.eq_empty_of_forall_notMem h, Set.image_empty, Submodule.span_empty]
  have he (k : ℤ) : stage (space L E) k = ⊥ :=
    bot_unique fun _ hp => hz ▸ hp.1
  rw [rankJump, he, he, sub_self]

lemma below (L E : Fin n → ℤ) (hL : Antitone L) (hE : E bottom < L bottom) (m : ℤ) :
    kostkaCoeff L E m = rankJump L E m := by
  have hn (a : Col n → ℕ) : a ∉ patterns L E := by
    intro h
    have hu := h.2 bottom
    have : 0 ≤ ∑ s : Col n, if bottom ∈ s.val then (a s : ℤ) else 0 :=
      sum_nonneg fun _ _ => by split <;> simp
    omega
  rw [no_term hn, kostka_count]
  refine sum_eq_zero fun σ _ => ?_
  have hz : fiber m (fun i => L (σ i) + weylShift (σ i) - (E i + weylShift i)) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro a ⟨ha, _, he⟩
    have h : flow a bottom ≤ 0 := by
      apply sum_nonpos
      intro p _
      have hne : p.val.1 ≠ bottom := (p.property.trans_le (last_le _)).ne
      apply mul_nonpos_of_nonneg_of_nonpos (ha p)
      rw [rootCoord, if_neg hne]
      split <;> simp
    rw [he] at h
    have := hL (last_le (σ bottom))
    have := last_le (σ bottom)
    simp only [weylShift] at h
    omega
  simp [hz]

lemma stage_neg {K : Type} [Field K] [Algebra ℂ K]
    (P : Submodule ℂ (Polynomial K)) (m : ℤ) (hm : m < 0) : stage P m = ⊥ := by
  apply bot_unique
  intro p hp
  change p = 0
  exact Polynomial.ext fun j => by rw [hp.2 j (by omega), coeff_zero]

lemma unit_jump (m : ℤ) : rankJump (0 : Fin n → ℤ) 0 m = if m = 0 then 1 else 0 := by
  have hz : patterns (0 : Fin n → ℤ) 0 = {0} := by
    ext a
    rw [Set.mem_singleton_iff]
    constructor
    · intro h
      have he := h.1 0
      have h0 (s : Col n) : (0 : Fin n).val < s.val.card := s.property.1
      simp only [h0, if_true, Pi.zero_apply, sub_self] at he
      funext s
      have := single_le_sum (f := fun t => (a t : ℤ)) (fun t _ => Int.natCast_nonneg _) (mem_univ s)
      change a s = 0
      omega
    · rintro rfl; simp [patterns]
  have hs : space (0 : Fin n → ℤ) 0 = Submodule.span ℂ {(1 : Polynomial (FieldOf n))} := by
    simp [space, hz, term]
  have hd (k : ℤ) (hk : 0 ≤ k) :
      Module.finrank ℂ (stage (space (0 : Fin n → ℤ) 0) k) = 1 := by
    have he : stage (space (0 : Fin n → ℤ) 0) k = space (0 : Fin n → ℤ) 0 := by
      apply le_antisymm (fun _ h => h.1)
      rw [hs, Submodule.span_le]
      rintro p (rfl : p = 1)
      refine ⟨Submodule.subset_span rfl, fun j hj => ?_⟩
      rw [coeff_one, if_neg (by omega)]
    rw [he, hs, finrank_span_singleton one_ne_zero]
  unfold rankJump
  split_ifs with hm
  · subst m; rw [hd _ le_rfl, stage_neg _ _ (by omega)]; simp
  by_cases h : m < 0
  · rw [stage_neg _ _ h, stage_neg _ _ (by omega), sub_self]
  rw [hd _ (by omega), hd _ (by omega), sub_self]

end Stretch.Flag
end

open OMA.S_mo_496091 Finset

namespace Stretch.Flag
open Pieri
variable {n : ℕ} [NeZero n]

lemma unit_formula (E : Fin n → ℤ) (hE : Antitone E) (m : ℤ) :
    kostkaCoeff 0 E m = rankJump 0 E m := by
  have hL : Antitone (0 : Fin n → ℤ) := fun _ _ _ => le_rfl
  by_cases he : E bottom < 0
  · exact below 0 E hL he m
  by_cases h : E = 0
  · subst E
    rw [unit_jump]
    split_ifs with hm
    · subst m
      have ht := top (0 : Fin n → ℤ) 0 hL (by simp)
      simp [rowStat] at ht
      exact ht
    by_cases hm' : m < 0
    · exact if_pos hm'
    rw [kostka_count]
    refine sum_eq_zero fun σ _ => ?_
    have hz : fiber m (fun i => weylShift (σ i) - weylShift i) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro a ⟨ha, hs, hf⟩
      have hc : 0 ≤ ∑ p, a p * gap p :=
        sum_nonneg fun p _ => mul_nonneg (ha p) (gap_nn p)
      rw [cost, hs, hf, row_sub] at hc
      have hw : Antitone (@weylShift n) := by
        intro i j hij; unfold weylShift; omega
      have := row_perm _ hw σ
      omega
    simp [hz]
  have h0 : 0 < E 0 := by
    by_contra! hn
    apply h
    funext i
    have := hE (last_le i)
    have := hE (Fin.zero_le i)
    change E i = 0
    omega
  have hn (a : Col n → ℕ) : a ∉ patterns 0 E := by
    intro ha
    have h1 := ha.1 0
    have h2 := ha.2 0
    have hpos (s : Col n) : (0 : Fin n).val < s.val.card := s.property.1
    simp only [Pi.zero_apply, hpos, if_true, sub_zero] at h1
    have hh : (∑ s : Col n, if (0 : Fin n) ∈ s.val then (a s : ℤ) else 0) ≤
        ∑ s : Col n, (a s : ℤ) :=
      sum_le_sum fun s _ => by split <;> simp
    rw [h2, h1, Pi.zero_apply, sub_zero] at hh
    omega
  rw [no_term hn, kostka_count]
  refine sum_eq_zero fun σ _ => ?_
  have hz : fiber m (fun i => (0 : Fin n → ℤ) (σ i) + weylShift (σ i) -
      (E i + weylShift i)) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro a ⟨ha, _, hf⟩
    have hu : 0 ≤ flow a 0 := by
      apply sum_nonneg
      intro p _
      have hne : p.val.2 ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) p.property).ne'
      apply mul_nonneg (ha p)
      rw [rootCoord, if_neg hne]
      split <;> simp
    rw [hf] at hu
    simp only [Pi.zero_apply, weylShift, Fin.val_zero] at hu
    omega
  rw [hz]; simp

omit [NeZero n]

def height (L : Fin n → ℤ) : ℤ := ∑ i, ((n : ℤ) - i.val) * L i

lemma height_add (L M : Fin n → ℤ) : height (L + M) = height L + height M := by
  simp [height, mul_add, sum_add_distrib]

lemma height_nonneg (L : Fin n → ℤ) (h : ∀ i, 0 ≤ L i) : 0 ≤ height L :=
  sum_nonneg fun i _ => mul_nonneg (by omega) (h i)

def supportMask (L : Fin n → ℤ) (i : Fin n) : Fin 2 := if 0 < L i then 1 else 0

lemma strip_mask (L : Fin n → ℤ) (i : Fin n) :
    strip (supportMask L) i = if 0 < L i then 1 else 0 := by
  unfold strip supportMask
  split <;> simp

lemma height_lt (L : Fin n → ℤ) (h : Antitone L) (a : Fin n → Fin 2)
    (hs : ∑ i, strip a i = ∑ i, strip (supportMask L) i) (ha : a ≠ supportMask L) :
    height (strip a) < height (strip (supportMask L)) := by
  let c : Finset (Fin n) := univ.filter fun i => 0 < L i
  let w : ℤ := 2 * (n : ℤ) - 2 * c.card + 1
  have hc (i : Fin n) : 0 < L i ↔ i.val < c.card := by
    constructor
    · intro hi
      have hsub : Iic i ⊆ c := fun j hj =>
        mem_filter.mpr ⟨mem_univ _, hi.trans_le (h (mem_Iic.mp hj))⟩
      have := card_le_card hsub
      simpa using this
    · intro hi
      by_contra! hn
      have hsub : c ⊆ Iio i := by
        intro j hj
        have hj' := (mem_filter.mp hj).2
        exact mem_Iio.mpr (lt_of_not_ge fun h' => (not_lt.mpr hn) (hj'.trans_le (h h')))
      have := card_le_card hsub
      simp at this
      omega
  let f (i : Fin n) : ℤ := 2 * ((n : ℤ) - i.val) - w
  have hle (i : Fin n) : f i * strip a i ≤ f i * strip (supportMask L) i := by
    simp only [strip_mask, hc]
    have := strip_bounds a i
    have : strip a i = 0 ∨ strip a i = 1 := by omega
    unfold f w
    rcases this with hz | hz <;> rw [hz] <;> split <;> simp <;> omega
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hne : strip a i ≠ strip (supportMask L) i := by
    exact fun he => hi (Fin.ext (Int.ofNat_injective he))
  have hlt : f i * strip a i < f i * strip (supportMask L) i :=
    (hle i).lt_of_ne (fun he => hne (mul_left_cancel₀ (by unfold f w; omega) he))
  have hg := sum_lt_sum (s := univ) (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩
  have hsum (b : Fin n → Fin 2) :
      ∑ i, f i * strip b i = 2 * height (strip b) - w * ∑ i, strip b i := by
    simp only [f, height, sub_mul, mul_assoc, sum_sub_distrib, mul_sum, mul_sub]
  rw [hsum, hsum, hs] at hg
  omega

end Stretch.Flag

open OMA.S_mo_496091 Finset
namespace Stretch.Flag

variable {n : ℕ} [NeZero n]

lemma sum_patterns (L E : Fin n → ℤ) (a : Col n → ℕ) (ha : a ∈ patterns L E) :
    ∑ i, L i = ∑ i, E i := by
  have h : ∑ i, (L i - L bottom) = ∑ i, (E i - L bottom) := by
    simp only [← ha.1, ← ha.2]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    let j : Fin n := ⟨s.val.card, s.property.2⟩
    have h1 : (univ.filter fun i : Fin n => i.val < s.val.card) = Iio j := by
      ext i
      simp [j, Fin.lt_def]
    have h2 : (univ.filter fun i : Fin n => i ∈ s.val) = s.val := by ext; simp
    rw [← sum_filter, ← sum_filter, h1, h2, sum_const, sum_const, Fin.card_Iio]
  simp only [sum_sub_distrib] at h
  exact sub_left_inj.mp h

lemma unequal (L E : Fin n → ℤ) (m : ℤ) (h : ∑ i, L i ≠ ∑ i, E i) :
    kostkaCoeff L E m = rankJump L E m := by
  rw [no_term (fun a ha => h (sum_patterns L E a ha)), kostka_count]
  refine sum_eq_zero fun σ _ => ?_
  have hz : fiber m (fun i => L (σ i) + weylShift (σ i) - (E i + weylShift i)) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro a ⟨_, _, he⟩
    have hs : ∑ i, flow a i = 0 := by
      unfold flow
      rw [sum_comm]
      apply sum_eq_zero
      intro p _
      rw [← mul_sum]
      simp [rootCoord, sum_sub_distrib]
    rw [he, sum_sub_distrib, sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ L,
      Equiv.sum_comp σ (@weylShift n)] at hs
    omega
  simp [hz]

lemma shift_formula (L E : Fin n → ℤ) (c m : ℤ)
    (h : kostkaCoeff (fun i => L i - c) (fun i => E i - c) m =
      rankJump (fun i => L i - c) (fun i => E i - c) m) :
    kostkaCoeff L E m = rankJump L E m := by
  have hs : space (fun i => L i - c) (fun i => E i - c) = space L E := by
    simp [space, patterns]
  have hc : kostkaCoeff (fun i => L i - c) (fun i => E i - c) m = kostkaCoeff L E m := by
    rw [kostka_count, kostka_count]
    refine sum_congr rfl fun σ _ => ?_
    have he : (fun i => L (σ i) - c + weylShift (σ i) - (E i - c + weylShift i)) =
        fun i => L (σ i) + weylShift (σ i) - (E i + weylShift i) := by
      funext i; ring
    rw [he]
  rw [hc, rankJump, hs] at h
  exact h

lemma negative (L E : Fin n → ℤ) (m : ℤ) (h : m < 0) :
    kostkaCoeff L E m = rankJump L E m := by
  rw [kostkaCoeff, if_pos h, rankJump, stage_neg _ _ h, stage_neg _ _ (by omega), sub_self]

end Stretch.Flag

open OMA.S_mo_496091 Finset

namespace Stretch.Flag
open Pieri
open scoped Classical

variable {n : ℕ} [NeZero n]

/-- The part of the vertical Pieri recurrence needed to reconstruct every coefficient.
The partition B comes from removing the first column of height k. -/
def Rule (n : ℕ) [NeZero n] (J : (Fin n → ℤ) → (Fin n → ℤ) → ℤ → ℤ) : Prop :=
  ∀ (B E : Fin n → ℤ), Antitone B → Antitone E → (∀ i, 0 ≤ B i) → (∀ i, 0 ≤ E i) →
    ∀ (k m : ℤ), 0 < k → k < n → 0 ≤ m → B bottom = 0 →
    (∑ i, B i) + k = ∑ i, E i → (∀ i, k ≤ i.val → B i = 0) →
    ∀ G : (Fin n → Fin 2) → Fin n → ℤ, (∀ a, Straight (E - strip a) (G a)) →
    (∑ a : Fin n → Fin 2, if (∑ i, strip a i) = k ∧ Antitone (B + strip a)
      then J (B + strip a) E m else 0) =
    ∑ a : Fin n → Fin 2, if (∑ i, strip a i) = k
      then J B (G a) (m + rowStat (G a) - rowStat (E - strip a)) else 0

lemma kostka_rule : Rule n kostkaCoeff := by
  intro B E hB _ _ _ k m _ _ _ _ _ _ G hG
  refine Eq.trans ?_ ((raw B E m k).trans ?_)
  · refine sum_congr rfl fun a _ => ?_
    by_cases h : Antitone (B + strip a)
    · simp [h]
    simp [h, bad_plus B E a m hB h]
  · refine sum_congr rfl fun a _ => ?_
    rw [((hG a).correct B m).2]

/-- Induct on the sum of the parts weighted by the reversed row numbers.
Only the initial strip recovers the original height on the left. -/
theorem determined (H : Rule n rankJump) (L E : Fin n → ℤ) (hL : Antitone L) (hE : Antitone E)
    (h0 : ∀ i, 0 ≤ L i) (m : ℤ) : kostkaCoeff L E m = rankJump L E m := by
  generalize hd : (height L).toNat = d
  induction d using Nat.strong_induction_on generalizing L E m with
  | h d ih =>
    by_cases hz : L = 0
    · subst L; exact unit_formula E hE m
    by_cases hneg : E bottom < L bottom
    · exact below L E hL hneg m
    by_cases htot : ∑ i, L i = ∑ i, E i
    case neg => exact unequal L E m htot
    by_cases hm : m < 0
    · exact negative L E m hm
    by_cases hlast : L bottom = 0
    case neg =>
      let M := fun i => L i - 1
      have hM (i) : 0 ≤ M i := by
        have := hL (last_le i)
        have := h0 bottom
        unfold M
        omega
      have hlt : height M < height L := by
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro i _
        exact mul_lt_mul_of_pos_left (sub_lt_self _ (by decide : (0 : ℤ) < 1)) (by omega)
      have := height_nonneg M hM
      have hd' : (height M).toNat < d := by omega
      apply shift_formula L E 1 m
      exact ih _ hd' M _ (fun _ _ h => sub_le_sub (hL h) le_rfl)
        (fun _ _ h => sub_le_sub (hE h) le_rfl) hM m rfl
    have he (i : Fin n) : 0 ≤ E i :=
      (h0 bottom).trans ((le_of_not_gt hneg).trans (hE (last_le i)))
    let t := supportMask L
    let B := L - strip t
    let k := ∑ i, strip t i
    have hB : Antitone B := by
      intro i j hij
      have := hL hij
      simp only [B, t, Pi.sub_apply, strip_mask]
      split_ifs <;> omega
    have hB0 (i : Fin n) : 0 ≤ B i := by
      have := h0 i
      simp only [B, t, Pi.sub_apply, strip_mask]
      split <;> omega
    have hBt : B + strip t = L := sub_add_cancel _ _
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hi0 : 0 < L i := lt_of_le_of_ne (h0 i) (Ne.symm hi)
    have ht : strip t i = 1 := by rw [show t = supportMask L from rfl, strip_mask, if_pos hi0]
    have hk : 0 < k := sum_pos' (fun j _ => (strip_bounds t j).1)
      ⟨i, mem_univ i, by rw [ht]; decide⟩
    have hkn : k < n := by
      have hle := sum_lt_sum (s := univ) (fun j _ => (strip_bounds t j).2)
        ⟨bottom, mem_univ _, by simp [t, strip_mask, hlast]⟩
      simpa [k] using hle
    have hlastB : B bottom = 0 := by simp [B, t, strip_mask, hlast]
    have htotal : (∑ j, B j) + k = ∑ j, E j := by
      rw [← htot, ← hBt, show k = ∑ j, strip t j from rfl]
      simp [sum_add_distrib]
    have hsupp (j : Fin n) (hj : k ≤ j.val) : B j = 0 := by
      by_cases hp : 0 < L j
      · have hsub : ∑ _x ∈ Iic j, (1 : ℤ) ≤ k := by
          apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := strip t)
            (subset_univ (Iic j)) (fun a _ _ => (strip_bounds t a).1))
          refine sum_le_sum fun x hx => ?_
          have hpos := hp.trans_le (hL (mem_Iic.mp hx))
          simp [t, strip_mask, hpos]
        simp at hsub
        omega
      · have := h0 j
        simp [B, t, strip_mask, hp]
        omega
    have hlt : 0 < height (strip t) := by
      apply sum_pos' (fun j _ => mul_nonneg (by omega) (strip_bounds t j).1)
      exact ⟨i, mem_univ i, by rw [ht, mul_one]; omega⟩
    have hb : height B + height (strip t) = height L := by rw [← height_add, hBt]
    have hBn := height_nonneg B hB0
    choose G hG using sortable E hE
    have hkf := kostka_rule B E hB hE hB0 he k m hk hkn (le_of_not_gt hm) hlastB htotal hsupp G hG
    have hjf := H B E hB hE hB0 he k m hk hkn (le_of_not_gt hm) hlastB htotal hsupp G hG
    have hs :
        (∑ a : Fin n → Fin 2, if (∑ j, strip a j) = k ∧ Antitone (B + strip a)
          then kostkaCoeff (B + strip a) E m else 0) =
        ∑ a : Fin n → Fin 2, if (∑ j, strip a j) = k ∧ Antitone (B + strip a)
          then rankJump (B + strip a) E m else 0 := by
      rw [hkf, hjf]
      refine sum_congr rfl fun a _ => ?_
      have hl : (height B).toNat < d := by omega
      rw [ih _ hl B (G a) hB ((hG a).correct B m).1 hB0 _ rfl]
    rw [← add_sum_erase _ _ (mem_univ t), ← add_sum_erase _ (fun a =>
      if (∑ j, strip a j) = k ∧ Antitone (B + strip a)
      then rankJump (B + strip a) E m else 0) (mem_univ t)] at hs
    have rest :
        (∑ a ∈ univ.erase t, if (∑ j, strip a j) = k ∧ Antitone (B + strip a)
          then kostkaCoeff (B + strip a) E m else 0) =
        ∑ a ∈ univ.erase t, if (∑ j, strip a j) = k ∧ Antitone (B + strip a)
          then rankJump (B + strip a) E m else 0 := by
      refine sum_congr rfl fun a ha => ?_
      split
      · rename_i h
        have hlt' : height (strip a) < height (strip t) :=
          height_lt L hL a h.1 (mem_erase.mp ha).1
        have hl : (height (B + strip a)).toNat < d := by rw [height_add]; omega
        exact ih _ hl _ _ h.2 hE (fun j => add_nonneg (hB0 j) (strip_bounds a j).1) m rfl
      · rfl
    rw [rest] at hs
    have h := add_right_cancel hs
    simpa [hBt, hL, k] using h

theorem formula_of_rule (H : Rule n rankJump) (L E : Fin n → ℤ)
    (hL : Antitone L) (hE : Antitone E) (m : ℤ) : kostkaCoeff L E m = rankJump L E m := by
  let M := fun i => L i - L bottom
  let F := fun i => E i - L bottom
  have hM : Antitone M := fun _ _ h => sub_le_sub (hL h) le_rfl
  have hF : Antitone F := fun _ _ h => sub_le_sub (hE h) le_rfl
  have h0 (i) : 0 ≤ M i := sub_nonneg.mpr (hL (last_le i))
  exact shift_formula L E (L bottom) m (determined H M F hM hF h0 m)

theorem sufficient_rule (H : ∀ n : ℕ, ∀ [NeZero n], 4 ≤ n → Rule n rankJump) :
    type_of% @OMA.S_mo_496091.main := by
  apply sufficient
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨FieldOf n, inferInstance, inferInstance, ⟨realize (formula_of_rule (H n hn))⟩⟩

end Stretch.Flag

end

section

open OMA.S_mo_496091 Finset Matrix Filter Polynomial
noncomputable section
namespace Stretch.Cov

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

inductive Reg : (Mat n → ℂ) → Prop
  | const (c : ℂ) : Reg (fun _ => c)
  | coord (i j : Fin n) : Reg (fun A => A i j)
  | add {f g} : Reg f → Reg g → Reg (fun A => f A + g A)
  | mul {f g} : Reg f → Reg g → Reg (fun A => f A * g A)

lemma Reg.sum {α : Type} (s : Finset α) (f : α → Mat n → ℂ)
    (hf : ∀ a ∈ s, Reg (f a)) : Reg (fun A => ∑ a ∈ s, f a A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reg.const (n := n) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self ..)).add (ih fun x hx => hf x (mem_insert_of_mem hx))

lemma Reg.comp {f : Mat n → ℂ} (hf : Reg f) {g : Mat n → Mat n}
    (hg : ∀ i j, Reg (fun A => g A i j)) : Reg (fun A => f (g A)) := by
  induction hf with
  | const c => exact .const c
  | coord i j => exact hg i j
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

lemma Reg.diff {f : Mat n → ℂ} (hf : Reg f) (i j : Fin n) :
    ∃ g, Reg g ∧ ∀ A, f A - f (A - single i j (A i j)) = A i j * g A := by
  induction hf with
  | const c => exact ⟨_, .const 0, by simp⟩
  | coord k l =>
    refine ⟨_, .const (if i = k ∧ j = l then 1 else 0), ?_⟩
    intro A
    simp only [Matrix.sub_apply, single_apply]
    split_ifs <;> ring
  | add _ _ h k =>
    obtain ⟨g, hg, he⟩ := h
    obtain ⟨r, hr, hr'⟩ := k
    exact ⟨_, hg.add hr, fun A => by rw [mul_add, ← he, ← hr']; ring⟩
  | @mul u v hu hv h k =>
    obtain ⟨g, hg, he⟩ := h
    obtain ⟨r, hr, hr'⟩ := k
    have hsub : Reg (fun A => u (A - single i j (A i j))) := by
      have hh : (fun A => u (A - single i j (A i j))) = fun A => u A + -1 * (A i j * g A) := by
        funext A
        rw [← he]
        ring
      rw [hh]
      exact hu.add ((Reg.const _).mul ((Reg.coord i j).mul hg))
    refine ⟨_, (hg.mul hv).add (hsub.mul hr), fun A => ?_⟩
    linear_combination v A * he A + u (A - single i j (A i j)) * hr' A

def Curve (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], ∀ t, p.eval t = f t

lemma Curve.const (c : ℂ) : Curve (fun _ => c) := ⟨C c, by simp⟩
lemma Curve.var : Curve (fun t => t) := ⟨X, by simp⟩

lemma Curve.add {f g} (h : Curve f) (k : Curve g) : Curve (fun t => f t + g t) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  exact ⟨p+q, by simp [hp,hq]⟩

lemma Curve.mul {f g} (h : Curve f) (k : Curve g) : Curve (fun t => f t * g t) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := k
  exact ⟨p*q, by simp [hp,hq]⟩

lemma Curve.sum {α : Type} (s : Finset α) (f : α → ℂ → ℂ)
    (hf : ∀ a ∈ s, Curve (f a)) : Curve (fun t => ∑ a ∈ s, f a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Curve.const 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self ..)).add (ih fun x hx => hf x (mem_insert_of_mem hx))

lemma Reg.curve {f : Mat n → ℂ} (hf : Reg f) {g : ℂ → Mat n}
    (hg : ∀ i j, Curve (fun t => g t i j)) : Curve (fun t => f (g t)) := by
  induction hf with
  | const c => exact .const c
  | coord i j => exact hg i j
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

lemma Reg.line {f : Mat n → ℂ} (hf : Reg f) (A B : Mat n) :
    Curve (fun t => f (A + t • B)) :=
  hf.curve fun _ _ => (Curve.const _).add (Curve.var.mul (.const _))

structure Rep (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  act : Mat n →* Matrix ι ι ℂ
  poly : ∀ i j, Reg (fun A => act A i j)

def Strict (A : Mat n) := ∀ i j, j ≤ i → A i j = 0
def Borel (b : Mat n) := b.IsUpperTriangular ∧ ∀ i, b i i ≠ 0
def charW (F : Fin n → ℤ) (b : Mat n) := ∏ i, b i i ^ F i
def e (n : ℕ) : Mat n := Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

lemma strict_e : Strict (e n) := by
  intro i j h
  simp [e, show i.val + 1 ≠ j.val by omega]

lemma Strict.line {A B : Mat n} (ha : Strict A) (hb : Strict B) (t : ℂ) :
    Strict (A + t • B) := by
  intro i j h
  simp [ha i j h, hb i j h]

lemma Borel.nz {b : Mat n} (hb : Borel b) (F : Fin n → ℤ) : charW F b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hb.2 i)

lemma Borel.plus {b : Mat n} (hb : Borel b) (F G : Fin n → ℤ) :
    charW (F+G) b = charW F b * charW G b := by
  simp only [charW, Pi.add_apply, zpow_add₀ (hb.2 _), prod_mul_distrib]

structure Law (R : Rep n ι) (F : Fin n → ℤ) (m : ℤ) (P : Mat n → ι → ℂ) : Prop where
  reg : ∀ i, Reg (fun A => P A i)
  hom : ∀ A, Strict A → ∀ t : ℂ, t ≠ 0 → P (t • A) = t ^ m • P A
  equiv : ∀ b, Borel b → ∀ A B, Strict A → Strict B → b * A = B * b →
    R.act b *ᵥ P A = charW F b • P B

def layer (R : Rep n ι) (F : Fin n → ℤ) (m : ℤ) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∃ P, Law R F m P ∧ P (e n) = v}
  zero_mem' := ⟨fun _ _ => 0, ⟨fun _ => .const 0, by intros; ext; simp,
    by intros; rw [show (fun _ : ι => (0 : ℂ)) = 0 by rfl]; simp⟩, rfl⟩
  add_mem' := by
    rintro _ _ ⟨P,hP,rfl⟩ ⟨Q,hQ,rfl⟩
    exact ⟨fun A => P A + Q A, ⟨fun i => (hP.reg i).add (hQ.reg i),
      fun A h t ht => by rw [hP.hom A h t ht, hQ.hom A h t ht, smul_add],
      fun b h A B a c d => by rw [mulVec_add, hP.equiv b h A B a c d, hQ.equiv b h A B a c d,
        smul_add]⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨P,hP,rfl⟩
    exact ⟨fun A => c • P A, ⟨fun i => (Reg.const c).mul (hP.reg i),
      fun A h t ht => by rw [hP.hom A h t ht, smul_comm],
      fun b h A B a d f => by rw [mulVec_smul, hP.equiv b h A B a d f, smul_comm]⟩, rfl⟩

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Polynomial
noncomputable section
namespace Stretch.Cov

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma poly_eq {p q : ℂ[X]} (h : ∀ᶠ t in cofinite, p.eval t = q.eval t) : p = q :=
  Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_iff_frequently_cofinite.mpr h.frequently)

lemma Curve.extend {f g : ℂ → ℂ} (hf : Curve f) (hg : Curve g)
    (h : ∀ᶠ t in cofinite, f t = g t) : f 0 = g 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have he : p = q := poly_eq (by simpa only [hp,hq] using h)
  rw [← hp, ← hq, he]

lemma Curve.escape {f g : ℂ → ℂ} (hf : Curve f) (hg : Curve g)
    (h : ∀ t : ℂ, t ≠ 0 → g t⁻¹ = t * f t) : f 0 = 0 := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have he : p * X ^ (q.natDegree+1) = q.reverse := by
    apply poly_eq
    filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t ht
    let _ := invertibleOfNonzero (inv_ne_zero ht)
    have hr := eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹ q
    simp only [invOf_eq_inv, inv_inv, eval₂_id, hq, h t ht,
      inv_pow] at hr
    rw [eval_mul, eval_pow, eval_X, hp, pow_succ]
    rw [show f t * (t ^ q.natDegree * t) = t * f t * t ^ q.natDegree by ring, ← hr]
    field_simp
  have hc := coeff_mul_X_pow p (q.natDegree+1) 0
  rw [he, zero_add, coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt q.reverse_natDegree_le (Nat.lt_succ_self _))] at hc
  rw [← hp, ← coeff_zero_eq_eval_zero, hc]

def Generic (A : Mat n) := ∀ i j : Fin n, i.val+1 = j.val → A i j ≠ 0

lemma generic_line (A : Mat n) : ∀ᶠ t : ℂ in cofinite, Generic (A + t • e n) := by
  unfold Generic
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_cofinite_ne (-A i j)] with t ht h
  simp [e, h, add_eq_zero_iff_neg_eq, Ne.symm ht]

lemma Strict.pow_zero {A : Mat n} (ha : Strict A) (r : ℕ) (i j : Fin n)
    (h : j.val < i.val + r) : (A^r) i j = 0 := by
  induction r generalizing i with
  | zero => simp [show i ≠ j by omega]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    by_cases hk : k ≤ i
    · rw [ha _ _ hk, zero_mul]
    · rw [ih k (by omega), mul_zero]

lemma Strict.pow_ne {A : Mat n} (ha : Strict A) (hg : Generic A) (r : ℕ) (i j : Fin n)
    (h : j.val = i.val + r) : (A^r) i j ≠ 0 := by
  induction r generalizing i with
  | zero => simp [show i = j by omega]
  | succ r ih =>
    let k : Fin n := ⟨i.val+1, by omega⟩
    rw [pow_succ', Matrix.mul_apply, sum_eq_single k]
    · exact mul_ne_zero (hg i k rfl) (ih k (by simp only [k]; omega))
    · intro l _ hl
      by_cases hi : l ≤ i
      · rw [ha _ _ hi, zero_mul]
      · have : l.val ≠ i.val+1 := fun he => hl (Fin.ext he)
        rw [ha.pow_zero r l j (by omega), mul_zero]
    · simp

lemma conjugator {A : Mat n} (ha : Strict A) (hg : Generic A) :
    ∃ b, Borel b ∧ b * e n = A * b := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, ⟨blockTriangular_one, fun i => Fin.elim0 i⟩, by ext i; exact Fin.elim0 i⟩
  let l : Fin n := ⟨n-1, by omega⟩
  let b : Mat n := Matrix.of fun i j => (A^(l.val - j.val)) i l
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    change j < i at hij
    exact ha.pow_zero _ _ _ (by omega)
  · intro i
    exact ha.pow_ne hg _ _ _ (by simp only [l]; omega)
  ext i j
  have hr : (A * b) i j = (A^(l.val - j.val + 1)) i l := by
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [hr, Matrix.mul_apply]
  by_cases hj : j.val = 0
  · rw [ha.pow_zero _ _ _ (by omega)]
    exact sum_eq_zero fun k _ => by simp [e, hj]
  let k : Fin n := ⟨j.val-1, by omega⟩
  have hk : k.val+1 = j.val := by simp only [k]; omega
  rw [sum_eq_single k]
  · simp only [e, of_apply, hk, if_true, mul_one, b]
    rw [show l.val-k.val = l.val-j.val+1 by simp only [l]; omega]
  · intro a _ h
    simp [e, show a.val+1 ≠ j.val by omega]
  · simp

lemma Law.zero {R : Rep n ι} {F m P} (h : Law R F m P) (hz : P (e n) = 0)
    {A : Mat n} (ha : Strict A) : P A = 0 := by
  ext i
  have he : ∀ᶠ t : ℂ in cofinite, P (A + t • e n) i = 0 := by
    filter_upwards [generic_line A] with t ht
    obtain ⟨b,hb,hc⟩ := conjugator (ha.line strict_e t) ht
    have hh := h.equiv b hb _ _ strict_e (ha.line strict_e t) hc
    rw [hz, mulVec_zero, eq_comm, smul_eq_zero] at hh
    exact congrFun (hh.resolve_left (hb.nz F)) i
  simpa using ((h.reg i).line A (e n)).extend (.const 0) he

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Polynomial
noncomputable section
namespace Stretch.Cov

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Strict.left {A b : Mat n} (h : Strict A) (hb : b.IsUpperTriangular) :
    Strict (b * A) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases hk : k < i
  · rw [hb hk, zero_mul]
  · rw [h k j (by omega), mul_zero]

lemma Strict.right {A b : Mat n} (h : Strict A) (hb : b.IsUpperTriangular) :
    Strict (A * b) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  by_cases hk : j < k
  · rw [hb hk, mul_zero]
  · rw [h i k (by omega), zero_mul]

lemma Borel.unit {b : Mat n} (hb : Borel b) : IsUnit b.det := by
  rw [det_of_isUpperTriangular hb.1, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hb.2 i

lemma Borel.inv {b : Mat n} (hb : Borel b) : b⁻¹.IsUpperTriangular := by
  let _ := ((Matrix.isUnit_iff_isUnit_det b).mpr hb.unit).invertible
  exact blockTriangular_inv_of_blockTriangular hb.1

lemma Strict.lower {A : Mat n} (h : Strict A) {i j : Fin n}
    (hij : i.val + 1 = j.val) (hz : A i j = 0) (t : ℂ) :
    Strict (transvection j i (-t) * A * transvection j i t) := by
  intro k l hkl
  by_cases hk : k = j
  · subst k
    by_cases hl : l = i
    · subst l
      simp [h j i (by omega), h i i le_rfl, h j j le_rfl, hz]
    · rw [mul_transvection_apply_of_ne _ _ _ _ hl, transvection_mul_apply_same,
        h j l hkl]
      by_cases he : l = j
      · simp [he, hz]
      · simp [h i l (by omega)]
  · by_cases hl : l = i
    · subst l
      rw [mul_transvection_apply_same, transvection_mul_apply_of_ne _ _ _ _ hk,
        transvection_mul_apply_of_ne _ _ _ _ hk, h k i hkl]
      by_cases he : k = i
      · simp [he, hz]
      · simp [h k j (by omega)]
    · rw [mul_transvection_apply_of_ne _ _ _ _ hl, transvection_mul_apply_of_ne _ _ _ _ hk,
        h k l hkl]

section Charts

variable (i j : Fin n)

def chart (s : ℂ) : Mat n := Matrix.of fun k l =>
  if k = i then (if l = i then s else 0) - (if l = j then 1 else 0)
  else if k = j then (if l = i then 1 else 0)
  else (1 : Mat n) k l

def back (s : ℂ) : Mat n := Matrix.of fun k l =>
  if k = i then (if l = j then 1 else 0)
  else if k = j then (if l = j then s else 0) - (if l = i then 1 else 0)
  else (1 : Mat n) k l

def diag2 (t : ℂ) (k : Fin n) := if k = i then t⁻¹ else if k = j then t else 1

def transition (t : ℂ) : Mat n := diagonal (diag2 i j t) + single i j (-1)

variable {i j} (hij : i < j) {t : ℂ} (ht : t ≠ 0)
include hij ht

lemma transition_borel : Borel (transition i j t) := by
  refine ⟨(blockTriangular_diagonal _).add (blockTriangular_single hij.le _), ?_⟩
  intro k
  simp only [transition, Matrix.add_apply, diagonal_apply_eq, single_apply, diag2]
  split_ifs <;> first | omega | simp_all [ne_of_lt hij, ne_of_gt hij]

lemma transition_char (F : Fin n → ℤ) (he : F j = F i + 1) :
    charW F (transition i j t) = t := by
  have hd (k) : transition i j t k k ^ F k =
      (if k = i then (t⁻¹) ^ F i else 1) * (if k = j then t ^ F j else 1) := by
    by_cases h : k = i
    · subst k; simp [transition, diag2, hij.ne, hij.ne']
    by_cases h' : k = j
    · subst k; simp [transition, diag2, hij.ne, hij.ne']
    simp [transition, diag2, h, h', Ne.symm h]
  simp only [charW, hd, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  rw [he, zpow_add₀ ht, zpow_one, _root_.inv_zpow, ← mul_assoc, inv_mul_cancel₀
    (zpow_ne_zero _ ht), one_mul]

lemma chart_eq : transvection j i t * transition i j t = chart i j t⁻¹ := by
  ext k l
  by_cases h : k = j
  · subst k
    rw [transvection_mul_apply_same]
    simp only [chart, transition, of_apply, Matrix.add_apply, diagonal_apply, diag2, single_apply,
      hij.ne, hij.ne', if_false, if_true, false_and, true_and]
    split_ifs <;> first | omega | (field_simp; ring)
  rw [transvection_mul_apply_of_ne _ _ _ _ h]
  simp only [chart, transition, of_apply, Matrix.add_apply, diagonal_apply, diag2, single_apply, Matrix.one_apply]
  split_ifs <;> first | omega | ring

lemma back_eq : transition i j t * back i j t⁻¹ = transvection j i (-t) := by
  ext k l
  rw [transition, Matrix.add_mul, Matrix.add_apply, diagonal_mul]
  by_cases h : k = i
  · subst k
    rw [single_mul_apply_same]
    simp only [back, transvection, of_apply, Matrix.add_apply, diag2, single_apply, Matrix.one_apply,
      hij.ne, hij.ne', if_false, if_true, false_and]
    split_ifs <;> first | omega | ring
  rw [single_mul_apply_of_ne _ _ _ _ _ h]
  simp only [back, transvection, of_apply, Matrix.add_apply, diag2, single_apply, Matrix.one_apply]
  split_ifs <;> first | omega | field_simp <;> ring

end Charts

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Polynomial
noncomputable section
namespace Stretch.Cov

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def PathM (a : ℂ → Mat n) := ∀ i j, Curve (fun t => a t i j)

lemma PathM.const (a : Mat n) : PathM (fun _ => a) := fun _ _ => .const _

lemma PathM.mul {a b : ℂ → Mat n} (h : PathM a) (g : PathM b) :
    PathM (fun t => a t * b t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Curve.sum _ (fun k t => a t i k * b t k j) fun k _ => (h i k).mul (g k j)

lemma PathM.lower (i j : Fin n) : PathM (fun t => transvection j i t) := by
  intro k l
  simp only [transvection, Matrix.add_apply, single_apply]
  split <;> exact (Curve.const _).add (by first | exact Curve.var | exact Curve.const _)

lemma PathM.negLower (i j : Fin n) : PathM (fun t => transvection j i (-t)) := by
  intro k l
  simp only [transvection, Matrix.add_apply, single_apply]
  split
  · simpa using (Curve.const ((1 : Mat n) k l)).add ((Curve.const (-1)).mul Curve.var)
  · exact .const _

lemma PathM.chart (i j : Fin n) : PathM (Cov.chart i j) := by
  intro k l
  simp only [Cov.chart, of_apply]
  split_ifs <;> first | exact .const _ | exact .var |
    (simp only [sub_eq_add_neg]; exact Curve.var.add (.const _))

lemma PathM.back (i j : Fin n) : PathM (Cov.back i j) := by
  intro k l
  simp only [Cov.back, of_apply]
  split_ifs <;> first | exact .const _ | exact .var |
    (simp only [sub_eq_add_neg]; exact Curve.var.add (.const _))

variable {R : Rep n ι} {F : Fin n → ℤ} {m : ℤ} {P : Mat n → ι → ℂ}

lemma Law.path (h : Law R F m P) {a b : ℂ → Mat n}
    (ha : PathM a) (hb : PathM b) (A : Mat n) (k : ι) :
    Curve fun t => (R.act (a t) *ᵥ P (b t * A * a t)) k := by
  exact Curve.sum _ (fun l t => R.act (a t) k l * P (b t * A * a t) l)
    fun l _ => ((R.poly k l).curve ha).mul ((h.reg l).curve ((hb.mul (.const A)).mul ha))

lemma Law.vanish (h : Law R F m P) {i j : Fin n} (hij : i.val + 1 = j.val)
    (he : F j = F i + 1) {A : Mat n} (ha : Strict A) (hz : A i j = 0) : P A = 0 := by
  have lt : i < j := by omega
  ext k
  have eq : ∀ t : ℂ, t ≠ 0 →
      R.act (chart i j t⁻¹) *ᵥ P (back i j t⁻¹ * A * chart i j t⁻¹) =
      t • (R.act (transvection j i t) *ᵥ
        P (transvection j i (-t) * A * transvection j i t)) := by
    intro t ht
    let b := transition i j t
    let Z := back i j t⁻¹ * A * chart i j t⁻¹
    let Y := transvection j i (-t) * A * transvection j i t
    have hb : Borel b := transition_borel lt ht
    have hbz : b * Z = Y * b := by
      unfold b Z Y
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, back_eq lt ht, Matrix.mul_assoc _
        (transvection j i t), chart_eq lt ht]
    have hy : Strict Y := ha.lower hij hz t
    have hx : Strict Z := by
      have hx' := (hy.right hb.1).left hb.inv
      rwa [← hbz, ← Matrix.mul_assoc, nonsing_inv_mul b hb.unit, one_mul] at hx'
    have hh := h.equiv b hb Z Y hx hy hbz
    have hc : charW F b = t := transition_char lt ht F he
    have hd : chart i j t⁻¹ = transvection j i t * b := (chart_eq lt ht).symm
    change R.act (chart i j t⁻¹) *ᵥ P Z = t • (R.act (transvection j i t) *ᵥ P Y)
    rw [hd, map_mul, ← mulVec_mulVec, hh, hc, mulVec_smul]
  have hv := (h.path (.lower i j) (.negLower i j) A k).escape
    (h.path (.chart i j) (.back i j) A k) fun t ht => congrFun (eq t ht) k
  simpa using hv

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Polynomial
noncomputable section
namespace Stretch.Cov
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Rep n ι} {F : Fin n → ℤ} {m : ℤ} {P : Mat n → ι → ℂ}

lemma Borel.root {b : Mat n} (hb : Borel b) (p : PositiveRoot n) :
    charW (rootCoord p) b = b p.val.1 p.val.1 / b p.val.2 p.val.2 := by
  have aux (a k : Fin n) : b k k ^ (if a = k then (1 : ℤ) else 0) =
      if a = k then b k k else 1 := by split <;> simp
  simp only [charW, rootCoord, zpow_sub₀ (hb.2 _), prod_div_distrib, aux, prod_ite_eq, mem_univ, if_true]

lemma Borel.simple {b : Mat n} (hb : Borel b) {A B : Mat n} (ha : Strict A) (hc : Strict B)
    (hd : b * A = B * b) (p : PositiveRoot n) (hp : p.val.1.val+1 = p.val.2.val) :
    B p.val.1 p.val.2 = charW (rootCoord p) b * A p.val.1 p.val.2 := by
  let i := p.val.1
  let j := p.val.2
  have hij : i.val + 1 = j.val := hp
  have he := congrArg (fun M : Mat n => M i j) hd
  change (b * A) i j = (B * b) i j at he
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single i, sum_eq_single j] at he
  · rw [hb.root, div_mul_eq_mul_div, eq_div_iff (hb.2 _)]
    exact he.symm
  · intro k _ hk
    by_cases h : j < k
    · rw [hb.1 h, mul_zero]
    · rw [hc _ _ (by omega), zero_mul]
  · simp
  · intro k _ hk
    by_cases h : k < i
    · rw [hb.1 h, zero_mul]
    · rw [ha _ _ (by omega), mul_zero]
  · simp

lemma Strict.smul {A : Mat n} (h : Strict A) (t : ℂ) : Strict (t • A) := by
  intro i j hij
  simp [h _ _ hij]

lemma Strict.erased {A : Mat n} (h : Strict A) (p : PositiveRoot n) :
    Strict (A - single p.val.1 p.val.2 (A p.val.1 p.val.2)) := by
  intro i j hij
  have := p.property
  simp only [Matrix.sub_apply, single_apply, h i j hij, if_neg
    (show ¬ (p.val.1 = i ∧ p.val.2 = j) by omega), sub_zero]

lemma law_factor (p : PositiveRoot n) (hp : p.val.1.val+1 = p.val.2.val)
    (h : Law R F m P) (he : F p.val.2 = F p.val.1 + 1) :
    ∃ Q : Mat n → ι → ℂ, (∀ k, Reg (fun A => Q A k)) ∧
      ∀ A, Strict A → P A = A p.val.1 p.val.2 • Q A := by
  choose g hg hh using fun k => (h.reg k).diff p.val.1 p.val.2
  refine ⟨fun A k => g k A, hg, ?_⟩
  intro A ha
  have hz := h.vanish hp he (ha.erased p) (by simp)
  funext k
  simpa only [hz, Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul] using hh k A

omit [DecidableEq ι] in
lemma reg_mv_line {Q : Mat n → ι → ℂ} (hq : ∀ i, Reg (fun A => Q A i))
    (M : Matrix ι ι ℂ) (A B : Mat n) (i : ι) :
    Curve (fun t : ℂ => (M *ᵥ Q (A + t • B)) i) :=
  Curve.sum _ (fun j t => M i j * Q (A + t • B) j)
    fun j _ => (Curve.const _).mul ((hq j).line A B)

lemma Law.divide (p : PositiveRoot n) (hp : p.val.1.val+1 = p.val.2.val)
    (h : Law R F m P) {Q : Mat n → ι → ℂ} (hq : ∀ k, Reg (fun A => Q A k))
    (hd : ∀ A, Strict A → P A = A p.val.1 p.val.2 • Q A) :
    Law R (F + rootCoord p) (m-1) Q := by
  refine ⟨hq, ?_, ?_⟩
  · intro A ha t ht
    have aux (X : Mat n) (hx : Strict X) (hg : Generic X) : Q (t • X) = t ^ (m-1) • Q X := by
      have hh := h.hom X hx t ht
      rw [hd _ (hx.smul t), hd _ hx, Matrix.smul_apply, smul_eq_mul,
        smul_smul] at hh
      apply smul_right_injective _ (mul_ne_zero ht (hg _ _ hp))
      dsimp only
      rw [hh, zpow_sub₀ ht, zpow_one, smul_smul]
      congr 1
      field_simp
    funext k
    have hh : ∀ᶠ u : ℂ in cofinite, Q (t • A + u • t • e n) k =
        t ^ (m-1) * Q (A + u • e n) k := by
      filter_upwards [generic_line A] with u hu
      rw [smul_comm u t, ← smul_add, aux _ (ha.line strict_e u) hu, Pi.smul_apply, smul_eq_mul]
    simpa using ((hq k).line (t • A) (t • e n)).extend
      ((Curve.const _).mul ((hq k).line A (e n))) hh
  · intro b hb A B ha hc hab
    have aux (X Y : Mat n) (hx : Strict X) (hy : Strict Y) (hd' : b * X = Y * b)
        (hg : Generic X) : R.act b *ᵥ Q X = charW (F + rootCoord p) b • Q Y := by
      have hh := h.equiv b hb X Y hx hy hd'
      rw [hd X hx, hd Y hy, hb.simple hx hy hd' p hp, mulVec_smul, smul_smul,
        ← mul_assoc, ← hb.plus, mul_comm, ← smul_smul] at hh
      exact smul_right_injective _ (hg _ _ hp) hh
    let Z := b * e n * b⁻¹
    have hz : Strict Z := (strict_e.left hb.1).right hb.inv
    have he : Z * b = b * e n := by
      rw [show Z = _ from rfl, Matrix.mul_assoc _ b⁻¹ b, nonsing_inv_mul b hb.unit, mul_one]
    funext k
    have hh : ∀ᶠ u : ℂ in cofinite, (R.act b *ᵥ Q (A + u • e n)) k =
        charW (F + rootCoord p) b * Q (B + u • Z) k := by
      filter_upwards [generic_line A] with u hu
      exact congrFun (aux _ _ (ha.line strict_e u) (hc.line hz u) (by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, he, hab]) hu) k
    simpa using (reg_mv_line hq (R.act b) A (e n) k).extend
      ((Curve.const _).mul ((hq k).line B Z)) hh

lemma layer_step (R : Rep n ι) (F : Fin n → ℤ) (m : ℤ)
    (p : PositiveRoot n) (hp : p.val.1.val+1 = p.val.2.val)
    (he : F p.val.2 = F p.val.1 + 1) :
    layer R F m = layer R (F + rootCoord p) (m-1) := by
  apply le_antisymm
  · rintro _ ⟨P,h,rfl⟩
    obtain ⟨Q,hq,hd⟩ := law_factor p hp h he
    exact ⟨Q, h.divide p hp hq hd, by rw [hd _ strict_e]; simp [e, hp]⟩
  · rintro _ ⟨Q,h,rfl⟩
    refine ⟨fun A => A p.val.1 p.val.2 • Q A, ⟨fun k => (Reg.coord _ _).mul (h.reg k),
      ?_, ?_⟩, by simp [e, hp]⟩
    · intro A ha t ht
      rw [h.hom A ha t ht, Matrix.smul_apply, smul_eq_mul, smul_smul, smul_smul, zpow_sub₀ ht,
        zpow_one]
      congr 1
      field_simp
    · intro b hb A B ha hc hab
      rw [mulVec_smul, h.equiv b hb A B ha hc hab, hb.simple ha hc hab p hp, hb.plus,
        smul_smul, smul_smul]
      congr 1
      ring

lemma layer_sort (R : Rep n ι) {F G : Fin n → ℤ} (hs : Pieri.Straight F G) (m : ℤ) :
    layer R F m = layer R G (m + rowStat G - rowStat F) := by
  induction hs generalizing m with
  | done _ => rw [add_sub_cancel_right]
  | @step F G p hp he _ ih =>
    have hr : rowStat (rootCoord p) = -1 := by
      simp [rowStat, rootCoord, mul_sub, mul_ite, sum_sub_distrib]
      omega
    have hs : rowStat (F + rootCoord p) = rowStat F + rowStat (rootCoord p) := row_add _ _
    rw [layer_step R F m p hp he, ih, hs, hr]
    congr 1
    omega

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Polynomial
noncomputable section
namespace Stretch.Cov

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def entry (i j : Fin n) (A : Mat n) : ℂ :=
  if i < j then
    ((j.val : ℂ) - i.val)⁻¹ * ∑ k : Fin n, if i < k then A i k * entry k j A else 0
  else if i = j then 1 else 0
termination_by n - i.val
decreasing_by omega

def u (A : Mat n) : Mat n := Matrix.of fun i j => entry i j A
def H (n : ℕ) : Mat n := diagonal fun i => (i.val : ℂ)

lemma reg_u (i j : Fin n) : Reg (fun A => u A i j) := by
  change Reg (entry i j)
  induction i using (measure (fun i : Fin n => n - i.val)).wf.induction with
  | h i ih =>
    conv => arg 1; ext A; rw [entry]
    split
    · apply Reg.mul (.const _)
      refine Reg.sum _ (fun k A => if i < k then A i k * entry k j A else 0) ?_
      intro k _
      split
      · exact (Reg.coord i k).mul (ih k (show n-k.val < n-i.val by omega))
      · exact .const _
    · exact .const _

lemma u_diag (A : Mat n) (i) : u A i i = 1 := by rw [u, of_apply, entry, if_neg (lt_irrefl _), if_pos rfl]

lemma u_upper (A : Mat n) : (u A).IsUpperTriangular := by
  intro i j h
  change j < i at h
  rw [u, of_apply, entry, if_neg h.not_gt, if_neg h.ne']

lemma diff_ne {i j : Fin n} (h : i < j) : (j.val : ℂ) - i.val ≠ 0 := by
  rw [sub_ne_zero, Nat.cast_inj.ne]
  omega

lemma diagonalizes_iff (A U : Mat n) : (H n + A) * U = U * H n ↔
    ∀ i j, (A * U) i j = ((j.val : ℂ) - i.val) * U i j := by
  rw [Matrix.add_mul, ← Matrix.ext_iff]
  simp only [H, Matrix.add_apply, diagonal_mul, mul_diagonal]
  exact forall_congr' fun i => forall_congr' fun j => by constructor <;> intro h <;> linear_combination h

lemma diagonalizes {A : Mat n} (ha : Strict A) : (H n + A) * u A = u A * H n := by
  apply (diagonalizes_iff _ _).mpr
  intro i j
  rw [Matrix.mul_apply]
  by_cases h : i < j
  · change _ = _ * entry i j A
    rw [entry, if_pos h, mul_inv_cancel_left₀ (diff_ne h)]
    refine sum_congr rfl fun k _ => ?_
    split
    · rfl
    · rename_i hk
      rw [ha i k (le_of_not_gt hk), zero_mul]
  · have hz : ((j.val : ℂ) - i.val) * u A i j = 0 := by
      by_cases he : i = j
      · simp [he]
      · rw [u_upper A (show j < i by omega), mul_zero]
    rw [hz]
    apply sum_eq_zero
    intro k _
    by_cases hk : k ≤ i
    · rw [ha i k hk, zero_mul]
    · rw [u_upper A (show j < k by omega), mul_zero]

lemma unique {A U V : Mat n} (ha : Strict A) (hu : U.IsUpperTriangular)
    (hv : V.IsUpperTriangular) (hd : ∀ i, U i i = V i i)
    (he : (H n + A) * U = U * H n) (hf : (H n + A) * V = V * H n) :
    U = V := by
  ext i j
  induction i using (measure (fun i : Fin n => n - i.val)).wf.induction with
  | h i ih =>
    rcases lt_trichotomy i j with h | h | h
    · apply mul_left_cancel₀ (diff_ne h)
      rw [← (diagonalizes_iff _ _).mp he, ← (diagonalizes_iff _ _).mp hf,
        Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : i < k
      · rw [ih k (show n-k.val < n-i.val by omega)]
      · simp [ha i k (le_of_not_gt hk)]
    · subst j; exact hd i
    · rw [hu h, hv h]

lemma diag_mul {b c : Mat n} (hb : b.IsUpperTriangular) (hc : c.IsUpperTriangular)
    (i : Fin n) : (b * c) i i = b i i * c i i := by
  rw [Matrix.mul_apply, sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hb h, zero_mul]
    · rw [hc h, mul_zero]
  · simp

def shiftH (b : Mat n) := (b * H n - H n * b) * b⁻¹

lemma Borel.shift {b : Mat n} (hb : Borel b) : Strict (shiftH b) := by
  apply Strict.right _ hb.inv
  intro i j h
  rw [Matrix.sub_apply, H, mul_diagonal, diagonal_mul]
  rcases h.eq_or_lt with h | h
  · subst j; ring
  · rw [hb.1 h]; ring

lemma transform {A B b : Mat n} (ha : Strict A) (hc : Strict B) (hb : Borel b)
    (hd : b * A = B * b) (t : ℂ) :
    b * u (t • A) = u (shiftH b + t • B) * diagonal b.diag := by
  have hs := hb.shift.line hc t
  have he : (H n + (shiftH b + t • B)) * b = b * (H n + t • A) := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hd, shiftH, Matrix.mul_assoc _ b⁻¹ b, nonsing_inv_mul b hb.unit, mul_one]
    abel
  apply unique hs (hb.1.mul (u_upper _)) ((u_upper _).mul (blockTriangular_diagonal _))
  · intro i
    rw [diag_mul hb.1 (u_upper _), diag_mul (u_upper _) (blockTriangular_diagonal _),
      u_diag, u_diag, diagonal_apply_eq, diag_apply, one_mul, mul_one]
  · rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, diagonalizes (ha.smul t), Matrix.mul_assoc]
  · have hh : H n * diagonal b.diag = diagonal b.diag * H n := by
      ext i j
      rw [H, diagonal_mul, mul_diagonal, diagonal_apply]
      split <;> subst_vars <;> ring
    rw [← Matrix.mul_assoc, diagonalizes hs, Matrix.mul_assoc, hh, Matrix.mul_assoc]

def expE (n : ℕ) (t : ℂ) : Mat n := Matrix.of fun i j =>
  if i ≤ j then t ^ (j.val-i.val) / ((j.val-i.val).factorial : ℂ) else 0

lemma u_exp (t : ℂ) : u (t • e n) = expE n t := by
  have ha := (strict_e (n := n)).smul t
  have hu : (expE n t).IsUpperTriangular := by
    intro i j h
    exact if_neg (not_le_of_gt (show j < i from h))
  apply unique ha (u_upper _) hu _ (diagonalizes ha)
  · apply (diagonalizes_iff _ _).mpr
    intro i j
    rw [Matrix.mul_apply]
    by_cases h : i < j
    · let k : Fin n := ⟨i.val + 1, by omega⟩
      have hk : i.val+1 = k.val := rfl
      rw [sum_eq_single k]
      · have hl : k ≤ j := by omega
        simp only [e, expE, of_apply, Matrix.smul_apply, smul_eq_mul, hk, if_true, hl, h.le,
          mul_one]
        have he : j.val-i.val = j.val-k.val+1 := by omega
        have hc : (j.val : ℂ) - i.val = ((j.val-k.val+1 : ℕ) : ℂ) := by
          rw [← he, Nat.cast_sub (show i.val ≤ j.val by omega)]
        rw [he, hc, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have hn : ((j.val-k.val+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j.val-k.val)
        field_simp
      · intro l _ hl
        simp [e, show i.val + 1 ≠ l.val by omega]
      · simp
    · have hz : ((j.val : ℂ) - i.val) * expE n t i j = 0 := by
        rcases (le_of_not_gt h).eq_or_lt with h' | h'
        · simp [h']
        · rw [hu h', mul_zero]
      rw [hz]
      apply sum_eq_zero
      intro k _
      by_cases hk : k ≤ i
      · rw [ha i k hk, zero_mul]
      · rw [hu (show j < k by omega), mul_zero]
  · intro i
    simp [u_diag, expE]

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Polynomial
noncomputable section
namespace Stretch.Cov

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Classical in
def radial (f : Mat n → ℂ) (A : Mat n) : ℂ[X] :=
  if h : Curve (fun t : ℂ => f (t • A)) then h.choose else 0

lemma Reg.eval {f : Mat n → ℂ} (hf : Reg f) (A : Mat n) (t : ℂ) :
    (radial f A).eval t = f (t • A) := by
  have hc : Curve (fun u : ℂ => f (u • A)) := by simpa using hf.line 0 A
  rw [radial, dif_pos hc]
  exact hc.choose_spec t

lemma Reg.radial_data {f : Mat n → ℂ} (hf : Reg f) :
    (∀ r, Reg (fun A => (radial f A).coeff r)) ∧
    ∃ d, ∀ A, (radial f A).natDegree ≤ d := by
  induction hf with
  | const c =>
    have he (A : Mat n) : radial (fun _ => c) A = C c := by
      apply Polynomial.funext
      intro t
      rw [(Reg.const c).eval, eval_C]
    simp only [he]
    exact ⟨fun _ => .const _, 0, by simp⟩
  | coord i j =>
    have he (A : Mat n) : radial (fun B => B i j) A = C (A i j) * X := by
      apply Polynomial.funext
      intro t
      rw [(Reg.coord i j).eval, eval_mul, eval_C, eval_X, Matrix.smul_apply, smul_eq_mul, mul_comm]
    simp only [he]
    refine ⟨fun r => ?_, 1, fun A => natDegree_mul_le.trans (by simp)⟩
    simp only [coeff_C_mul]
    exact (Reg.coord i j).mul (.const _)
  | @add f g hf hg ih jh =>
    have he (A : Mat n) : radial (fun B => f B + g B) A = radial f A + radial g A := by
      apply Polynomial.funext
      intro t
      rw [(hf.add hg).eval, eval_add, hf.eval, hg.eval]
    obtain ⟨h, d, hd⟩ := ih
    obtain ⟨k, s, hs⟩ := jh
    simp only [he, coeff_add]
    exact ⟨fun r => (h r).add (k r), max d s,
      fun A => (natDegree_add_le _ _).trans (max_le_max (hd A) (hs A))⟩
  | @mul f g hf hg ih jh =>
    have he (A : Mat n) : radial (fun B => f B * g B) A = radial f A * radial g A := by
      apply Polynomial.funext
      intro t
      rw [(hf.mul hg).eval, eval_mul, hf.eval, hg.eval]
    obtain ⟨h, d, hd⟩ := ih
    obtain ⟨k, s, hs⟩ := jh
    simp only [he, coeff_mul]
    refine ⟨fun r => ?_, d+s, fun A => natDegree_mul_le.trans (Nat.add_le_add (hd A) (hs A))⟩
    exact Reg.sum _ (fun x : ℕ × ℕ => fun A =>
      (radial f A).coeff x.1 * (radial g A).coeff x.2) fun x _ => (h x.1).mul (k x.2)

lemma Reg.scale {f : Mat n → ℂ} (hf : Reg f) (A : Mat n) (t : ℂ) (r : ℕ) :
    (radial f (t • A)).coeff r = t ^ r * (radial f A).coeff r := by
  have he : radial f (t • A) = (radial f A).comp (C t * X) := by
    apply Polynomial.funext
    intro x
    rw [hf.eval, eval_comp, eval_mul, eval_C, eval_X, hf.eval, smul_smul, mul_comm]
  rw [he]
  generalize radial f A = p
  induction p using Polynomial.induction_on' with
  | add p q h k => rw [add_comp, coeff_add, coeff_add, h, k, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← map_pow, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split <;> subst_vars <;> ring

def revLine (f : Mat n → ℂ) (d : ℕ) (A B : Mat n) (t : ℂ) : ℂ :=
  ∑ i ∈ range (d+1), (radial f (A + t • B)).coeff i * t^(d-i)

lemma Reg.rev_curve {f : Mat n → ℂ} (hf : Reg f) (d : ℕ) (A B : Mat n) :
    Curve (revLine f d A B) :=
  Curve.sum _ (fun i t => (radial f (A + t • B)).coeff i * t^(d-i)) fun i _ =>
    ((hf.radial_data.1 i).line A B).mul ⟨X^(d-i), by simp⟩

lemma rev_zero (f : Mat n → ℂ) (d : ℕ) (A B : Mat n) :
    revLine f d A B 0 = (radial f A).coeff d := by
  unfold revLine
  rw [sum_eq_single d]
  · simp
  · intro i hi he
    simp [zero_pow (show d-i ≠ 0 by have := mem_range.mp hi; omega)]
  · simp

lemma Reg.rev_eval {f : Mat n → ℂ} (hf : Reg f) {d : ℕ}
    (hd : ∀ X, Strict X → (radial f X).natDegree ≤ d)
    {A B : Mat n} (ha : Strict A) (hb : Strict B) {t : ℂ} (ht : t ≠ 0) :
    revLine f d A B t = t^d * f (B + t⁻¹ • A) := by
  have he : B + t⁻¹ • A = t⁻¹ • (A + t • B) := by
    rw [smul_add, inv_smul_smul₀ ht, add_comm]
  rw [he, ← hf.eval, eval_eq_sum_range' (Nat.lt_succ_of_le (hd _ (ha.line hb t))), mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [inv_pow, pow_sub₀ _ ht (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

def diagWeight (R : Rep n ι) (F : Fin n → ℤ) (v : ι → ℂ) :=
  ∀ b, Borel b → R.act (diagonal b.diag) *ᵥ v = charW F b • v

def orbit (R : Rep n ι) (v : ι → ℂ) (i : ι) (A : Mat n) :=
  (R.act (u A) *ᵥ v) i

lemma regular (R : Rep n ι) (v : ι → ℂ) (i : ι) : Reg (orbit R v i) :=
  Reg.sum univ (fun j A => R.act (u A) i j * v j)
    fun j _ => ((R.poly i j).comp reg_u).mul (.const _)

def leading (R : Rep n ι) (v : ι → ℂ) (d : ℕ) (A : Mat n) (i : ι) :=
  (radial (orbit R v i) A).coeff d

def Bound (R : Rep n ι) (v : ι → ℂ) (d : ℕ) :=
  ∀ i A, Strict A → (radial (orbit R v i) A).natDegree ≤ d

lemma bound_exists (R : Rep n ι) (v : ι → ℂ) : ∃ d, Bound R v d := by
  choose d hd using fun i => (regular R v i).radial_data.2
  exact ⟨univ.sup d, fun i A _ => (hd i A).trans (le_sup (f := d) (mem_univ i))⟩

variable {R : Rep n ι} {F : Fin n → ℤ} {v : ι → ℂ}

lemma top_law (hv : diagWeight R F v) {d : ℕ} (hd : Bound R v d) :
    Law R F d (leading R v d) := by
  refine ⟨fun i => (regular R v i).radial_data.1 _, ?_, ?_⟩
  · intro A _ t _
    funext i
    rw [Pi.smul_apply, smul_eq_mul, zpow_natCast]
    exact (regular R v i).scale A t d
  intro b hb A B ha hc he
  let f (t : ℂ) (i : ι) := revLine (orbit R v i) d A 0 t
  let g (t : ℂ) (i : ι) := revLine (orbit R v i) d B (shiftH b) t
  have eq : ∀ᶠ t : ℂ in cofinite, R.act b *ᵥ f t = charW F b • g t := by
    filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t ht
    have hf : f t = t^d • (R.act (u (t⁻¹ • A)) *ᵥ v) := by
      funext i
      unfold f
      rw [(regular R v i).rev_eval (hd i) ha
        (show Strict 0 from fun _ _ _ => rfl) ht, zero_add]
      rfl
    have hg : g t = t^d • (R.act (u (shiftH b + t⁻¹ • B)) *ᵥ v) :=
      funext fun i => (regular R v i).rev_eval (hd i) hc hb.shift ht
    rw [hf, hg, mulVec_smul, mulVec_mulVec, ← map_mul, transform ha hc hb he, map_mul,
      ← mulVec_mulVec, hv b hb, mulVec_smul, smul_comm]
  funext i
  have hf : Curve (fun t => (R.act b *ᵥ f t) i) :=
    Curve.sum univ (fun j t => R.act b i j * f t j)
      fun j _ => (Curve.const _).mul ((regular R v j).rev_curve d A 0)
  have hg : Curve (fun t => charW F b * g t i) :=
    (Curve.const _).mul ((regular R v i).rev_curve d B _)
  have hh := hf.extend hg (eq.mono fun _ ht => congrFun ht i)
  have h0 : f 0 = leading R v d A := funext fun _ => rev_zero _ _ _ _
  rw [h0, show g 0 = leading R v d B from funext fun _ => rev_zero _ _ _ _] at hh
  exact hh

lemma bound_at_e (hv : diagWeight R F v) (m : ℕ)
    (h : ∀ i, (radial (orbit R v i) (e n)).natDegree ≤ m) : Bound R v m := by
  obtain ⟨d, hd⟩ := bound_exists R v
  induction d with
  | zero => exact fun i A ha => (hd i A ha).trans (Nat.zero_le _)
  | succ d ih =>
    by_cases hm : d+1 ≤ m
    · exact fun i A ha => (hd i A ha).trans hm
    have hz : leading R v (d+1) (e n) = 0 :=
      funext fun i => coeff_eq_zero_of_natDegree_lt ((h i).trans_lt (lt_of_not_ge hm))
    apply ih
    intro i A ha
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | hlt
    · exact congrFun ((top_law hv hd).zero hz ha) i
    · exact coeff_eq_zero_of_natDegree_lt ((hd i A ha).trans_lt hlt)

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Polynomial Module
noncomputable section
namespace Stretch.Cov

abbrev Space (ι : Type) := Submodule ℂ (ι → ℂ)
variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]

def Stable (R : Rep n ι) (W : Space ι) : Prop :=
  ∀ A v, v ∈ W → R.act A *ᵥ v ∈ W

def weight (R : Rep n ι) (W : Space ι) (F : Fin n → ℤ) : Space ι where
  carrier := {v | v ∈ W ∧ diagWeight R F v}
  zero_mem' := ⟨W.zero_mem, by intros b _; simp⟩
  add_mem' := by
    rintro v w ⟨h,hv⟩ ⟨k,hw⟩
    exact ⟨W.add_mem h k, fun b hb => by rw [mulVec_add, hv b hb, hw b hb, smul_add]⟩
  smul_mem' := by
    rintro c v ⟨h,hv⟩
    exact ⟨W.smul_mem _ h, fun b hb => by rw [mulVec_smul, hv b hb, smul_comm]⟩

def wt (R : Rep n ι) (W : Space ι) (F : Fin n → ℤ) := finrank ℂ (weight R W F)

def dim (R : Rep n ι) (W : Space ι) (F : Fin n → ℤ) (m : ℤ) :=
  finrank ℂ (layer R F m ⊓ W : Space ι)

def Good (R : Rep n ι) (W : Space ι) (F : Fin n → ℤ) :=
  ∀ s : Finset ℤ, ∑ m ∈ s, dim R W F m ≤ wt R W F

def coeff (R : Rep n ι) (d : ℕ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun v := leading R v d (e n)
  map_add' v w := by
    funext i
    have he : radial (orbit R (v+w) i) (e n) =
        radial (orbit R v i) (e n) + radial (orbit R w i) (e n) := by
      apply Polynomial.funext
      intro t
      simp only [eval_add, (regular _ _ _).eval, orbit, mulVec_add, Pi.add_apply]
    exact (congrArg (fun p : ℂ[X] => p.coeff d) he).trans (coeff_add _ _ _)
  map_smul' c v := by
    funext i
    have he : radial (orbit R (c • v) i) (e n) = c • radial (orbit R v i) (e n) := by
      apply Polynomial.funext
      intro t
      simp only [eval_smul, (regular _ _ _).eval, orbit, mulVec_smul, Pi.smul_apply]
    exact (congrArg (fun p : ℂ[X] => p.coeff d) he).trans (coeff_smul _ _ _)

lemma coeff_apply (R : Rep n ι) (d : ℕ) (v : ι → ℂ) (i : ι) :
    coeff R d v i = (radial (orbit R v i) (e n)).coeff d := rfl

lemma radial_e (R : Rep n ι) (v : ι → ℂ) (i : ι) (t : ℂ) :
    (radial (orbit R v i) (e n)).eval t = (R.act (expE n t) *ᵥ v) i := by
  rw [(regular R v i).eval, orbit, u_exp]

lemma exp_zero : expE n 0 = 1 := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · simp [expE, h.ne, zero_pow (show j.val-i.val ≠ 0 by omega)]
  · subst j; simp [expE]
  · simp [expE, h.not_ge, h.ne']

lemma coeff_zero (R : Rep n ι) (v : ι → ℂ) : coeff R 0 v = v := by
  ext i
  rw [coeff_apply, coeff_zero_eq_eval_zero, radial_e, exp_zero, map_one, one_mulVec]

lemma coeff_mem {R : Rep n ι} {W : Space ι} (hs : Stable R W)
    {v : ι → ℂ} (hv : v ∈ W) (d : ℕ) : coeff R d v ∈ W := by
  obtain ⟨U,hU⟩ := W.exists_isCompl
  let f := W.projection U hU
  have he : f (coeff R d v) = coeff R d v := by
    rw [← LinearMap.toMatrix'_mulVec]
    funext i
    have hp : (∑ j, C (LinearMap.toMatrix' f i j) * radial (orbit R v j) (e n)) =
        radial (orbit R v i) (e n) := by
      apply Polynomial.funext
      intro t
      simp only [eval_finsetSum, eval_mul, eval_C, radial_e]
      change (LinearMap.toMatrix' f *ᵥ (R.act (expE n t) *ᵥ v)) i = _
      rw [LinearMap.toMatrix'_mulVec]
      exact congrFun (Submodule.projection_apply_left hU ⟨_, hs _ _ hv⟩) i
    have hh := congrArg (fun p : ℂ[X] => p.coeff d) hp
    simp only [finsetSum_coeff, coeff_C_mul] at hh
    exact hh
  rw [← he]
  exact (W.projectionOnto U hU _).property

def filt (R : Rep n ι) (W : Space ι) (F : Fin n → ℤ) (d : ℕ) : Space ι where
  carrier := {v | v ∈ weight R W F ∧ ∀ j, d ≤ j → coeff R j v = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => map_zero _⟩
  add_mem' := by
    rintro v w ⟨h,hv⟩ ⟨k,hw⟩
    exact ⟨Submodule.add_mem _ h k, fun j hj => by rw [map_add, hv j hj, hw j hj, add_zero]⟩
  smul_mem' := by
    rintro c v ⟨h,hv⟩
    exact ⟨Submodule.smul_mem _ c h, fun j hj => by rw [map_smul, hv j hj, smul_zero]⟩

lemma filt_zero (R : Rep n ι) (W : Space ι) (F : Fin n → ℤ) : filt R W F 0 = ⊥ := by
  apply bot_unique
  intro v hv
  exact (coeff_zero R v).symm.trans (hv.2 0 le_rfl)

lemma filt_step (R : Rep n ι) (W : Space ι) (F : Fin n → ℤ) (d : ℕ) :
    filt R W F (d+1) ⊓ LinearMap.ker (coeff R d) = filt R W F d := by
  ext v
  constructor
  · rintro ⟨⟨h,hv⟩,he⟩
    refine ⟨h, fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl | h
    · exact he
    · exact hv j h
  · rintro ⟨h,hv⟩
    exact ⟨⟨h, fun j hj => hv j (by omega)⟩, hv d le_rfl⟩

omit [DecidableEq ι] in
lemma rank_split (S : Space ι) (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) :
    finrank ℂ (S.map f) + finrank ℂ (S ⊓ LinearMap.ker f : Space ι) = finrank ℂ S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

lemma inject_grade {R : Rep n ι} {W : Space ι} (hs : Stable R W)
    (F : Fin n → ℤ) (d : ℕ) :
    (filt R W F (d+1)).map (coeff R d) ≤ layer R F d ⊓ W := by
  rintro _ ⟨v, ⟨⟨hw,hv⟩,he⟩, rfl⟩
  have hb : Bound R v d := by
    apply bound_at_e hv
    intro i
    exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj => congrFun (he j hj) i
  exact ⟨⟨_, top_law hv hb, rfl⟩, coeff_mem hs hw d⟩

lemma jump_eq (R : Rep n ι) (W : Space ι) (F : Fin n → ℤ) (d : ℕ) :
    finrank ℂ ((filt R W F (d+1)).map (coeff R d)) + finrank ℂ (filt R W F d) =
    finrank ℂ (filt R W F (d+1)) := by
  rw [← filt_step R W F d, rank_split]

lemma exhaust (R : Rep n ι) (W : Space ι) (F : Fin n → ℤ) :
    ∃ D, ∀ d ≥ D, filt R W F d = weight R W F := by
  let a (i j : ι) := (radial (fun A => R.act (u A) i j) (e n)).natDegree
  refine ⟨(univ.sup fun i => univ.sup (a i)) + 1, ?_⟩
  intro d hd
  refine le_antisymm (fun _ h => h.1) ?_
  intro v hv
  refine ⟨hv, ?_⟩
  intro r hr
  funext i
  have he : radial (orbit R v i) (e n) =
      ∑ j, C (v j) * radial (fun A => R.act (u A) i j) (e n) := by
    apply Polynomial.funext
    intro t
    rw [(regular R v i).eval, eval_finsetSum]
    unfold orbit mulVec dotProduct
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, ((R.poly i j).comp reg_u).eval, mul_comm]
  rw [coeff_apply, he, finsetSum_coeff]
  apply sum_eq_zero
  intro j _
  have hij : a i j ≤ univ.sup (a i) := le_sup (mem_univ j)
  have hi : univ.sup (a i) ≤ univ.sup fun i => univ.sup (a i) := le_sup (f := fun i => univ.sup (a i)) (mem_univ i)
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (show a i j < r by omega), mul_zero]

def degrees (d : ℕ) : Finset ℤ := (range d).image Nat.cast

lemma sum_degrees (f : ℤ → ℕ) (d : ℕ) :
    ∑ m ∈ degrees d, f m = ∑ i ∈ range d, f i :=
  sum_image (fun _ _ _ _ h => Int.ofNat_injective h)

lemma lower {R : Rep n ι} {W : Space ι} (hs : Stable R W)
    (F : Fin n → ℤ) : ∃ D, ∀ d ≥ D, wt R W F ≤ ∑ m ∈ degrees d, dim R W F m := by
  obtain ⟨D,hD⟩ := exhaust R W F
  refine ⟨D, fun d hd => ?_⟩
  rw [wt, ← hD d hd, sum_degrees]
  clear hd
  induction d with
  | zero => simp [filt_zero]
  | succ d ih =>
    rw [sum_range_succ, ← jump_eq, add_comm]
    exact Nat.add_le_add ih (Submodule.finrank_mono (inject_grade hs F d))

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Polynomial Module
noncomputable section
namespace Stretch.Cov

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Rep n ι} {W : Space ι} {F : Fin n → ℤ}

lemma exact_of_sum {f g : ℤ → ℕ} {d : ℕ} (hl : ∃ s : Finset ℤ, d ≤ ∑ i ∈ s, f i)
    (hu : ∀ s : Finset ℤ, ∑ i ∈ s, g i ≤ d) (h : ∀ i, f i ≤ g i) (m : ℤ) : f m = g m := by
  obtain ⟨s,hs⟩ := hl
  have he : ∑ i ∈ insert m s, f i = ∑ i ∈ insert m s, g i :=
    le_antisymm (sum_le_sum fun i _ => h i)
      ((hu _).trans (hs.trans (sum_le_sum_of_subset (subset_insert _ _))))
  exact (sum_eq_sum_iff_of_le fun i _ => h i).mp he m (mem_insert_self ..)

lemma exact_dim (hs : Stable R W) {g : ℤ → ℕ}
    (hu : ∀ s : Finset ℤ, ∑ i ∈ s, g i ≤ wt R W F)
    (h : ∀ m, dim R W F m ≤ g m) : dim R W F = g := by
  obtain ⟨D,hD⟩ := lower hs F
  exact funext (exact_of_sum ⟨degrees D,hD _ le_rfl⟩ hu h)

lemma Good.saturate (h : Good R W F) (hs : Stable R W) (m : ℕ) :
    (filt R W F (m+1)).map (coeff R m) = layer R F m ⊓ W := by
  let f (i : ℕ) := finrank ℂ ((filt R W F (i+1)).map (coeff R i))
  have he (d : ℕ) : ∑ i ∈ range d, f i = finrank ℂ (filt R W F d) := by
    induction d with
    | zero => rw [filt_zero R W F]; simp
    | succ d ih => rw [sum_range_succ, ih, add_comm]; exact jump_eq _ _ _ _
  obtain ⟨D,hD⟩ := exhaust R W F
  let d := max D (m+1)
  have hle (i : ℕ) (_ : i ∈ range d) : f i ≤ dim R W F i :=
    Submodule.finrank_mono (inject_grade hs F i)
  have eq : ∑ i ∈ range d, f i = ∑ i ∈ range d, dim R W F i := by
    apply le_antisymm (sum_le_sum hle)
    rw [he, hD d (le_max_left ..), ← sum_degrees]
    exact h _
  exact Submodule.eq_of_le_of_finrank_le (inject_grade hs F m)
    ((sum_eq_sum_iff_of_le hle).mp eq m (mem_range.mpr (lt_of_lt_of_le
      (Nat.lt_succ_self m) (le_max_right ..)))).ge

lemma Good.jump (h : Good R W F) (hs : Stable R W) (m : ℕ) :
    dim R W F m + finrank ℂ (filt R W F m) = finrank ℂ (filt R W F (m+1)) := by
  rw [dim, ← h.saturate hs m, jump_eq]

lemma layer_neg (R : Rep n ι) (F : Fin n → ℤ) {m : ℤ} (hm : m < 0) :
    layer R F m = ⊥ := by
  apply bot_unique
  rintro _ ⟨P,h,rfl⟩
  change P _ = 0
  ext i
  have hf : Curve (fun t : ℂ => t ^ (-m).toNat * P (t • e n) i) :=
    Curve.mul ⟨X^(-m).toNat, by simp⟩ (by simpa using (h.reg i).line 0 (e n))
  have he : ∀ᶠ t : ℂ in cofinite, t ^ (-m).toNat * P (t • e n) i = P (e n) i := by
    filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t ht
    rw [h.hom _ strict_e t ht, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ ht, neg_add_cancel,
      zpow_zero, one_mul]
  have hh := hf.extend (Curve.const _) he
  simpa [zero_pow (show (-m).toNat ≠ 0 by omega)] using hh.symm

lemma layer_zero_iff (R : Rep n ι) (F : Fin n → ℤ) (v : ι → ℂ) :
    v ∈ layer R F 0 ↔ ∀ b, Borel b → R.act b *ᵥ v = charW F b • v := by
  constructor
  · rintro ⟨P,h,rfl⟩ b hb
    have he : P 0 = P (e n) := by
      ext i
      have hh : ∀ᶠ t : ℂ in cofinite, P (0 + t • e n) i = P (e n) i := by
        filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t ht
        rw [zero_add, h.hom _ strict_e t ht, zpow_zero, one_smul]
      simpa using ((h.reg i).line 0 (e n)).extend (.const _) hh
    rw [← he]
    have hz : Strict (0 : Mat n) := fun _ _ _ => rfl
    exact h.equiv b hb 0 0 hz hz (by simp)
  · intro h
    exact ⟨fun _ => v, ⟨fun _ => .const _, by intros; simp, fun b hb _ _ _ _ _ => h b hb⟩, rfl⟩

def perm (σ : Equiv.Perm (Fin n)) : Mat n :=
  Matrix.of fun i j => if σ i = j then 1 else 0

lemma perm_inv (σ : Equiv.Perm (Fin n)) : perm σ.symm * perm σ = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single (σ.symm i)]
  · simp [perm, Matrix.one_apply]
  · intro k _ hk
    simp [perm, Ne.symm hk]
  · simp

lemma weight_perm (hs : Stable R W) (F : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    wt R W F ≤ wt R W (F ∘ σ) := by
  let f := (R.act (perm σ)).mulVecLin
  have hf : Function.Injective f := by
    have hh : Function.LeftInverse (R.act (perm σ.symm)).mulVecLin f := by
      intro v
      simp only [f, mulVecLin_apply, mulVec_mulVec, ← map_mul, perm_inv, map_one, one_mulVec]
    exact hh.injective
  have hw : (weight R W F).map f ≤ weight R W (F ∘ σ) := by
    rintro _ ⟨v, ⟨hv,h⟩,rfl⟩
    refine ⟨hs _ _ hv, fun b hb => ?_⟩
    let d := fun i => b (σ.symm i) (σ.symm i)
    have hd : Borel (diagonal d) :=
      ⟨blockTriangular_diagonal _, fun i => by rw [diagonal_apply_eq]; exact hb.2 _⟩
    have he : diagonal b.diag * perm σ = perm σ * diagonal d := by
      ext i j
      rw [diagonal_mul, mul_diagonal, perm, of_apply]
      split
      · subst j; simp [d]
      · simp
    have hc : charW F (diagonal d) = charW (F ∘ σ) b := by
      unfold charW
      rw [← Equiv.prod_comp σ (fun i => diagonal d i i ^ F i)]
      simp [d]
    have hh := h _ hd
    rw [diag_diagonal, hc] at hh
    rw [show f v = _ from mulVecLin_apply _ _, mulVec_mulVec, ← map_mul, he,
      map_mul, ← mulVec_mulVec, hh, mulVec_smul]
  have he := rank_split (weight R W F) f
  rw [LinearMap.ker_eq_bot.mpr hf, inf_bot_eq] at he
  simp only [finrank_bot, add_zero] at he
  rw [wt, ← he]
  exact Submodule.finrank_mono hw

lemma wt_sort (hs : Stable R W) {G : Fin n → ℤ} (h : Pieri.Straight F G) :
    wt R W F = wt R W G := by
  induction h with
  | done _ => rfl
  | @step F G p hp he _ ih =>
    have eq : F + rootCoord p = F ∘ Equiv.swap p.val.1 p.val.2 := by
      funext i
      have := p.property
      simp only [Pi.add_apply, Function.comp_apply, Equiv.swap_apply_def, rootCoord]
      split_ifs <;> subst_vars <;> omega
    rw [← ih, eq]
    apply le_antisymm (weight_perm hs F _)
    have hh := weight_perm hs (F ∘ Equiv.swap p.val.1 p.val.2) (Equiv.swap p.val.1 p.val.2)
    rwa [show (F ∘ Equiv.swap p.val.1 p.val.2) ∘ Equiv.swap p.val.1 p.val.2 = F by
      funext i; simp] at hh

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Polynomial Module
noncomputable section
namespace Stretch.Cov
variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def tensor (S : Rep n κ) (R : Rep n ι) : Rep n (κ × ι) where
  act := {
    toFun := fun A => kronecker (S.act A) (R.act A)
    map_one' := by rw [map_one, map_one]; exact one_kronecker_one
    map_mul' := fun A B => by rw [map_mul, map_mul]; exact mul_kronecker_mul _ _ _ _ }
  poly := fun ⟨i,j⟩ ⟨k,l⟩ => (S.poly i k).mul (R.poly j l)

def part (k : κ) : (κ × ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun v i := v (k,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lift (κ : Type) (W : Space ι) : Space (κ × ι) where
  carrier := {v | ∀ k : κ, part k v ∈ W}
  zero_mem' := fun _ => W.zero_mem
  add_mem' := fun h g k => W.add_mem (h k) (g k)
  smul_mem' := fun c _ h k => W.smul_mem c (h k)

lemma part_act (S : Rep n κ) (R : Rep n ι) (A : Mat n) (k : κ) (v : κ × ι → ℂ) :
    part k ((tensor S R).act A *ᵥ v) =
      ∑ j, S.act A k j • (R.act A *ᵥ part j v) := by
  funext i
  change (∑ a : κ × ι, S.act A k a.1 * R.act A i a.2 * v a) = _
  rw [Fintype.sum_prod_type, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_sum, mul_assoc]
  rfl

lemma Stable.lift {R : Rep n ι} {W : Space ι} (hs : Stable R W) (S : Rep n κ) :
    Stable (tensor S R) (Cov.lift κ W) := by
  intro A v hv k
  rw [part_act]
  exact Submodule.sum_mem _ fun j _ => W.smul_mem _ (hs _ _ (hv j))

structure Tri (S : Rep n κ) (w : κ → Fin n → ℤ) : Prop where
  diag : ∀ b, Borel b → ∀ k, S.act b k k = charW (w k) b
  torus : ∀ b, Borel b → ∀ k j, j ≠ k → S.act (diagonal b.diag) k j = 0
  upper : ∀ b, Borel b → ∀ k j, j ≠ k → rowStat (w j) ≤ rowStat (w k) → S.act b k j = 0

variable {S : Rep n κ} {R : Rep n ι} {w : κ → Fin n → ℤ} {W : Space ι}

lemma Borel.diagonal {b : Mat n} (hb : Borel b) : Borel (Matrix.diagonal b.diag) :=
  ⟨blockTriangular_diagonal _, fun i => by rw [diagonal_apply_eq]; exact hb.2 i⟩

lemma Tri.part_diag (h : Tri S w) (R : Rep n ι) {b : Mat n} (hb : Borel b) (k : κ)
    (v : κ × ι → ℂ) : part k ((tensor S R).act (diagonal b.diag) *ᵥ v) =
      charW (w k) b • (R.act (diagonal b.diag) *ᵥ part k v) := by
  rw [part_act, sum_eq_single k]
  · rw [h.diag _ hb.diagonal]
    simp [charW]
  · intro j _ hj
    rw [h.torus b hb k j hj, zero_smul]
  · simp

lemma Tri.wt_iff (h : Tri S w) (E : Fin n → ℤ) (v : κ × ι → ℂ) :
    v ∈ weight (tensor S R) (lift κ W) E ↔
      ∀ k, part k v ∈ weight R W (E - w k) := by
  constructor
  · rintro ⟨hW,hv⟩ k
    refine ⟨hW k, fun b hb => ?_⟩
    have he := h.part_diag R hb k v
    rw [hv b hb, map_smul] at he
    apply smul_right_injective _ (hb.nz (w k))
    dsimp only
    rw [← he, smul_smul, ← hb.plus, add_sub_cancel]
  · intro hv
    refine ⟨fun k => (hv k).1, fun b hb => ?_⟩
    funext ⟨k,i⟩
    have he := h.part_diag R hb k v
    rw [(hv k).2 b hb, smul_smul, ← hb.plus, add_sub_cancel] at he
    exact congrFun he i

lemma Tri.wt_tensor (h : Tri S w) (R : Rep n ι) (W : Space ι) (E : Fin n → ℤ) :
    wt (tensor S R) (lift κ W) E = ∑ k, wt R W (E - w k) := by
  let L : weight (tensor S R) (lift κ W) E ≃ₗ[ℂ] (∀ k, weight R W (E - w k)) :=
    { toFun := fun v k => ⟨part k v.val, (h.wt_iff E _).mp v.property k⟩
      invFun := fun f => ⟨fun p => (f p.1).val p.2, (h.wt_iff E _).mpr fun k => (f k).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.finrank_eq.trans (finrank_pi_fintype _)

def cutSpace (T : Space (κ × ι)) (s : Finset κ) : Space (κ × ι) where
  carrier := {v | v ∈ T ∧ ∀ k, k ∉ s → part k v = 0}
  zero_mem' := ⟨T.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨h,hv⟩ ⟨g,gw⟩
    exact ⟨T.add_mem h g, fun k hk => by rw [map_add, hv k hk, gw k hk, add_zero]⟩
  smul_mem' := by
    rintro c _ ⟨h,hv⟩
    exact ⟨T.smul_mem c h, fun k hk => by rw [map_smul, hv k hk, smul_zero]⟩

omit [DecidableEq ι] in
lemma filtered_dim (T : Space (κ × ι)) (r : κ → ℤ) (V : κ → Space ι)
    (h : ∀ k v, v ∈ T → (∀ j, r k < r j → part j v = 0) → part k v ∈ V k) :
    finrank ℂ T ≤ ∑ k, finrank ℂ (V k) := by
  suffices ∀ s : Finset κ, finrank ℂ (cutSpace T s) ≤ ∑ k ∈ s, finrank ℂ (V k) by
    have he : cutSpace T univ = T := by
      ext v
      exact ⟨fun hv => hv.1, fun hv => ⟨hv, fun k hk => (hk (mem_univ k)).elim⟩⟩
    have h' := this univ
    rwa [he] at h'
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have hz : cutSpace T ∅ = ⊥ := by
        apply bot_unique
        intro v hv
        change v = 0
        funext ⟨k,i⟩
        exact congrFun (hv.2 k (notMem_empty _)) i
      simp [hz]
    obtain ⟨k,hk,hmax⟩ := exists_max_image s r hs
    have hm : (cutSpace T s).map (part k) ≤ V k := by
      rintro _ ⟨v, ⟨hv,hv'⟩,rfl⟩
      exact h k v hv fun j hj => hv' j (fun h' => (hmax j h').not_gt hj)
    have hl : cutSpace T s ⊓ LinearMap.ker (part k) ≤ cutSpace T (s.erase k) := by
      rintro v ⟨⟨hv,hv'⟩,he⟩
      refine ⟨hv, fun j hj => ?_⟩
      by_cases hh : j = k
      · subst j; exact he
      · exact hv' _ fun h' => hj (mem_erase.mpr ⟨hh,h'⟩)
    rw [← rank_split _ (part k), ← add_sum_erase _ _ hk]
    exact Nat.add_le_add (Submodule.finrank_mono hm)
      ((Submodule.finrank_mono hl).trans (ih _ (erase_ssubset hk)))

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Module
noncomputable section
namespace Stretch.Cov
variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Rep n κ} {R : Rep n ι} {w : κ → Fin n → ℤ} {W : Space ι}
variable {E : Fin n → ℤ} {m : ℤ} {P : Mat n → κ × ι → ℂ}

lemma Tri.part_zero (h : Tri S w) (hp : Law (tensor S R) E m P)
    (k : κ) (hz : ∀ j, rowStat (w k) < rowStat (w j) → part j (P (e n)) = 0)
    (j : κ) (hj : rowStat (w k) < rowStat (w j)) {A : Mat n} (ha : Strict A) :
    part j (P A) = 0 := by
  have aux (X : Mat n) (hx : Strict X) (hg : Generic X) : part j (P X) = 0 := by
    obtain ⟨b,hb,hc⟩ := conjugator hx hg
    have he := congrArg (part (ι := ι) j) (hp.equiv _ hb _ _ strict_e hx hc)
    rw [part_act, map_smul, sum_eq_zero] at he
    · exact (smul_eq_zero.mp he.symm).resolve_left (hb.nz E)
    intro l _
    by_cases hl : rowStat (w k) < rowStat (w l)
    · rw [hz _ hl, mulVec_zero, smul_zero]
    have hl' := le_of_not_gt hl
    rw [h.upper b hb j l (by rintro rfl; omega) (by omega), zero_smul]
  funext i
  have hh : ∀ᶠ t : ℂ in cofinite, P (A + t • e n) (j,i) = 0 := by
    filter_upwards [generic_line A] with t ht
    exact congrFun (aux _ (ha.line strict_e t) ht) i
  have he := ((hp.reg (j,i)).line A (e n)).extend (.const 0) hh
  rw [zero_smul, add_zero] at he
  exact he

lemma Tri.part_law (h : Tri S w) (hp : Law (tensor S R) E m P)
    (k : κ) (hz : ∀ j, rowStat (w k) < rowStat (w j) → part j (P (e n)) = 0) :
    Law R (E - w k) m (fun A => part k (P A)) := by
  refine ⟨fun i => hp.reg (k,i), fun A ha t ht => by rw [hp.hom _ ha t ht, map_smul], ?_⟩
  intro b hb A B ha hc hab
  have he := congrArg (part (ι := ι) k) (hp.equiv b hb A B ha hc hab)
  rw [part_act, map_smul, sum_eq_single k, h.diag _ hb] at he
  · apply smul_right_injective _ (hb.nz (w k))
    dsimp only
    rw [he, smul_smul, ← hb.plus, add_sub_cancel]
  · intro j _ hj
    by_cases hh : rowStat (w k) < rowStat (w j)
    · rw [h.part_zero hp k hz j hh ha, mulVec_zero, smul_zero]
    · rw [h.upper b hb k j hj (le_of_not_gt hh), zero_smul]
  · simp

lemma Tri.upper_dim (h : Tri S w) (R : Rep n ι) (W : Space ι) (E : Fin n → ℤ) (m : ℤ) :
    dim (tensor S R) (lift κ W) E m ≤ ∑ k, dim R W (E - w k) m := by
  refine filtered_dim _ (fun k => rowStat (w k))
    (fun k => layer R (E-w k) m ⊓ W) ?_
  rintro k v ⟨⟨P,hp,rfl⟩,hv⟩ hz
  exact ⟨⟨_, h.part_law hp _ hz, rfl⟩, hv _⟩

def Full (R : Rep n ι) (W : Space ι) := ∀ E, Antitone E → Good R W E

lemma Good.sort (hs : Stable R W) {G : Fin n → ℤ} (h : Good R W G)
    (he : Pieri.Straight E G) : Good R W E := by
  intro s
  let f (m : ℤ) := m + rowStat G - rowStat E
  have hin : Function.Injective f := fun _ _ he => by unfold f at he; omega
  have hh := h (s.image f)
  rw [sum_image hin.injOn] at hh
  rw [wt_sort hs he]
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun i _ => ?_
  rw [dim, layer_sort R he]
  rfl

lemma Tri.tensor_rule (h : Tri S w) (hs : Stable R W)
    (hg : ∀ k, Good R W (E - w k)) :
    Good (tensor S R) (lift κ W) E ∧
    ∀ m, dim (tensor S R) (lift κ W) E m = ∑ k, dim R W (E - w k) m := by
  have hu (s : Finset ℤ) :
      ∑ m ∈ s, ∑ k, dim R W (E - w k) m ≤ wt (tensor S R) (lift κ W) E := by
    rw [h.wt_tensor, sum_comm]
    exact sum_le_sum fun k _ => hg k s
  have he := exact_dim (hs.lift S) (g := fun m => ∑ k, dim R W (E - w k) m)
    hu (h.upper_dim _ _ _)
  exact ⟨fun s => by rw [he]; exact hu s, congrFun he⟩

lemma Tri.full (h : Tri S w) (hs : Stable R W) (hf : Full R W)
    (hw : ∀ k, ∃ a, w k = Pieri.strip a) : Full (tensor S R) (lift κ W) := by
  intro E he
  apply (h.tensor_rule hs _).1
  intro k
  obtain ⟨a,ha⟩ := hw k
  obtain ⟨G,hG⟩ := Pieri.sortable E he a
  rw [ha]
  exact Good.sort hs (hf G (hG.correct E 0).1) hG

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Module
noncomputable section
namespace Stretch.Cov
variable {n : ℕ}

def trivial (n : ℕ) : Rep n Unit where
  act := 1
  poly := fun _ _ => .const _

def tw (i : Fin n) : ℤ := i.rev.val - (i.val : ℤ)
def principal (n : ℕ) : Mat n := diagonal fun i => (2 : ℂ) ^ tw i

lemma tw_pos (E : Fin n → ℤ) (h : Antitone E) : 0 ≤ ∑ i, tw i * E i := by
  simp only [tw, sub_mul, sum_sub_distrib]
  apply sub_nonneg.mpr
  refine (row_perm E h Fin.revPerm).trans_eq ?_
  unfold rowStat
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i.rev.val : ℤ) * E i)]
  simp

lemma principal_action : principal n * e n = ((2 : ℂ) ^ (2 : ℤ) • e n) * principal n := by
  ext i j
  rw [principal, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, e, of_apply]
  split
  · rename_i h
    have he : tw i = 2 + tw j := by simp only [tw, Fin.val_rev]; omega
    rw [he, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), mul_one, mul_one]
  · simp

lemma principal_char (E : Fin n → ℤ) :
    charW E (principal n) = (2 : ℂ) ^ (∑ i, tw i * E i) := by
  simp only [charW, principal, diagonal_apply_eq, ← _root_.zpow_mul]
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]

lemma two_inj : Function.Injective (fun z : ℤ => (2 : ℂ)^z) := by
  intro a b h
  apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using h

lemma base_pos (E : Fin n → ℤ) (h : Antitone E) (m : ℤ) (hm : 0 < m) :
    layer (trivial n) E m = ⊥ := by
  apply bot_unique
  rintro _ ⟨P,hp,rfl⟩
  have hb : Borel (principal n) := by
    refine ⟨blockTriangular_diagonal _, fun i => ?_⟩
    rw [principal, diagonal_apply_eq]
    exact zpow_ne_zero _ (by norm_num)
  have hh := hp.equiv _ hb _ _ strict_e (strict_e.smul _) principal_action
  change (1 : Matrix Unit Unit ℂ) *ᵥ P _ = _ at hh
  rw [one_mulVec, hp.hom _ strict_e _ (by norm_num), principal_char, smul_smul,
    ← _root_.zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)] at hh
  change P (e n) = 0
  by_contra hz
  have he := smul_left_injective ℂ hz (hh.symm.trans (one_smul ℂ _).symm)
  have := tw_pos E h
  have he' := two_inj (he.trans (zpow_zero (2 : ℂ)).symm)
  omega

lemma base_full : Full (trivial n) ⊤ := by
  intro E h s
  have hle : layer (trivial n) E 0 ⊓ (⊤ : Space Unit) ≤ weight (trivial n) ⊤ E := by
    rintro v ⟨hv,hv'⟩
    refine ⟨hv', fun b hb => ?_⟩
    have he := (layer_zero_iff _ _ _).mp hv _ hb.diagonal
    simpa [charW] using he
  have h0 (m : ℤ) (hm : m ≠ 0) : dim (trivial n) ⊤ E m = 0 := by
    rw [dim]
    rcases lt_or_gt_of_ne hm with hm | hm
    · rw [layer_neg _ _ hm]; simp
    · rw [base_pos E h m hm]; simp
  by_cases hs : 0 ∈ s
  · rw [sum_eq_single_of_mem 0 hs (fun m _ hm => h0 m hm)]
    exact Submodule.finrank_mono hle
  · rw [sum_eq_zero fun m hm => h0 m (by rintro rfl; contradiction)]
    exact Nat.zero_le _

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Module
open scoped ComplexOrder
noncomputable section
namespace Stretch.Cov

variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Rep n ι} {S : Rep n κ} {U V W : Space ι}
def SelfAdj (R : Rep n ι) := ∀ A, R.act (Aᴴ) = (R.act A)ᴴ

lemma SelfAdj.tensor (hs : SelfAdj S) (hr : SelfAdj R) : SelfAdj (tensor S R) := by
  intro A
  ext ⟨i,j⟩ ⟨k,l⟩
  change S.act (Aᴴ) i k * R.act (Aᴴ) j l = star (S.act A k i * R.act A l j)
  rw [hs, hr, conjTranspose_apply, conjTranspose_apply, star_mul, mul_comm]

def perp (W : Space ι) : Space ι where
  carrier := {v | ∀ w ∈ W, star w ⬝ᵥ v = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun h k w hw => by rw [dotProduct_add, h w hw, k w hw, add_zero]
  smul_mem' := fun c _ h w hw => by rw [dotProduct_smul, h w hw, smul_zero]

omit [DecidableEq ι] in
lemma perp_disjoint (W : Space ι) : Disjoint W (perp W) :=
  Submodule.disjoint_def.mpr fun v h hv => dotProduct_star_self_eq_zero.mp (hv v h)

omit [DecidableEq ι] in
lemma perp_split (W : Space ι) (v : ι → ℂ) : ∃ y ∈ W, ∃ z ∈ perp W, y + z = v := by
  let L : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := WithLp.linearEquiv _ _ _
  let K := W.comap L.toLinearMap
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) (L.symm v)
  refine ⟨L y,hy,L z,?_, by rw [← map_add, ← he, LinearEquiv.apply_symm_apply]⟩
  intro w hw
  have h : L.symm w ∈ K := by
    change L (L.symm w) ∈ W
    rwa [LinearEquiv.apply_symm_apply]
  have hh := (K.mem_orthogonal z).mp hz _ h
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hh
  exact hh

lemma Stable.perp (hs : Stable R W) (hr : SelfAdj R) : Stable R (Cov.perp W) := by
  intro A v hv w hw
  have hh := hv _ (hs (Aᴴ) w hw)
  rw [star_mulVec, hr, conjTranspose_conjTranspose] at hh
  rwa [dotProduct_mulVec]

lemma Stable.inf (hu : Stable R U) (hv : Stable R V) : Stable R (U ⊓ V) :=
  fun A v h => ⟨hu A v h.1, hv A v h.2⟩

omit [DecidableEq ι] in
lemma split (hle : U ≤ W) : U ⊔ (W ⊓ perp U) = W := by
  refine le_antisymm (sup_le hle inf_le_left) ?_
  intro v hv
  obtain ⟨y,hy,z,hz,rfl⟩ := perp_split U v
  exact Submodule.mem_sup.mpr ⟨_,hy,z,⟨by simpa using W.sub_mem hv (hle hy),hz⟩,rfl⟩

omit [DecidableEq ι] in
lemma rank_sup (hd : Disjoint U V) :
    finrank ℂ (U ⊔ V : Space ι) = finrank ℂ U + finrank ℂ V := by
  have hh := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hd.eq_bot] at hh
  simpa using hh

lemma split_weight (hu : Stable R U) (hv : Stable R V) (hd : Disjoint U V) (F : Fin n → ℤ) :
    wt R (U ⊔ V) F = wt R U F + wt R V F := by
  have he : weight R (U ⊔ V) F = weight R U F ⊔ weight R V F := by
    apply le_antisymm
    · rintro x ⟨hx,h⟩
      obtain ⟨u,hu',v,hv',rfl⟩ := Submodule.mem_sup.mp hx
      have hh (b) (hb : Borel b) :
          R.act (diagonal b.diag) *ᵥ u = charW F b • u ∧
          R.act (diagonal b.diag) *ᵥ v = charW F b • v := by
        have hf := h b hb
        rw [mulVec_add, smul_add] at hf
        rw [add_comm (charW F b • u)] at hf
        have eq := sub_eq_sub_iff_add_eq_add.mpr hf
        have hz := Submodule.disjoint_def.mp hd _
          (U.sub_mem (hu (diagonal b.diag) u hu') (U.smul_mem (charW F b) hu'))
          (by rw [eq]; exact V.sub_mem (V.smul_mem _ hv') (hv _ _ hv'))
        exact ⟨sub_eq_zero.mp hz, (sub_eq_zero.mp (eq.symm.trans hz)).symm⟩
      exact Submodule.mem_sup.mpr ⟨_,⟨hu',fun b hb => (hh b hb).1⟩,
        _,⟨hv',fun b hb => (hh b hb).2⟩,rfl⟩
    · exact sup_le (fun _ h => ⟨(show U ≤ U ⊔ V from le_sup_left) h.1,h.2⟩) (fun _ h => ⟨(show V ≤ U ⊔ V from le_sup_right) h.1,h.2⟩)
  rw [wt, he]
  exact rank_sup (hd.mono (fun _ h => h.1) (fun _ h => h.1))

lemma split_le (R : Rep n ι) (hd : Disjoint U V) (F : Fin n → ℤ) (m : ℤ) :
    dim R U F m + dim R V F m ≤ dim R (U ⊔ V) F m := by
  rw [dim, dim, ← rank_sup (hd.mono inf_le_right inf_le_right)]
  exact Submodule.finrank_mono (sup_le (inf_le_inf_left _ le_sup_left)
    (inf_le_inf_left _ le_sup_right))

lemma Good.split (h : Good R (U ⊔ V) F) (hu : Stable R U) (hv : Stable R V)
    (hd : Disjoint U V) :
    Good R U F ∧ ∀ m, dim R (U ⊔ V) F m = dim R U F m + dim R V F m := by
  have hupp (s : Finset ℤ) :
      (∑ i ∈ s, dim R U F i) + ∑ i ∈ s, dim R V F i ≤ wt R (U ⊔ V) F := by
    rw [← sum_add_distrib]
    exact (sum_le_sum fun i _ => split_le R hd F i).trans (h s)
  obtain ⟨D,hD⟩ := lower hv F
  constructor
  · intro s
    have he := hupp (s ∪ degrees D)
    rw [split_weight hu hv hd] at he
    have h1 := sum_le_sum_of_subset (f := dim R U F) (subset_union_left (s₁ := s) (s₂ := degrees D))
    have h2 := (hD D le_rfl).trans (sum_le_sum_of_subset (subset_union_right (s₁ := s)))
    omega
  · intro m
    symm
    apply exact_of_sum _ h (split_le R hd F) m
    obtain ⟨B,hB⟩ := lower hu F
    refine ⟨degrees (max B D), ?_⟩
    rw [sum_add_distrib, split_weight hu hv hd]
    exact Nat.add_le_add (hB _ (le_max_left ..)) (hD _ (le_max_right ..))

lemma Full.sub (h : Full R W) (hw : Stable R W) (hr : SelfAdj R) (hu : Stable R U)
    (hle : U ≤ W) : Full R U := by
  intro F hF
  have he := h F hF
  rw [← split hle] at he
  exact (he.split hu (hw.inf (hu.perp hr)) ((perp_disjoint U).mono_right inf_le_right)).1

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Filter Module exteriorPower
noncomputable section
namespace Stretch.Cov

variable {n k : ℕ}
abbrev Sub (n k : ℕ) := Set.powersetCard (Fin n) k

def ix (s : Sub n k) : Fin k ↪o Fin n := s.val.orderEmbOfFin s.property
def indicator (s : Sub n k) (i : Fin n) : ℤ := if i ∈ s.val then 1 else 0

lemma ix_mem (s : Sub n k) (i : Fin k) : ix s i ∈ s.val :=
  orderEmbOfFin_mem s.val s.property i

lemma ix_image (s : Sub n k) : univ.image (ix s) = s.val := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun i _ => ix_mem s i
  rw [card_image_of_injective _ (ix s).injective, card_univ, Fintype.card_fin]
  exact le_of_eq s.property

lemma ind_sum (s : Sub n k) : ∑ i, indicator s i = k := by
  have h : s.val.card = k := s.property
  simp [indicator, h]

lemma ind_row (s : Sub n k) : rowStat (indicator s) = ∑ i, ((ix s i).val : ℤ) := by
  have he : univ.filter (fun i => i ∈ s.val) = s.val := by ext; simp
  rw [rowStat]
  simp only [indicator, mul_ite, mul_one, mul_zero, ← sum_filter, he]
  conv_lhs => rw [← ix_image s, sum_image (ix s).injective.injOn]

lemma ind_strip (s : Sub n k) : ∃ a, indicator s = Pieri.strip a := by
  refine ⟨fun i => if i ∈ s.val then 1 else 0, ?_⟩
  funext i
  simp [indicator, Pieri.strip]
  split <;> simp

lemma Reg.prod {α : Type} (s : Finset α) (f : α → Mat n → ℂ)
    (hf : ∀ a ∈ s, Reg (f a)) : Reg (fun A => ∏ a ∈ s, f a A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reg.const (n := n) 1)
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (hf a (mem_insert_self ..)).mul (ih fun x hx => hf x (mem_insert_of_mem hx))

def minors (k : ℕ) (A : Mat n) : Matrix (Sub n k) (Sub n k) ℂ :=
  Matrix.of fun s t => (A.submatrix (ix s) (ix t)).det

lemma minors_poly (s t : Sub n k) : Reg (fun A : Mat n => minors k A s t) := by
  simp only [minors, of_apply, det_apply, submatrix_apply]
  refine Reg.sum _ (fun σ A => Equiv.Perm.sign σ • ∏ i, A (ix s (σ i)) (ix t i)) ?_
  intro σ _
  have he (a : ℂ) : Equiv.Perm.sign σ • a = ((Equiv.Perm.sign σ : ℤ) : ℂ) * a := by
    rw [Units.smul_def, zsmul_eq_mul]
  simp only [he]
  exact (Reg.const _).mul (Reg.prod _ (fun i A => A (ix s (σ i)) (ix t i)) fun _ _ =>
    .coord _ _)

def eb (n k : ℕ) := (Pi.basisFun ℂ (Fin n)).exteriorPower k

lemma minors_eq (k : ℕ) (A : Mat n) : minors k A =
    LinearMap.toMatrix (eb n k) (eb n k) (exteriorPower.map k A.mulVecLin) := by
  ext s t
  rw [LinearMap.toMatrix_apply, eb, basis_apply, map_apply_ιMulti_family, basis_repr_apply,
    ιMulti_family, ιMultiDual_apply_ιMulti, minors, of_apply, ← det_transpose]
  congr 1
  ext i j
  simp [Basis.coord_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply, Pi.basisFun_apply,
    ix]

def wedge (n k : ℕ) : Rep n (Sub n k) where
  act := {
    toFun := minors k
    map_one' := by rw [minors_eq, mulVecLin_one, exteriorPower.map_id, LinearMap.toMatrix_id]
    map_mul' := fun A B => by
      rw [minors_eq, minors_eq, minors_eq, mulVecLin_mul, exteriorPower.map_comp,
        LinearMap.toMatrix_comp _ (eb n k)] }
  poly := minors_poly

lemma wedge_apply (A : Mat n) (s t : Sub n k) :
    (wedge n k).act A s t = (A.submatrix (ix s) (ix t)).det := rfl

lemma wedge_adj : SelfAdj (wedge n k) := by
  intro A
  ext s t
  rw [conjTranspose_apply, wedge_apply, wedge_apply, ← det_conjTranspose]
  rfl

lemma wedge_eq {A : Mat n} {s t : Sub n k} (ha : A.IsUpperTriangular)
    (h : (wedge n k).act A s t ≠ 0) (hle : rowStat (indicator t) ≤ rowStat (indicator s)) :
    s = t := by
  rw [wedge_apply, det_apply] at h
  obtain ⟨σ, _, hh⟩ := exists_ne_zero_of_sum_ne_zero h
  have aux (i) : A (ix s (σ i)) (ix t i) ≠ 0 := by
    intro hz
    apply hh
    simp only [submatrix_apply]
    rw [prod_eq_zero (f := fun l => A (ix s (σ l)) (ix t l)) (mem_univ i) hz, smul_zero]
  have hl (i : Fin k) (_ : i ∈ univ) : ((ix s (σ i)).val : ℤ) ≤ (ix t i).val :=
    Int.ofNat_le.mpr (le_of_not_gt fun hgt => aux i (ha hgt))
  rw [ind_row, ind_row, ← Equiv.sum_comp σ (fun i => ((ix s i).val : ℤ))] at hle
  have he := (sum_eq_sum_iff_of_le hl).mp (le_antisymm (sum_le_sum hl) hle)
  apply Subtype.ext
  apply eq_of_subset_of_card_le
  · rw [← ix_image s]
    apply image_subset_iff.mpr
    intro i _
    have h1 : ix s (σ (σ.symm i)) = ix t (σ.symm i) :=
      Fin.ext (Int.ofNat_injective (he _ (mem_univ _)))
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    exact ix_mem _ _
  · exact le_of_eq (Eq.trans t.property (Eq.symm s.property))

lemma wedge_tri : Tri (wedge n k) indicator := by
  constructor
  · intro b hb s
    rw [wedge_apply, det_of_isUpperTriangular]
    · have he : univ.filter (fun i => i ∈ s.val) = s.val := by ext; simp
      have aux (i) : b i i ^ indicator s i = if i ∈ s.val then b i i else 1 := by
        unfold indicator; split <;> simp
      simp only [charW, aux, ← prod_filter, he, submatrix_apply]
      conv_rhs => rw [← ix_image s, prod_image (ix s).injective.injOn]
    · exact fun _ _ h => hb.1 ((ix s).strictMono h)
  · intro b _ s t h
    rw [wedge_apply]
    obtain ⟨i,hi,hit⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne t s).mp h
    obtain ⟨j,hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t i).mpr hi
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at hj
    change ix t j = i at hj
    apply det_eq_zero_of_column_eq_zero j
    intro a
    have hn : ix s a ≠ ix t j := fun he => hit (by rw [← hj, ← he]; exact ix_mem _ _)
    exact diagonal_apply_ne _ hn
  · exact fun _ hb _ _ h ht => by_contra fun hn => h (wedge_eq hb.1 hn ht).symm

end Stretch.Cov
end

end

section

open OMA.S_mo_496091 Finset Matrix Filter Module Polynomial
noncomputable section
namespace Stretch.Cov
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma origin_density (f : Mat n → ℂ) (hf : Reg f)
    (h : ∀ A, ∃ B, ∀ᶠ t : ℂ in cofinite, f (t • (A + t • B)) = 0) (A : Mat n) :
    f A = 0 := by
  obtain ⟨d,hd⟩ := hf.radial_data.2
  have hz (i : ℕ) (X : Mat n) : (radial f X).coeff i = 0 := by
    induction i using Nat.strong_induction_on generalizing X with
    | h i ih =>
      by_cases hi : d < i
      · exact coeff_eq_zero_of_natDegree_lt ((hd X).trans_lt hi)
      obtain ⟨B,hB⟩ := h X
      let g (t : ℂ) := ∑ j ∈ range (d+1), (radial f (X + t • B)).coeff j * t^(j-i)
      have hg : Curve g :=
        Curve.sum _ (fun j t => (radial f (X + t • B)).coeff j * t^(j-i)) fun j _ =>
          ((hf.radial_data.1 j).line X B).mul ⟨Polynomial.X^(j-i), by simp⟩
      have he : ∀ᶠ t : ℂ in cofinite, g t = 0 := by
        filter_upwards [hB, eventually_cofinite_ne (0 : ℂ)] with t ht hn
        rw [← hf.eval, eval_eq_sum_range' (Nat.lt_succ_of_le (hd _))] at ht
        apply mul_left_cancel₀ (pow_ne_zero i hn)
        rw [mul_zero, ← ht]
        unfold g
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        by_cases hj : j < i
        · simp [ih j hj]
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (le_of_not_gt hj)]
      have hh := hg.extend (.const _) he
      unfold g at hh
      rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))] at hh
      · simpa using hh
      intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · simp [ih j hlt]
      · simp [zero_pow (show j-i ≠ 0 by omega)]
  have hp : radial f A = 0 := Polynomial.ext fun i => (hz i A).trans (Polynomial.coeff_zero _).symm
  have he := hf.eval A 1
  simpa [hp] using he.symm

lemma borel_line {A : Mat n} (ha : A.IsUpperTriangular) :
    ∀ᶠ t : ℂ in cofinite, Borel (1 + t • A) := by
  have hd : ∀ᶠ t : ℂ in cofinite, ∀ i, (1 + t • A) i i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_cofinite_ne (-1 / A i i)] with t ht
    simp only [Matrix.add_apply, one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    by_cases hz : A i i = 0
    · simp [hz]
    intro he
    exact ht ((eq_div_iff hz).mpr (by linear_combination he))
  filter_upwards [hd] with t ht
  exact ⟨blockTriangular_one.add (fun i j hij => by rw [Matrix.smul_apply, ha hij, smul_zero]),ht⟩

lemma big_cell {f : Mat n → ℂ} (hf : Reg f)
    (h : ∀ b c, Borel b → Borel c → f (bᴴ * c) = 0) (A : Mat n) : f A = 0 := by
  have hg : Reg (fun X => f (1 + X)) :=
    hf.comp fun i j => (Reg.const ((1 : Mat n) i j)).add (.coord i j)
  have hz : ∀ X, ∃ B, ∀ᶠ t : ℂ in cofinite, f (1 + t • (X + t • B)) = 0 := by
    intro X
    let U : Mat n := Matrix.of fun i j => if i ≤ j then X i j else 0
    let L := X - U
    have hu : U.IsUpperTriangular := fun i j hij => if_neg (not_le_of_gt (show j < i from hij))
    refine ⟨L * U, ?_⟩
    have hlt : ∀ᶠ t : ℂ in cofinite, Borel ((1 + t • L)ᴴ) := by
      filter_upwards with t
      refine ⟨?_, ?_⟩
      · intro i j hij
        simp [L,U,(show j < i from hij).le, (show j < i from hij).ne]
      · intro i
        simp [L,U]
    filter_upwards [hlt, borel_line hu] with t ht hc
    have hh := h _ _ ht hc
    rw [conjTranspose_conjTranspose, Matrix.add_mul, one_mul, Matrix.mul_add,
      mul_one, Matrix.smul_mul, Matrix.mul_smul] at hh
    rw [show X = U + L by unfold L; abel] at *
    simpa only [smul_add, add_assoc] using hh
  simpa using origin_density _ hg hz (A-1)

def pair (R : Rep n ι) (x y : ι → ℂ) (A : Mat n) := star x ⬝ᵥ R.act A *ᵥ y

lemma reg_pair (R : Rep n ι) (x y : ι → ℂ) : Reg (pair R x y) :=
  Reg.sum _ (fun i A => star x i * (R.act A *ᵥ y) i) fun i _ =>
    (Reg.const _).mul (Reg.sum _ (fun j A => R.act A i j * y j) fun j _ =>
      (R.poly i j).mul (.const _))

lemma pair_mul {R : Rep n ι} (hr : SelfAdj R) (x y : ι → ℂ) (A B : Mat n) :
    pair R x y (Aᴴ * B) = star (R.act A *ᵥ x) ⬝ᵥ R.act B *ᵥ y := by
  rw [pair, map_mul, hr, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

lemma pair_high {R : Rep n ι} (hr : SelfAdj R) {F G : Fin n → ℤ} {x y : ι → ℂ}
    (hx : x ∈ layer R F 0) (hy : y ∈ layer R G 0) {b c : Mat n} (hb : Borel b) (hc : Borel c) :
    pair R x y (bᴴ * c) = star (charW F b) * (charW G c * (star x ⬝ᵥ y)) := by
  rw [pair_mul hr, (layer_zero_iff ..).mp hx _ hb, (layer_zero_iff ..).mp hy _ hc,
    star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Module
open scoped ComplexOrder
noncomputable section
namespace Stretch.Cov
variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Rep n ι} {S : Rep n κ} {x y : ι → ℂ} {z : κ → ℂ}
  {U W : Space ι} {F G : Fin n → ℤ}

def cyclic (R : Rep n ι) (x : ι → ℂ) : Space ι :=
  Submodule.span ℂ (Set.range (fun A => R.act A *ᵥ x))

lemma act_mem (R : Rep n ι) (x : ι → ℂ) (A : Mat n) : R.act A *ᵥ x ∈ cyclic R x :=
  Submodule.subset_span (Set.mem_range_self _)

lemma cyclic_mem (R : Rep n ι) (x : ι → ℂ) : x ∈ cyclic R x := by
  simpa using act_mem R x 1

lemma cyclic_le (hs : Stable R W) (hx : x ∈ W) : cyclic R x ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,rfl⟩
  exact hs A _ hx

lemma cyclic_stable (R : Rep n ι) (x : ι → ℂ) : Stable R (cyclic R x) := by
  intro A
  change cyclic R x ≤ (cyclic R x).comap (R.act A).mulVecLin
  apply Submodule.span_le.mpr
  rintro _ ⟨B,rfl⟩
  change R.act A *ᵥ R.act B *ᵥ x ∈ cyclic R x
  rw [mulVec_mulVec, ← map_mul]
  exact act_mem _ _ _

def encode (R : Rep n ι) (x : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (Mat n → ℂ) where
  toFun := pair R x
  map_add' := fun _ _ => by ext; simp [pair, mulVec_add, dotProduct_add]
  map_smul' := fun _ _ => by ext; simp [pair, mulVec_smul, dotProduct_smul]

lemma encode_mul (R : Rep n ι) (x y : ι → ℂ) (A B : Mat n) :
    encode R x (R.act B *ᵥ y) A = encode R x y (A * B) := by
  change pair _ _ _ _ = pair _ _ _ _
  rw [pair, pair, mulVec_mulVec, map_mul]

lemma encode_zero (hr : SelfAdj R) : encode R x y = 0 ↔ y ∈ perp (cyclic R x) := by
  constructor
  · intro he w hw
    induction hw using Submodule.span_induction with
    | mem v h =>
      obtain ⟨A,rfl⟩ := h
      have h1 : pair R x y (Aᴴ * 1) = 0 := congrFun he _
      rwa [pair_mul hr, map_one, one_mulVec] at h1
    | zero => simp
    | add _ _ _ _ h k => rw [star_add, add_dotProduct, h, k, add_zero]
    | smul _ _ _ h => rw [star_smul, smul_dotProduct, h, smul_zero]
  · intro hy
    funext A
    have h := hy _ (act_mem R x (Aᴴ))
    rwa [star_mulVec, hr, conjTranspose_conjTranspose, ← dotProduct_mulVec] at h

lemma encode_inj (hr : SelfAdj R) (hy : y ∈ cyclic R x) (he : encode R x y = 0) :
    y = 0 := Submodule.disjoint_def.mp (perp_disjoint _) y hy ((encode_zero hr).mp he)

lemma cyclic_high (hr : SelfAdj R) (hx : x ∈ layer R F 0) (hn : x ≠ 0)
    (hy : y ∈ layer R G 0) (hc : y ∈ cyclic R x) (hz : y ≠ 0) :
    F = G ∧ y ∈ Submodule.span ℂ {x} := by
  have ho {H : Fin n → ℤ} {v : ι → ℂ} (hv : v ∈ layer R H 0) (hw : v ∈ cyclic R x)
      (he : star x ⬝ᵥ v = 0) : v = 0 := by
    apply encode_inj hr hw
    funext A
    apply big_cell (reg_pair R x v) _ A
    intro b c hb hc'
    rw [pair_high hr hx hv hb hc',he,mul_zero,mul_zero]
  have hxy : star x ⬝ᵥ y ≠ 0 := fun he => hz (ho hy hc he)
  have hf : F = G := by
    funext i
    let D : Mat n := diagonal fun j => if i = j then 2 else 1
    have hd : Borel D := by
      refine ⟨blockTriangular_diagonal _, fun j => ?_⟩
      simp only [D,diagonal_apply_eq]
      split <;> norm_num
    have ha : Dᴴ = D := by
      ext j k
      simp only [D, conjTranspose_apply, diagonal_apply]
      split_ifs <;> subst_vars <;> simp_all
    have ht (H : Fin n → ℤ) : charW H D = 2 ^ H i := by
      rw [charW, prod_eq_single i]
      · simp [D]
      · intro j _ hj
        simp [D, Ne.symm hj]
      · simp
    have he := pair_high hr hx hy hd (show Borel 1 from
      ⟨blockTriangular_one, fun _ => by simp⟩)
    rw [ha, mul_one, ht, show charW G 1 = 1 by simp [charW], one_mul, pair,
      (layer_zero_iff ..).mp hy _ hd, ht, dotProduct_smul, smul_eq_mul] at he
    have he' := mul_right_cancel₀ hxy he
    apply two_inj
    simpa using he'.symm
  subst G
  refine ⟨rfl, Submodule.mem_span_singleton.mpr ?_⟩
  let c := (star x ⬝ᵥ y) / (star x ⬝ᵥ x)
  have he : y - c • x = 0 := by
    apply ho ((layer R F 0).sub_mem hy ((layer R F 0).smul_mem c hx))
      ((cyclic R x).sub_mem hc ((cyclic R x).smul_mem c (cyclic_mem R x)))
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ (mt dotProduct_star_self_eq_zero.mp hn), sub_self]
  exact ⟨c,(sub_eq_zero.mp he).symm⟩

open scoped Classical in
lemma cyclic_dim (hr : SelfAdj R) (hx : x ∈ layer R F 0) (hn : x ≠ 0) (G : Fin n → ℤ) :
    dim R (cyclic R x) G 0 = if F = G then 1 else 0 := by
  have he : ∀ y ∈ layer R G 0 ⊓ cyclic R x, y ≠ 0 → F = G ∧ y ∈ Submodule.span ℂ {x} :=
    fun _ h => cyclic_high hr hx hn h.1 h.2
  unfold dim
  split
  · rename_i h
    subst G
    have h1 : layer R F 0 ⊓ cyclic R x = Submodule.span ℂ {x} := by
      refine le_antisymm (fun y hy => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ⟨hx,cyclic_mem _ _⟩)
      by_cases hz : y = 0
      · simp [hz]
      exact (he _ hy hz).2
    rw [h1,finrank_span_singleton hn]
  · rename_i h
    apply Submodule.finrank_eq_zero.mpr
    exact bot_unique fun y hy => by
      change y = 0
      exact by_contra fun hz => h (he y hy hz).1

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Module
noncomputable section
namespace Stretch.Cov

variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Rep n ι} {S : Rep n κ} {w : ι → Fin n → ℤ} {u : κ → Fin n → ℤ}
  {W : Space ι} {F : Fin n → ℤ}

lemma Tri.tensor (hs : Tri S u) (hr : Tri R w) :
    Tri (tensor S R) (fun p => u p.1 + w p.2) := by
  constructor
  · rintro b hb ⟨i,j⟩
    change S.act b i i * R.act b j j = charW (u i + w j) b
    rw [hb.plus, hs.diag b hb, hr.diag b hb]
  · rintro b hb ⟨i,j⟩ ⟨k,l⟩ h
    change S.act _ i k * R.act _ j l = 0
    by_cases hi : k = i
    · rw [hr.torus b hb j l (by rintro rfl; exact h (by rw [hi])), mul_zero]
    · rw [hs.torus b hb i k hi, zero_mul]
  · rintro b hb ⟨i,j⟩ ⟨k,l⟩ h he
    change S.act b i k * R.act b j l = 0
    change rowStat (u k + w l) ≤ rowStat (u i + w j) at he
    have add (a b : Fin n → ℤ) : rowStat (a+b) = rowStat a + rowStat b := row_add _ _
    rw [add, add] at he
    by_cases hi : k = i
    · subst k
      rw [hr.upper b hb j l (by rintro rfl; contradiction) (by omega), mul_zero]
    by_cases hj : l = j
    · subst l
      rw [hs.upper b hb i k hi (by omega), zero_mul]
    by_cases hc : rowStat (u k) ≤ rowStat (u i)
    · rw [hs.upper b hb i k hi hc, zero_mul]
    · rw [hr.upper b hb j l hj (by omega), mul_zero]

def testD (i : Fin n) : Mat n := diagonal fun j => if i = j then 2 else 1

lemma test_borel (i : Fin n) : Borel (testD i) := by
  refine ⟨blockTriangular_diagonal _, fun j => ?_⟩
  simp only [testD,diagonal_apply_eq]
  split <;> norm_num

lemma test_char (i : Fin n) (F : Fin n → ℤ) : charW F (testD i) = 2 ^ F i := by
  rw [charW, prod_eq_single i]
  · simp [testD]
  · intro j _ hj
    simp [testD, Ne.symm hj]
  · simp

lemma Tri.diag_act (ht : Tri R w) {b : Mat n} (hb : Borel b) (v : ι → ℂ) (i : ι) :
    (R.act (diagonal b.diag) *ᵥ v) i = charW (w i) b * v i := by
  change (∑ j, R.act (diagonal b.diag) i j * v j) = _
  rw [sum_eq_single_of_mem i (mem_univ _), ht.diag _ hb.diagonal]
  · simp [charW]
  · intro j _ hj
    rw [ht.torus b hb i j hj, zero_mul]

lemma Tri.weight_of (ht : Tri R w) {v : ι → ℂ} (hv : diagWeight R F v) {i : ι}
    (hi : v i ≠ 0) : w i = F := by
  funext j
  have hh := ht.diag_act (test_borel j) v i
  rw [hv _ (test_borel j), Pi.smul_apply, smul_eq_mul, test_char, test_char] at hh
  exact two_inj (mul_right_cancel₀ hi hh.symm)

lemma Tri.pick (ht : Tri R w) (hs : Stable R W) {i : ι}
    (hi : ∃ v ∈ W, v i ≠ 0) (s : Finset ι) :
    ∃ v ∈ W, v i ≠ 0 ∧ ∀ j ∈ s, w j ≠ w i → v j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v,hv,hn⟩ := hi
    exact ⟨v,hv,hn,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨v,hv,hn,hz⟩ := ih
    by_cases he : w j = w i
    · exact ⟨v,hv,hn,fun l hl h => hz l ((mem_insert.mp hl).resolve_left
        (fun h' => h (h' ▸ he))) h⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp he
    let b := testD k
    let y := R.act (diagonal b.diag) *ᵥ v - charW (w j) b • v
    have hy (a) : y a = (charW (w a) b - charW (w j) b) * v a := by
      unfold y b
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ht.diag_act (test_borel k), sub_mul]
    refine ⟨y, W.sub_mem (hs _ _ hv) (W.smul_mem _ hv), ?_, ?_⟩
    · rw [hy]
      exact mul_ne_zero (sub_ne_zero.mpr (by
        unfold b
        rw [test_char, test_char]
        exact two_inj.ne (Ne.symm hk))) hn
    intro a ha hh
    rw [hy]
    rcases mem_insert.mp ha with rfl | h
    · simp
    · simp [hz a h hh]

lemma Tri.highest (ht : Tri R w) (hs : Stable R W) (hn : W ≠ ⊥) :
    ∃ F, 0 < dim R W F 0 := by
  classical
  let s := univ.filter (fun i => ∃ v ∈ W, v i ≠ 0)
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv'
  have hne : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,v,hv,hj⟩⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image s (fun i => rowStat (w i)) hne
  obtain ⟨y,hy,hnz,hz⟩ := ht.pick hs (mem_filter.mp hk).2 univ
  have he : y ∈ layer R (w k) 0 := by
    apply (layer_zero_iff ..).mpr
    intro b hb
    funext i
    by_cases hi : i ∈ s
    · have hm : rowStat (w k) ≤ rowStat (w i) := hmin i hi
      change (∑ j, R.act b i j * y j) = _
      rw [sum_eq_single_of_mem i (mem_univ _), ht.diag _ hb, Pi.smul_apply, smul_eq_mul]
      · by_cases he : w i = w k
        · rw [he]
        · simp [hz i (mem_univ _) he]
      · intro l _ hl
        by_cases he : w l = w k
        · rw [ht.upper b hb i l hl (he.symm ▸ hm),zero_mul]
        · rw [hz l (mem_univ _) he,mul_zero]
    · have z (x : ι → ℂ) (hx : x ∈ W) : x i = 0 :=
        by_contra fun hh => hi (mem_filter.mpr ⟨mem_univ _,x,hx,hh⟩)
      rw [z _ (hs _ _ hy), Pi.smul_apply, z _ hy, smul_zero]
  refine ⟨w k, Nat.pos_of_ne_zero fun hh => ?_⟩
  have h0 : y ∈ layer R (w k) 0 ⊓ W := ⟨he,hy⟩
  rw [Submodule.finrank_eq_zero.mp hh] at h0
  exact hnz (congrFun (show y = 0 from h0) k)

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Module
open scoped Classical
noncomputable section
namespace Stretch.Cov
variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
variable {R : Rep n ι} {w : ι → Fin n → ℤ}
  {U V W : Space ι} {F : Fin n → ℤ}

lemma split_high (hu : Stable R U) (hv : Stable R V) (hd : Disjoint U V) (F : Fin n → ℤ) :
    dim R (U ⊔ V) F 0 = dim R U F 0 + dim R V F 0 := by
  have he : layer R F 0 ⊓ (U ⊔ V) = (layer R F 0 ⊓ U) ⊔ (layer R F 0 ⊓ V) := by
    refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
    rintro x ⟨h,hx⟩
    obtain ⟨u,hu',v,hv',rfl⟩ := Submodule.mem_sup.mp hx
    have hh (b) (hb : Borel b) :
        R.act b *ᵥ u = charW F b • u ∧ R.act b *ᵥ v = charW F b • v := by
      have hf := (layer_zero_iff ..).mp h b hb
      rw [mulVec_add, smul_add, add_comm (charW F b • u)] at hf
      have eq := sub_eq_sub_iff_add_eq_add.mpr hf
      have hz := Submodule.disjoint_def.mp hd _
        (U.sub_mem (hu b u hu') (U.smul_mem (charW F b) hu'))
        (by rw [eq]; exact V.sub_mem (V.smul_mem _ hv') (hv _ _ hv'))
      exact ⟨sub_eq_zero.mp hz, (sub_eq_zero.mp (eq.symm.trans hz)).symm⟩
    exact Submodule.mem_sup.mpr ⟨u,⟨(layer_zero_iff ..).mpr fun b hb => (hh b hb).1,hu'⟩,
      v,⟨(layer_zero_iff ..).mpr fun b hb => (hh b hb).2,hv'⟩,rfl⟩
  rw [dim, he, rank_sup (hd.mono inf_le_right inf_le_right)]
  rfl

lemma decompose (hr : SelfAdj R) (ht : Tri R w) (hw : Stable R W)
    (hf : Full R W) {E : Fin n → ℤ} (he : Antitone E) (m : ℤ)
    (B : κ → Fin n → ℤ) (f : κ → ℕ) (s : Finset κ)
    (h0 : ∀ F, dim R W F 0 = ∑ k ∈ s, if B k = F then 1 else 0)
    (hc : ∀ k ∈ s, ∀ x ∈ layer R (B k) 0, x ≠ 0 → x ∈ W → dim R (cyclic R x) E m = f k) :
    dim R W E m = ∑ k ∈ s, f k := by
  induction s using Finset.induction_on generalizing W with
  | empty =>
    have hz : W = ⊥ := by
      by_contra hn
      obtain ⟨F,h⟩ := ht.highest hw hn
      rw [h0, sum_empty] at h
      omega
    rw [hz, dim, inf_bot_eq, sum_empty]
    simp
  | @insert k s hk ih =>
    have hpos : 0 < dim R W (B k) 0 := by rw [h0, sum_insert hk, if_pos rfl]; omega
    obtain ⟨x,⟨hx,hx'⟩,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.finrank_eq_zero.mpr hpos.ne')
    let C := cyclic R x
    let T := W ⊓ perp C
    have hs : Stable R C := cyclic_stable _ _
    have hT : Stable R T := hw.inf (hs.perp hr)
    have hl : C ≤ W := cyclic_le hw hx'
    have hd : Disjoint C T := (perp_disjoint C).mono_right inf_le_right
    have ht' : T ≤ W := inf_le_left
    have eq : C ⊔ T = W := split hl
    have hT0 (F) : dim R T F 0 = ∑ j ∈ s, if B j = F then 1 else 0 := by
      have hh := split_high hs hT hd F
      rw [eq, h0, sum_insert hk, cyclic_dim hr hx hn] at hh
      exact (Nat.add_left_cancel hh).symm
    have hh := hf E he
    rw [← eq] at hh
    rw [← eq, (hh.split hs hT hd).2, hc k (mem_insert_self ..) x hx hn hx',
      ih hT (hf.sub hw hr hT ht') hT0 (fun j hj y hy hn' hy' =>
        hc j (mem_insert_of_mem hj) y hy hn' (ht' hy')), sum_insert hk]

lemma strip_bad (R : Rep n ι) (W : Space ι) (B : Fin n → ℤ) (hB : Antitone B)
    (a : Fin n → Fin 2) (h : ¬Antitone (B + Pieri.strip a)) :
    dim R W (B + Pieri.strip a) 0 = 0 := by
  obtain ⟨p,hp,he⟩ := Pieri.adjacent h
  have := hB p.property.le
  have := Pieri.strip_bounds a p.val.1
  have := Pieri.strip_bounds a p.val.2
  simp only [Pi.add_apply] at he
  rw [dim, layer_step _ _ _ p hp (by simp only [Pi.add_apply]; omega),
    layer_neg _ _ (by decide), bot_inf_eq]
  simp

lemma wedge_full {k : ℕ} (hs : Stable R W) (hf : Full R W) :
    Full (tensor (wedge n k) R) (lift (Sub n k) W) :=
  wedge_tri.full hs hf ind_strip

lemma wedge_rule {k : ℕ} (hs : Stable R W) (hf : Full R W)
    {E : Fin n → ℤ} (he : Antitone E) (m : ℤ) :
    dim (tensor (wedge n k) R) (lift (Sub n k) W) E m =
      ∑ s : Sub n k, dim R W (E - indicator s) m := by
  refine (wedge_tri.tensor_rule hs ?_).2 m
  intro s
  obtain ⟨a,ha⟩ := ind_strip s
  obtain ⟨G,hG⟩ := Pieri.sortable E he a
  rw [ha]
  exact Good.sort hs (hf G (hG.correct E 0).1) hG

lemma wedge_high {k : ℕ} (hr : SelfAdj R) {x : ι → ℂ} {B : Fin n → ℤ}
    (hB : Antitone B) (hx : x ∈ layer R B 0) (hn : x ≠ 0) (hf : Full R (cyclic R x))
    (F : Fin n → ℤ) :
    dim (tensor (wedge n k) R) (lift (Sub n k) (cyclic R x)) F 0 =
      ∑ s ∈ univ.filter (fun s : Sub n k => Antitone (B + indicator s)),
        if B + indicator s = F then 1 else 0 := by
  by_cases he : Antitone F
  · rw [wedge_rule (cyclic_stable _ _) hf he, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    simp only [cyclic_dim hr hx hn, eq_sub_iff_add_eq]
    split_ifs <;> first | rfl | subst F; contradiction
  have hz (s : Sub n k) : dim R (cyclic R x) (F - indicator s) 0 =
      if B + indicator s = F then 1 else 0 := by
    simp only [cyclic_dim hr hx hn, eq_sub_iff_add_eq]
  by_cases h : ∃ s : Sub n k, B + indicator s = F
  · obtain ⟨s,rfl⟩ := h
    obtain ⟨a,ha⟩ := ind_strip s
    rw [ha] at he ⊢
    rw [strip_bad _ _ _ hB a he]
    symm
    exact sum_eq_zero fun j hj => if_neg (fun hh : B + indicator j = B + Pieri.strip a => he (hh ▸ (mem_filter.mp hj).2))
  have hn' (s : Sub n k) : B + indicator s ≠ F := fun hh => h ⟨s,hh⟩
  apply le_antisymm
  · refine (wedge_tri.upper_dim _ _ _ _).trans ?_
    simp [hz,hn']
  · simp [hn']

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Module
open scoped ComplexOrder
noncomputable section
namespace Stretch.Cov

variable {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Rep n ι} {S : Rep n κ} {x : ι → ℂ} {z : κ → ℂ} {F E : Fin n → ℤ}

def coords (R : Rep n ι) (x : ι → ℂ) (E : Fin n → ℤ) : Space (Mat n) :=
  (weight R ⊤ E).map (encode R x)

lemma encode_project (hr : SelfAdj R) (x y : ι → ℂ) :
    ∃ v ∈ cyclic R x, encode R x v = encode R x y := by
  obtain ⟨u,hu,v,hv,he⟩ := perp_split (cyclic R x) y
  exact ⟨u,hu,by rw [← he, map_add, (encode_zero hr).mpr hv, add_zero]⟩

lemma encode_weight (hr : SelfAdj R) {v : ι → ℂ} (hv : v ∈ cyclic R x)
    (h : ∀ b, Borel b → ∀ A, encode R x v (A * diagonal b.diag) =
      charW E b * encode R x v A) : diagWeight R E v := by
  intro b hb
  apply sub_eq_zero.mp
  apply encode_inj hr ((cyclic R x).sub_mem (cyclic_stable R x _ _ hv)
    ((cyclic R x).smul_mem _ hv))
  rw [map_sub,map_smul]
  funext A
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,encode_mul,h b hb,sub_self]
  rfl

lemma coords_cyclic (hr : SelfAdj R) (x : ι → ℂ) (E : Fin n → ℤ) :
    coords R x E = (weight R (cyclic R x) E).map (encode R x) := by
  refine le_antisymm ?_ (Submodule.map_mono (fun _ h => ⟨Submodule.mem_top,h.2⟩))
  rintro _ ⟨y,⟨_,hy⟩,rfl⟩
  obtain ⟨v,hv,he⟩ := encode_project hr x y
  refine ⟨v,⟨hv,encode_weight hr hv ?_⟩,he⟩
  intro b hb A
  rw [he, ← encode_mul, hy b hb, map_smul, Pi.smul_apply, smul_eq_mul]

lemma encode_subset (hr : SelfAdj R) (hs : SelfAdj S)
    (hx : x ∈ layer R F 0) (hz : z ∈ layer S F 0) (hn : z ≠ 0) :
    (cyclic R x).map (encode R x) ≤ (cyclic S z).map (encode S z) := by
  rw [cyclic, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨B,rfl⟩,rfl⟩
  let c := (star x ⬝ᵥ x) / (star z ⬝ᵥ z)
  have he : ∀ A, pair R x x A = c * pair S z z A := by
    intro A
    have hf := (reg_pair R x x).add ((Reg.const (-c)).mul (reg_pair S z z))
    have hh := big_cell hf (by
      intro b d hb hd
      rw [pair_high hr hx hx hb hd, pair_high hs hz hz hb hd]
      have hcz : c * (star z ⬝ᵥ z) = star x ⬝ᵥ x :=
        div_mul_cancel₀ _ (mt dotProduct_star_self_eq_zero.mp hn)
      rw [← hcz]
      ring) A
    exact by linear_combination hh
  refine ⟨c • (S.act B *ᵥ z), (cyclic S z).smul_mem c (act_mem _ _ _), ?_⟩
  funext A
  rw [map_smul, Pi.smul_apply,smul_eq_mul,encode_mul,encode_mul]
  exact (he _).symm

lemma coords_le (hr : SelfAdj R) (hs : SelfAdj S)
    (hx : x ∈ layer R F 0) (hz : z ∈ layer S F 0) (hn : z ≠ 0) (E : Fin n → ℤ) :
    coords R x E ≤ coords S z E := by
  rw [coords_cyclic hr, coords_cyclic hs]
  rintro _ ⟨y,⟨hc,hy⟩,rfl⟩
  obtain ⟨v,hv,he⟩ := encode_subset hr hs hx hz hn (Submodule.mem_map.mpr ⟨y,hc,rfl⟩)
  refine ⟨v,⟨hv,encode_weight hs hv ?_⟩,he⟩
  intro b hb A
  rw [he, ← encode_mul, hy b hb, map_smul, Pi.smul_apply, smul_eq_mul]

lemma coords_eq (hr : SelfAdj R) (hs : SelfAdj S)
    (hx : x ∈ layer R F 0) (hn : x ≠ 0) (hz : z ∈ layer S F 0) (hn' : z ≠ 0)
    (E : Fin n → ℤ) : coords R x E = coords S z E :=
  le_antisymm (coords_le hr hs hx hz hn' E) (coords_le hs hr hz hx hn E)

def pureAt (k : κ) (v : ι → ℂ) (p : κ × ι) : ℂ := if p.1 = k then v p.2 else 0

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
lemma part_pure (k j : κ) (v : ι → ℂ) : part j (pureAt k v) = if j = k then v else 0 := by
  funext i
  change (if j = k then v i else 0) = _
  split <;> rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
lemma pure_ne (k : κ) (hn : x ≠ 0) : pureAt k x ≠ 0 := by
  intro he
  have hh := part_pure k k x
  rw [he, map_zero, if_pos rfl] at hh
  exact hn hh.symm

lemma pure_high {G : Fin n → ℤ} {k : κ} (hk : Pi.single k 1 ∈ layer S G 0)
    (hx : x ∈ layer R F 0) : pureAt k x ∈ layer (tensor S R) (G + F) 0 := by
  apply (layer_zero_iff ..).mpr
  intro b hb
  have he := (layer_zero_iff ..).mp hk b hb
  rw [mulVec_single_one] at he
  funext ⟨j,i⟩
  have ht := part_act S R b j (pureAt k x)
  rw [sum_eq_single_of_mem k (mem_univ _), part_pure, if_pos rfl,
    (layer_zero_iff ..).mp hx b hb] at ht
  · have hh : S.act b j k = charW G b * ((Pi.single k 1 : κ → ℂ) j) := congrFun he j
    refine (congrFun ht i).trans ?_
    simp only [hh, Pi.single_apply, hb.plus, Pi.smul_apply, smul_eq_mul, pureAt]
    split <;> ring
  · intro l _ hl
    rw [part_pure, if_neg hl, mulVec_zero,smul_zero]

lemma pure_encode (S : Rep n κ) (R : Rep n ι) (k : κ) (x : ι → ℂ)
    (v : κ × ι → ℂ) (A : Mat n) :
    encode (tensor S R) (pureAt k x) v A =
      ∑ j, S.act A k j * encode R x (part j v) A := by
  let y := (tensor S R).act A *ᵥ v
  have he : star (pureAt k x) ⬝ᵥ y = star x ⬝ᵥ part k y := by
    rw [dotProduct, Fintype.sum_prod_type, sum_eq_single_of_mem k (mem_univ _)]
    · simp only [Pi.star_apply,pureAt, if_true]
      rfl
    · intro j _ hj
      simp [pureAt,hj]
  change star (pureAt k x) ⬝ᵥ y = _
  rw [he]
  unfold y
  rw [part_act, dotProduct_sum]
  exact sum_congr rfl fun j _ => by rw [dotProduct_smul,smul_eq_mul]; rfl

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Module
noncomputable section
namespace Stretch.Cov

variable {n k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Rep n ι} {x : ι → ℂ} {L E : Fin n → ℤ}

def initial (h : k ≤ n) : Sub n k := ⟨univ.image (Fin.castLE h), by
  change (univ.image (Fin.castLE h)).card = k
  rw [card_image_of_injective _ (Fin.castLE_injective h),card_fin]⟩

lemma initial_ix (h : k ≤ n) (i : Fin k) : ix (initial h) i = Fin.castLE h i := by
  symm
  exact congrFun (orderEmbOfFin_unique (s := (initial h).val) (initial h).property
    (f := Fin.castLE h) (fun j => mem_image.mpr ⟨j,mem_univ _,rfl⟩) (fun _ _ h => h)) i

def column (k : ℕ) (i : Fin n) : ℤ := if i.val < k then 1 else 0

lemma initial_ind (h : k ≤ n) : indicator (initial h) = column k := by
  funext i
  have he : i ∈ (initial h).val ↔ i.val < k := by
    constructor
    · intro hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact a.isLt
    · intro hi
      exact mem_image.mpr ⟨⟨i.val,hi⟩,mem_univ _,rfl⟩
  simp only [indicator, column, he]

lemma initial_high (h : k ≤ n) : Pi.single (initial h) 1 ∈ layer (wedge n k) (column k) 0 := by
  apply (layer_zero_iff ..).mpr
  intro b hb
  rw [mulVec_single_one]
  funext s
  change (wedge n k).act b s (initial h) = _
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split
  · rename_i he
    subst s
    rw [wedge_tri.diag b hb, initial_ind, mul_one]
  · rename_i he
    rw [mul_zero]
    apply wedge_tri.upper b hb _ _ (Ne.symm he)
    rw [ind_row, ind_row]
    refine sum_le_sum fun i _ => ?_
    rw [initial_ix]
    have hl : (Iio i).image (ix s) ⊆ Iio (ix s i) :=
      image_subset_iff.mpr fun _ ha => mem_Iio.mpr ((ix s).strictMono (mem_Iio.mp ha))
    have hh := card_le_card hl
    rw [card_image_of_injective _ (ix s).injective, Fin.card_Iio, Fin.card_Iio] at hh
    exact Int.ofNat_le.mpr hh

def ExistsTop (L : Fin n → ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (R : Rep n ι)
    (w : ι → Fin n → ℤ) (x : ι → ℂ),
    Tri R w ∧ SelfAdj R ∧ Full R ⊤ ∧ x ∈ layer R L 0 ∧ x ≠ 0

lemma trivial_high : (1 : Unit → ℂ) ∈ layer (trivial n) 0 0 := by
  apply (layer_zero_iff ..).mpr
  intro b _
  change (1 : Matrix Unit Unit ℂ) *ᵥ _ = _
  simp [charW]

lemma trivial_adj : SelfAdj (trivial n) := by
  intro A
  exact conjTranspose_one.symm

lemma exists_zero : ExistsTop (0 : Fin n → ℤ) := by
  refine ⟨Unit,inferInstance,inferInstance,trivial n,fun _ => 0,1,?_,trivial_adj,
    base_full,trivial_high,one_ne_zero⟩
  constructor
  · intro b _ k
    change (1 : Matrix Unit Unit ℂ) k k = _
    simp [charW]
  · exact fun _ _ _ _ h => (h (Subsingleton.elim ..)).elim
  · exact fun _ _ _ _ h => (h (Subsingleton.elim ..)).elim

lemma lift_top (κ ι : Type) : lift κ (⊤ : Space ι) = ⊤ :=
  top_unique fun _ _ _ => Submodule.mem_top

lemma ExistsTop.add (hl : ExistsTop L) (h : k ≤ n) :
    ExistsTop (column k + L) := by
  obtain ⟨ι,fi,de,R,w,x,ht,hr,hf,hx,hn⟩ := hl
  refine ⟨Sub n k × ι,inferInstance,inferInstance,tensor (wedge n k) R,_,
    pureAt (initial h) x,wedge_tri.tensor ht,wedge_adj.tensor hr,?_,
    pure_high (initial_high h) hx,pure_ne _ hn⟩
  rw [← lift_top]
  exact wedge_full (fun _ _ _ => Submodule.mem_top) hf

lemma peel (hl : Antitone L) (hn : ∀ i, 0 ≤ L i) (hz : L ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ∃ B : Fin n → ℤ, Antitone B ∧ (∀ i, 0 ≤ B i) ∧
      L = column k + B ∧ (∑ i, B i) < ∑ i, L i := by
  let s := univ.filter fun i => 0 < L i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have hi' : 0 < L i := lt_of_le_of_ne (hn i) (Ne.symm hi)
  have hs : 0 < s.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
  have he (j : Fin n) : j.val < s.card ↔ 0 < L j := by
    constructor
    · intro hj
      by_contra h
      have hh : s ⊆ Iio j := fun a ha => mem_Iio.mpr (lt_of_not_ge fun h' =>
        h ((mem_filter.mp ha).2.trans_le (hl h')))
      have hh' := card_le_card hh
      rw [Fin.card_Iio] at hh'
      omega
    · intro hj
      have hh : Iic j ⊆ s := fun a ha =>
        mem_filter.mpr ⟨mem_univ _,hj.trans_le (hl (mem_Iic.mp ha))⟩
      have hh' := card_le_card hh
      rw [Fin.card_Iic] at hh'
      omega
  have hk : s.card ≤ n := by simpa using card_le_univ s
  refine ⟨s.card,hs,hk,L - column s.card,?_,?_,(add_sub_cancel _ _).symm,?_⟩
  · intro a b hab
    have := hl hab
    simp only [Pi.sub_apply, column, he]
    split_ifs <;> omega
  · intro a
    have := hn a
    simp only [Pi.sub_apply, column, he]
    split <;> omega
  · simp only [Pi.sub_apply, sum_sub_distrib]
    rw [← initial_ind hk, ind_sum]
    omega

lemma exists_top (hl : Antitone L) (hn : ∀ i, 0 ≤ L i) : ExistsTop L := by
  generalize hd : (∑ i, L i).toNat = d
  induction d using Nat.strong_induction_on generalizing L with
  | h d ih =>
    by_cases hz : L = 0
    · subst L; exact exists_zero
    obtain ⟨k,_,hk,B,hb,hb',he,hlt⟩ := peel hl hn hz
    have := sum_nonneg (s := univ) (fun i _ => hb' i)
    rw [he]
    exact (ih _ (show (∑ i, B i).toNat < d by omega) hb hb' rfl).add hk

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Module
noncomputable section
namespace Stretch.Cov
open Stretch.Flag
variable {n k : ℕ} [NeZero n]

def flagMinor (s : Col n) (A : Mat n) :=
  (A.submatrix (Fin.castLE s.property.2.le) (s.val.orderEmbOfFin rfl)).det

def flagTerm (L : Fin n → ℤ) (a : Col n → ℕ) (A : Mat n) :=
  A.det ^ (L bottom).toNat * ∏ s, flagMinor s A ^ a s

def funcs (L E : Fin n → ℤ) : Space (Mat n) := Submodule.span ℂ (flagTerm L '' patterns L E)

def singleCol (s : Col n) (t : Col n) : ℕ := if s = t then 1 else 0

lemma last_column (hk : k < n) : column k (bottom : Fin n) = 0 := by
  simp [bottom,column,show ¬(n-1 < k) by omega]

lemma single_pat (s : Col n) :
    singleCol s ∈ patterns (column s.val.card) (indicator (⟨s.val,rfl⟩ : Sub n s.val.card)) := by
  have he (f : Col n → Prop) [DecidablePred f] :
      (∑ t, if f t then (singleCol s t : ℤ) else 0) = if f s then 1 else 0 := by
    rw [sum_eq_single_of_mem s (mem_univ _)]
    · simp [singleCol]
    · intro j _ hj
      simp [singleCol, Ne.symm hj]
  constructor <;> intro i <;> rw [last_column s.property.2,sub_zero] <;> exact he _

lemma single_prod (s : Col n) (a : Col n → ℕ) (L : Fin n → ℤ) (A : Mat n) :
    flagTerm (column s.val.card + L) (singleCol s + a) A = flagMinor s A * flagTerm L a A := by
  have he : ∏ t, flagMinor t A ^ singleCol s t = flagMinor s A := by
    rw [prod_eq_single_of_mem s (mem_univ _)]
    · simp [singleCol]
    · intro j _ hj
      simp [singleCol, Ne.symm hj]
  simp only [flagTerm, Pi.add_apply, last_column s.property.2, zero_add, pow_add, prod_mul_distrib, he]
  ring

lemma single_split (L E : Fin n → ℤ) (s : Col n) (a : Col n → ℕ)
    (ha : singleCol s + a ∈ patterns (column s.val.card + L) E) :
    a ∈ patterns L (E - indicator (⟨s.val,rfl⟩ : Sub n s.val.card)) := by
  have hb := single_pat s
  have addIf (P : Prop) [Decidable P] (x y : ℤ) :
      (if P then x+y else 0) = (if P then x else 0) + (if P then y else 0) := by
    split <;> simp
  constructor
  · intro i
    have hh := ha.1 i
    simp only [Pi.add_apply, Nat.cast_add, addIf, sum_add_distrib, hb.1] at hh
    omega
  · intro i
    have hh := ha.2 i
    simp only [Pi.add_apply, Nat.cast_add, addIf, sum_add_distrib, hb.2] at hh
    simp only [Pi.sub_apply]
    omega

lemma find_col {L E : Fin n → ℤ} (hl : Antitone L) (hp : 0 < k) (hk : k < n)
    {a : Col n → ℕ} (ha : a ∈ patterns (column k + L) E) :
    ∃ s : Col n, s.val.card = k ∧ ∃ b, a = singleCol s + b := by
  let i : Fin n := ⟨k-1,by omega⟩
  let j : Fin n := ⟨k,hk⟩
  have hz : ∃ s : Col n, s.val.card = k ∧ 0 < a s := by
    by_contra! he
    have heq : (column k + L : Fin n → ℤ) i - (column k + L : Fin n → ℤ) bottom =
        (column k + L : Fin n → ℤ) j - (column k + L : Fin n → ℤ) bottom := by
      rw [← ha.1, ← ha.1]
      refine sum_congr rfl fun s _ => ?_
      by_cases h : s.val.card = k
      · simp [Nat.eq_zero_of_le_zero (he s h)]
      simp only [i,j]
      split_ifs <;> first | rfl | omega
    have := hl (show i ≤ j by simp [i,j,Fin.le_def])
    rw [sub_left_inj] at heq
    simp only [Pi.add_apply,column,show i.val < k by simp only [i]; omega,
      show ¬j.val < k by simp [j],if_true,if_false] at heq
    omega
  obtain ⟨s,h,hp'⟩ := hz
  have hs : singleCol s ≤ a := by
    intro t
    by_cases ht : s = t
    · subst t; simpa [singleCol] using (show 1 ≤ a s from hp')
    · simp [singleCol,ht]
  exact ⟨s,h,exists_add_of_le hs⟩

def factor (hk : k ≤ n) (s : Sub n k) (A : Mat n) := (wedge n k).act A (initial hk) s

omit [NeZero n] in
lemma factor_proper (s : Col n) (A : Mat n) :
    factor s.property.2.le (⟨s.val,rfl⟩ : Sub n s.val.card) A = flagMinor s A := by
  unfold factor flagMinor
  rw [wedge_apply]
  congr 1
  ext i j
  rw [submatrix_apply,submatrix_apply,initial_ix]
  rfl

omit [NeZero n] in
lemma factor_full (s : Sub n n) (A : Mat n) : factor le_rfl s A = A.det := by
  have hs : s = initial le_rfl := by
    apply Subtype.ext
    rw [eq_univ_of_card s.val (by rw [Fintype.card_fin]; exact s.property),
      eq_univ_of_card (initial (le_refl n)).val (by rw [Fintype.card_fin]; exact (initial (le_refl n)).property)]
  rw [hs, factor, wedge_apply]
  congr 1
  ext i j
  rw [submatrix_apply, initial_ix, initial_ix]
  rfl

omit [NeZero n] in
lemma row_full (s : Sub n n) (i : Fin n) : indicator s i = 1 := by
  have h : s.val = univ := eq_univ_of_card _ (by rw [Fintype.card_fin]; exact s.property)
  simp [indicator,h]

lemma full_pat (L E : Fin n → ℤ) (s : Sub n n) :
    patterns (column n + L) E = patterns L (E - indicator s) := by
  ext a
  simp only [patterns, Set.mem_ofPred_eq, Pi.add_apply, Pi.sub_apply, column,
    Fin.isLt, if_true, row_full]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> intro i <;> have := h i <;> have := g i <;> omega

lemma full_prod (L : Fin n → ℤ) (hl : ∀ i, 0 ≤ L i) (a : Col n → ℕ) (A : Mat n) :
    flagTerm (column n + L) a A = A.det * flagTerm L a A := by
  have ht : ((column n + L : Fin n → ℤ) bottom).toNat = (L bottom).toNat + 1 := by
    have := hl bottom
    simp only [Pi.add_apply, column, Fin.isLt, if_true]
    omega
  rw [flagTerm, flagTerm,ht,pow_succ',mul_assoc]

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Module Stretch.Flag
noncomputable section
namespace Stretch.Cov

variable {n k : ℕ} [NeZero n] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Rep n ι} {x : ι → ℂ} {L E : Fin n → ℤ}

lemma proper_add (s : Col n) (L E : Fin n → ℤ) (a : Col n → ℕ)
    (ha : a ∈ patterns L (E - indicator (⟨s.val,rfl⟩ : Sub n s.val.card))) :
    singleCol s + a ∈ patterns (column s.val.card + L) E := by
  simpa only [add_sub_cancel] using patterns_add (single_pat s) ha

lemma factor_mem (hp : 0 < k) (hk : k ≤ n) (s : Sub n k) (hn : ∀ i, 0 ≤ L i)
    {f : Mat n → ℂ} (hf : f ∈ funcs L (E - indicator s)) :
    factor hk s * f ∈ funcs (column k + L) E := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
  | smul _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | mem f h =>
    obtain ⟨a,ha,rfl⟩ := h
    apply Submodule.subset_span
    rcases hk.eq_or_lt with h | h
    · subst k
      refine ⟨a,by rwa [full_pat L E s], ?_⟩
      funext A
      rw [Pi.mul_apply, factor_full, full_prod L hn]
    · obtain ⟨s,hs⟩ := s
      change s.card = k at hs
      subst k
      let t : Col n := ⟨s,hp,h⟩
      refine ⟨_,proper_add t L E a ha, ?_⟩
      funext A
      exact (single_prod t a L A).trans (congrArg (fun c => c * flagTerm L a A)
        (factor_proper t A).symm)

lemma factor_span (hl : Antitone L) (hn : ∀ i, 0 ≤ L i) (hp : 0 < k) (hk : k ≤ n)
    {T : Space (Mat n)} (ht : ∀ s : Sub n k, ∀ f ∈ funcs L (E - indicator s), factor hk s * f ∈ T) :
    funcs (column k + L) E ≤ T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  rcases hk.eq_or_lt with h | h
  · subst k
    rw [full_pat L E (initial le_rfl)] at ha
    have he : flagTerm (column n + L) a = factor le_rfl (initial le_rfl) * flagTerm L a := by
      funext A
      rw [Pi.mul_apply,factor_full,full_prod L hn]
    rw [he]
    exact ht _ _ (Submodule.subset_span ⟨_,ha,rfl⟩)
  obtain ⟨s,hs,b,rfl⟩ := find_col hl hp h ha
  subst k
  let t : Sub n s.val.card := ⟨s.val,rfl⟩
  have he : flagTerm (column s.val.card + L) (singleCol s + b) =
      factor hk t * flagTerm L b := by
    funext A
    rw [Pi.mul_apply, single_prod, show factor hk t A = _ from factor_proper s A]
  rw [he]
  exact ht _ _ (Submodule.subset_span ⟨_,single_split L E s b ha,rfl⟩)

lemma funcs_zero (E : Fin n → ℤ) :
    coords (trivial n) 1 E = funcs 0 E := by
  have he (a : Col n → ℕ) (ha : a ∈ patterns 0 E) : a = 0 ∧ E = 0 := by
    have h := ha.1 0
    have hs (s : Col n) : (0 : Fin n).val < s.val.card := s.property.1
    simp only [hs,if_true,Pi.zero_apply,sub_self] at h
    have hz : a = 0 := funext fun s => Int.ofNat_injective
      ((sum_eq_zero_iff_of_nonneg (fun i _ => Int.natCast_nonneg (a i))).mp h s (mem_univ s))
    subst a
    exact ⟨rfl,funext fun i => by simpa using (ha.2 i).symm⟩
  have hh (v : Unit → ℂ) : encode (trivial n) 1 v = fun _ => v () := by
    funext A
    change star (1 : Unit → ℂ) ⬝ᵥ ((1 : Matrix Unit Unit ℂ) *ᵥ v) = _
    simp [dotProduct]
  have ht : Tri (trivial n) (fun _ => 0) := by
    constructor
    · intro b _ k
      change (1 : Matrix Unit Unit ℂ) k k = _
      simp [charW]
    · exact fun _ _ _ _ h => (h (Subsingleton.elim ..)).elim
    · exact fun _ _ _ _ h => (h (Subsingleton.elim ..)).elim
  apply le_antisymm
  · rintro _ ⟨v,⟨_,hv⟩,rfl⟩
    by_cases h : v () = 0
    · rw [hh,h]; exact Submodule.zero_mem _
    have hz : (0 : Fin n → ℤ) = E := ht.weight_of hv h
    subst E
    have ha : (0 : Col n → ℕ) ∈ patterns 0 0 := by constructor <;> intro i <;> simp
    have ht' : flagTerm (0 : Fin n → ℤ) 0 ∈ funcs 0 0 := Submodule.subset_span ⟨_,ha,rfl⟩
    rw [show encode (trivial n) 1 v = v () • flagTerm 0 (0 : Col n → ℕ) by
      rw [hh]; funext A; simp [flagTerm]]
    exact Submodule.smul_mem _ _ ht'
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨rfl,rfl⟩ := he a ha
    refine ⟨1,⟨Submodule.mem_top,?_⟩,?_⟩
    · intro b _
      change (1 : Matrix Unit Unit ℂ) *ᵥ _ = _
      simp [charW]
    · rw [hh]; funext A; simp [flagTerm]

lemma coords_add (hl : Antitone L) (hn : ∀ i, 0 ≤ L i) (hp : 0 < k) (hk : k ≤ n)
    (h : ∀ E, coords R x E = funcs L E) (E : Fin n → ℤ) :
    coords (tensor (wedge n k) R) (pureAt (initial hk) x) E = funcs (column k + L) E := by
  have ht : lift (Sub n k) (⊤ : Space ι) = ⊤ := lift_top _ _
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    rw [← ht] at hv
    have hv' := (wedge_tri.wt_iff E v).mp hv
    have he : encode (tensor (wedge n k) R) (pureAt (initial hk) x) v =
        ∑ s, factor hk s * encode R x (part s v) := by
      funext A
      rw [pure_encode,Finset.sum_apply]
      rfl
    rw [he]
    refine Submodule.sum_mem _ fun s _ => factor_mem hp hk s hn ?_
    rw [← h]
    exact ⟨_,hv' s,rfl⟩
  · apply factor_span hl hn hp hk
    intro s f hf
    rw [← h] at hf
    obtain ⟨v,hv,rfl⟩ := hf
    refine ⟨pureAt s v, ?_, ?_⟩
    · rw [← ht]
      apply (wedge_tri.wt_iff _ _).mpr
      intro j
      rw [part_pure]
      split
      · subst j; exact hv
      · exact Submodule.zero_mem _
    · funext A
      rw [pure_encode, sum_eq_single_of_mem s (mem_univ _),part_pure,if_pos rfl]
      · rfl
      · intro j _ hj
        rw [part_pure,if_neg hj,map_zero,Pi.zero_apply,mul_zero]

lemma coords_flag (hl : Antitone L) (hn : ∀ i, 0 ≤ L i) (hr : SelfAdj R)
    (hx : x ∈ layer R L 0) (hne : x ≠ 0) (E : Fin n → ℤ) : coords R x E = funcs L E := by
  generalize hd : (∑ i, L i).toNat = d
  induction d using Nat.strong_induction_on generalizing ι L E with
  | h d ih =>
    by_cases hz : L = 0
    · subst L
      rw [coords_eq hr trivial_adj hx hne trivial_high one_ne_zero,funcs_zero]
    obtain ⟨k,hp,hk,B,hb,hb',he,hlt⟩ := peel hl hn hz
    have := sum_nonneg (s := univ) (fun i _ => hb' i)
    obtain ⟨κ,fi,de,S,_,y,_,hs,_,hy,hy'⟩ := exists_top hb hb'
    have hB (G) : coords S y G = funcs B G :=
      ih _ (show (∑ i, B i).toNat < d by omega) hb hb' hs hy hy' G rfl
    rw [he] at hx ⊢
    rw [coords_eq hr (wedge_adj.tensor hs) hx hne (pure_high (initial_high hk) hy)
      (pure_ne _ hy'), coords_add hb hb' hp hk hB]

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Module Stretch.Flag Polynomial
noncomputable section
namespace Stretch.Cov
variable {n : ℕ}

def spec (A : Mat n) := MvPolynomial.eval (fun p : Fin n × Fin n => A p.1 p.2)
def embed (n : ℕ) := algebraMap (Coord n) (FieldOf n)

def ev (A : Mat n) (t : ℂ) : Polynomial (Coord n) →+* ℂ :=
  (evalRingHom t).comp (mapRingHom (spec A))

def inc (n : ℕ) : Polynomial (Coord n) →+* Polynomial (FieldOf n) :=
  mapRingHom (embed n)

lemma ev_eq (A : Mat n) (t : ℂ) (p : Polynomial (Coord n)) :
    ev A t p = (p.map (spec A)).eval t := rfl

lemma ev_smul (A : Mat n) (t c : ℂ) (p : Polynomial (Coord n)) :
    ev A t (c • p) = c * ev A t p := by
  rw [Algebra.smul_def, _root_.map_mul, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  congr 1
  rw [ev_eq, map_C, eval_C, spec, MvPolynomial.eval_C]

lemma inc_smul (c : ℂ) (p : Polynomial (Coord n)) : inc n (c • p) = c • inc n p := by
  rw [Algebra.smul_def, Algebra.smul_def c, _root_.map_mul, Polynomial.algebraMap_apply,
    Polynomial.algebraMap_apply, IsScalarTower.algebraMap_apply ℂ (Coord n) (FieldOf n)]
  congr 1
  exact Polynomial.map_C (embed n)

lemma spec_X (A : Mat n) (i j : Fin n) : spec A (MvPolynomial.X (i,j)) = A i j :=
  MvPolynomial.eval_X _

lemma spec_ext {p : Coord n} (h : ∀ A : Mat n, spec A p = 0) : p = 0 := by
  apply MvPolynomial.funext
  intro f
  rw [map_zero]
  exact h (Matrix.of fun i j => f (i,j))

def universal (n : ℕ) : Coord n :=
  Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (i,j))

lemma spec_det (A : Mat n) : spec A (universal n) = A.det := by
  rw [universal, RingHom.map_det]
  congr 1
  ext i j
  exact spec_X A i j

lemma universal_ne : universal n ≠ 0 := by
  intro h
  have hh := spec_det (1 : Mat n)
  rw [h, map_zero, det_one] at hh
  exact zero_ne_one hh

lemma spec_cancel (d : ℕ) {p : Coord n} (h : ∀ A : Mat n, A.det^d * spec A p = 0) :
    p = 0 := by
  have hz : universal n ^ d * p = 0 := by
    apply spec_ext
    intro A
    rw [_root_.map_mul, _root_.map_pow, spec_det, h]
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero d universal_ne)

def qEntry (i j : Fin n) : Polynomial (Coord n) :=
  ∑ k ∈ Iic j, C (MvPolynomial.X (i,k) * MvPolynomial.C
    (((j.val-k.val).factorial : ℂ)⁻¹)) * X^(j.val-k.val)

lemma inc_entry (i j : Fin n) : inc n (qEntry i j) = orbitEntry i j := by
  change (qEntry i j).map (embed n) = _
  rw [qEntry,Polynomial.map_sum,orbitEntry]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, _root_.map_mul,
    div_eq_mul_inv]
  have he (x : ℂ) : embed n (MvPolynomial.C x) = algebraMap ℂ (FieldOf n) x := by
    rw [IsScalarTower.algebraMap_apply ℂ (Coord n) (FieldOf n), MvPolynomial.algebraMap_eq]
    rfl
  rw [he, map_inv₀, map_natCast]
  rfl

lemma ev_entry (A : Mat n) (t : ℂ) (i j : Fin n) :
    ev A t (qEntry i j) = (A * expE n t) i j := by
  rw [ev_eq,qEntry,Polynomial.map_sum,eval_finsetSum,Matrix.mul_apply]
  have hs : Iic j = univ.filter (fun k => k ≤ j) := by ext; simp
  rw [hs, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k ≤ j
  · rw [if_pos h,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,eval_mul,eval_pow,
      eval_C,eval_X,_root_.map_mul,spec_X, spec,MvPolynomial.eval_C,expE,of_apply,if_pos h]
    ring
  · simp [expE,h]

def qMinor (s : Col n) : Polynomial (Coord n) :=
  Matrix.det (Matrix.of fun i j : Fin s.val.card =>
    qEntry (Fin.castLE s.property.2.le i) (s.val.orderEmbOfFin rfl j))

lemma inc_minor (s : Col n) : inc n (qMinor s) = Flag.minor s := by
  rw [qMinor,RingHom.map_det,Flag.minor]
  congr 1
  apply Matrix.ext
  intro i j
  exact inc_entry (Fin.castLE s.property.2.le i) (s.val.orderEmbOfFin rfl j)

lemma ev_minor (A : Mat n) (t : ℂ) (s : Col n) :
    ev A t (qMinor s) = flagMinor s (A * expE n t) := by
  rw [qMinor,RingHom.map_det,flagMinor]
  congr 1
  ext i j
  exact ev_entry _ _ _ _

lemma det_exp (t : ℂ) : (expE n t).det = 1 := by
  have hu : (expE n t).IsUpperTriangular := by
    rw [← u_exp]
    exact u_upper _
  rw [det_of_isUpperTriangular hu]
  simp [expE]

variable [NeZero n]

def Link (L : Fin n → ℤ) (p : Polynomial (FieldOf n)) (f : Mat n → ℂ) :=
  ∃ q : Polynomial (Coord n), inc n q = p ∧
    ∀ A t, f (A * expE n t) = A.det^(L bottom).toNat * ev A t q

lemma link_term (L : Fin n → ℤ) (a : Col n → ℕ) : Link L (term a) (flagTerm L a) := by
  refine ⟨∏ s, qMinor s ^ a s, ?_, ?_⟩
  · simp only [term,_root_.map_prod,_root_.map_pow,inc_minor]
  · intro A t
    simp only [flagTerm,det_mul,det_exp,mul_one,_root_.map_prod,_root_.map_pow,ev_minor]

variable {L E : Fin n → ℤ} {p q : Polynomial (FieldOf n)} {f g : Mat n → ℂ}

lemma link_zero : Link L 0 0 :=
  ⟨0,_root_.map_zero _,fun _ _ => by rw [_root_.map_zero,mul_zero];rfl⟩

lemma Link.add (h : Link L p f) (k : Link L q g) : Link L (p+q) (f+g) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  exact ⟨a+b,_root_.map_add _ _ _, fun A t => by
    rw [Pi.add_apply,ha,hb,_root_.map_add,mul_add]⟩

lemma Link.smul (h : Link L p f) (c : ℂ) : Link L (c • p) (c • f) := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨c • a,inc_smul _ _,fun A t => by
    rw [Pi.smul_apply,smul_eq_mul,ha,ev_smul,mul_left_comm]⟩

lemma link_space (h : p ∈ space L E) : ∃ f ∈ funcs L E, Link L p f := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,rfl⟩ := h
    exact ⟨_,Submodule.subset_span ⟨a,ha,rfl⟩,link_term L a⟩
  | zero => exact ⟨_,Submodule.zero_mem _,link_zero⟩
  | add _ _ _ _ h k =>
    obtain ⟨_,hf,h⟩ := h
    obtain ⟨_,hg,k⟩ := k
    exact ⟨_,Submodule.add_mem _ hf hg,h.add k⟩
  | smul c _ _ h =>
    obtain ⟨_,hf,h⟩ := h
    exact ⟨_,Submodule.smul_mem _ c hf,h.smul c⟩

lemma link_func (h : f ∈ funcs L E) : ∃ p ∈ space L E, Link L p f := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,rfl⟩ := h
    exact ⟨_,Submodule.subset_span ⟨a,ha,rfl⟩,link_term L a⟩
  | zero => exact ⟨_,Submodule.zero_mem _,link_zero⟩
  | add _ _ _ _ h k =>
    obtain ⟨_,hf,h⟩ := h
    obtain ⟨_,hg,k⟩ := k
    exact ⟨_,Submodule.add_mem _ hf hg,h.add k⟩
  | smul c _ _ h =>
    obtain ⟨_,hf,h⟩ := h
    exact ⟨_,Submodule.smul_mem _ c hf,h.smul c⟩

end Stretch.Cov
end

open OMA.S_mo_496091 Finset Matrix Module Stretch.Flag Polynomial
noncomputable section
namespace Stretch.Cov
variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Rep n ι} {x v : ι → ℂ} {L E : Fin n → ℤ}
  {p q : Polynomial (FieldOf n)} {f g : Mat n → ℂ}

lemma Link.sub (h : Link L p f) (k : Link L q g) : Link L (p-q) (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

lemma Link.zero_iff (h : Link L p f) : p = 0 ↔ f = 0 := by
  obtain ⟨a,rfl,ha⟩ := h
  constructor
  · intro he
    have hz : a = 0 := by
      apply Polynomial.map_injective (embed n) (IsFractionRing.injective _ _)
      rw [Polynomial.map_zero]
      exact he
    funext A
    simpa [exp_zero,hz] using ha A 0
  · intro hf
    have he (A : Mat n) : C (A.det^(L bottom).toNat) * a.map (spec A) = 0 := by
      apply Polynomial.funext
      intro t
      rw [eval_mul,eval_C,eval_zero,← ev_eq,← ha,hf,Pi.zero_apply]
    have hz : a = 0 := by
      apply Polynomial.ext
      intro d
      rw [Polynomial.coeff_zero]
      apply spec_cancel (L bottom).toNat
      intro A
      have hh := congrArg (fun p : ℂ[X] => p.coeff d) (he A)
      simpa only [coeff_C_mul,coeff_map,Polynomial.coeff_zero] using hh
    rw [hz,_root_.map_zero]

lemma Link.eq (h : Link L p f) (k : Link L q g) : p = q ↔ f = g := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := f), (h.sub k).zero_iff]

omit [NeZero n] in
lemma encoded_coeff (x v : ι → ℂ) (R : Rep n ι) (A : Mat n) (d : ℕ) :
    (∑ i, C ((star x ᵥ* R.act A) i) * radial (orbit R v i) (e n)).coeff d =
      encode R x (coeff R d v) A := by
  change _ = star x ⬝ᵥ R.act A *ᵥ coeff R d v
  rw [dotProduct_mulVec,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_apply,dotProduct]

lemma Link.coeff_iff (h : Link L p (encode R x v)) (d : ℕ) :
    p.coeff d = 0 ↔ encode R x (coeff R d v) = 0 := by
  obtain ⟨a,rfl,ha⟩ := h
  have hs (A : Mat n) :
      C (A.det^(L bottom).toNat) * a.map (spec A) =
        ∑ i, C ((star x ᵥ* R.act A) i) * radial (orbit R v i) (e n) := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_C,← ev_eq,← ha,eval_finsetSum]
    change star x ⬝ᵥ R.act (A * expE n t) *ᵥ v = _
    rw [_root_.map_mul,← mulVec_mulVec,dotProduct_mulVec]
    simp only [eval_mul,eval_C,radial_e,dotProduct]
  have he (A : Mat n) : A.det ^ (L bottom).toNat * spec A (a.coeff d) =
      encode R x (coeff R d v) A := by
    rw [← encoded_coeff, ← hs, coeff_C_mul, coeff_map]
  change (a.map (embed n)).coeff d = 0 ↔ _
  rw [coeff_map]
  constructor
  · intro hf
    have hz : a.coeff d = 0 := (IsFractionRing.injective (Coord n) (FieldOf n))
      (hf.trans (_root_.map_zero _).symm)
    funext A
    rw [← he, hz, _root_.map_zero, mul_zero]
    rfl
  · intro hf
    have hz : a.coeff d = 0 := spec_cancel (L bottom).toNat fun A =>
      (he A).trans (congrFun hf A)
    rw [hz,_root_.map_zero]

lemma Link.filtration (h : Link L p (encode R x v)) (hr : SelfAdj R)
    (hv : v ∈ weight R (cyclic R x) E) (hp : p ∈ space L E) (m : ℤ) :
    p ∈ stage (space L E) m ↔ v ∈ filt R (cyclic R x) E (m+1).toNat := by
  constructor
  · intro he
    exact ⟨hv,fun j hj => encode_inj hr (coeff_mem (cyclic_stable R x) hv.1 j)
      ((h.coeff_iff j).mp (he.2 j (by omega)))⟩
  · intro he
    refine ⟨hp, fun j hj => (h.coeff_iff j).mpr ?_⟩
    rw [he.2 j (by omega), _root_.map_zero]

lemma equal_rank (hr : SelfAdj R) (x : ι → ℂ) (h : coords R x E = funcs L E) (m : ℤ) :
    finrank ℂ (stage (space L E) m) =
      finrank ℂ (filt R (cyclic R x) E (m+1).toNat) := by
  rw [coords_cyclic hr] at h
  let U := stage (space L E) m
  let V := filt R (cyclic R x) E (m+1).toNat
  have hin {a b : V} (he : encode R x a.val = encode R x b.val) : a = b := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact encode_inj hr ((cyclic R x).sub_mem a.property.1.1 b.property.1.1)
      (by rw [map_sub,he,sub_self])
  have ex (a : U) : ∃ b : V, Link L a.val (encode R x b.val) := by
    obtain ⟨f,hf,hp⟩ := link_space a.property.1
    rw [← h] at hf
    obtain ⟨v,hv,rfl⟩ := hf
    exact ⟨⟨v,(hp.filtration hr hv a.property.1 m).mp a.property⟩,hp⟩
  choose g hg using ex
  let T : U →ₗ[ℂ] V := {
    toFun := g
    map_add' := fun a b => hin (by
      rw [Submodule.coe_add,map_add]
      exact ((hg (a+b)).eq ((hg a).add (hg b))).mp rfl)
    map_smul' := fun c a => hin (by
      rw [Submodule.coe_smul_of_tower,map_smul]
      exact ((hg (c • a)).eq ((hg a).smul c)).mp rfl) }
  have ht : Function.Bijective T := by
    constructor
    · intro a b he
      change g a = g b at he
      exact Subtype.ext (((hg a).eq (hg b)).mpr (by rw [he]))
    · intro b
      have hb : encode R x b.val ∈ funcs L E := by
        rw [← h]
        exact ⟨_,b.property.1,rfl⟩
      obtain ⟨p,hp,hq⟩ := link_func hb
      let a : U := ⟨p,(hq.filtration hr b.property.1 hp m).mpr b.property⟩
      exact ⟨a,hin (((hg a).eq hq).mp rfl)⟩
  exact (LinearEquiv.ofBijective T ht).finrank_eq

lemma identify (hl : Antitone L) (hn : ∀ i, 0 ≤ L i) (hr : SelfAdj R)
    (hx : x ∈ layer R L 0) (hne : x ≠ 0) (hf : Full R (cyclic R x))
    (he : Antitone E) (m : ℤ) :
    rankJump L E m = (dim R (cyclic R x) E m : ℤ) := by
  have hc := coords_flag hl hn hr hx hne E
  rw [rankJump, equal_rank hr x hc, equal_rank hr x hc]
  by_cases hm : m < 0
  · rw [dim,layer_neg R E hm,bot_inf_eq,show (m+1).toNat = 0 by omega,
      show (m-1+1).toNat = 0 by omega]
    simp
  lift m to ℕ using le_of_not_gt hm
  rw [show ((m : ℤ)+1).toNat = m+1 by omega,show ((m : ℤ)-1+1).toNat = m by omega]
  have hh := (hf E he).jump (cyclic_stable R x) m
  omega

end Stretch.Cov
end

end

open OMA.S_mo_496091 Finset Matrix Module Stretch.Flag Stretch.Pieri
open scoped Classical
noncomputable section
namespace Stretch.Cov
variable {n k : ℕ}

def maskOf (s : Sub n k) (i : Fin n) : Fin 2 := if i ∈ s.val then 1 else 0

lemma mask_eq (s : Sub n k) : strip (maskOf s) = indicator s := by
  funext i
  simp only [strip,maskOf,indicator]
  split <;> rfl

lemma mask_sum (f : (Fin n → Fin 2) → ℤ) :
    (∑ a : Fin n → Fin 2, if (∑ i, strip a i) = (k : ℤ) then f a else 0) =
      ∑ s : Sub n k, f (maskOf s) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun s _ => maskOf s)
  · intro s _
    rw [mem_filter,mask_eq,ind_sum]
    exact ⟨mem_univ _,rfl⟩
  · intro s _ t _ he
    apply Subtype.ext
    ext i
    have hh := congrFun he i
    simp only [maskOf] at hh
    split_ifs at hh <;> simp_all
  · intro a ha
    let s := univ.filter (fun i => a i = 1)
    have he (i) : strip a i = if i ∈ s then 1 else 0 := by
      simp [strip,s]
      split <;> omega
    have hs : s.card = k := by
      have hh := (mem_filter.mp ha).2
      simp only [he] at hh
      simpa using hh
    refine ⟨⟨s,hs⟩,mem_univ _,?_⟩
    funext i
    simp [maskOf,s]
    split <;> omega
  · exact fun _ _ => rfl

variable [NeZero n]

lemma pieri_rank (B E : Fin n → ℤ) (hb : Antitone B) (he : Antitone E)
    (hn : ∀ i, 0 ≤ B i) (m : ℤ)
    (G : (Fin n → Fin 2) → Fin n → ℤ) (hg : ∀ a, Straight (E - strip a) (G a)) :
    (∑ s ∈ univ.filter (fun s : Sub n k => Antitone (B + indicator s)),
      rankJump (B + indicator s) E m) =
      ∑ s : Sub n k, rankJump B (G (maskOf s))
        (m + rowStat (G (maskOf s)) - rowStat (E - indicator s)) := by
  obtain ⟨ι,fi,de,R,w,x,ht,hr,hf,hx,hnx⟩ := exists_top hb hn
  have hs := cyclic_stable R x
  have hc := hf.sub (fun _ _ _ => Submodule.mem_top) hr hs le_top
  let T := tensor (wedge n k) R
  let W := lift (Sub n k) (cyclic R x)
  have hw : Stable T W := hs.lift _
  have ht' : SelfAdj T := wedge_adj.tensor hr
  have hf' : Full T W := wedge_full hs hc
  let t := univ.filter (fun s : Sub n k => Antitone (B + indicator s))
  have h1 : dim T W E m = ∑ s ∈ t, (rankJump (B + indicator s) E m).toNat := by
    refine decompose ht' (wedge_tri.tensor ht) hw hf' he m (fun s => B + indicator s)
      _ t (wedge_high hr hb hx hnx hc) ?_
    intro s h y hy hy' hyW
    have hn' (i) : 0 ≤ (B + indicator s) i := by
      have := hn i
      simp only [Pi.add_apply,indicator]
      split <;> omega
    have hcy := hf'.sub hw ht' (cyclic_stable T y) (cyclic_le hw hyW)
    rw [identify (mem_filter.mp h).2 hn' ht' hy hy' hcy he, Int.toNat_natCast]
  have h2 : (dim T W E m : ℤ) = ∑ s ∈ t, rankJump (B + indicator s) E m := by
    rw [h1,Nat.cast_sum]
    exact sum_congr rfl fun s _ => Int.toNat_of_nonneg (rankJump_nonneg _ _ _)
  rw [← h2]
  change (dim (tensor (wedge n k) R) (lift (Sub n k) (cyclic R x)) E m : ℤ) = _
  rw [wedge_rule hs hc he, Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  have hsort := hg (maskOf s)
  rw [mask_eq] at hsort
  rw [identify hb hn hr hx hnx hc (hsort.correct B m).1, dim, dim, layer_sort R hsort]

theorem rule (n : ℕ) [NeZero n] (_ : 4 ≤ n) : Rule n rankJump := by
  intro B E hb he hn _ k m hk _ _ _ _ _ G hg
  lift k to ℕ using hk.le
  have hs := pieri_rank (k := k) B E hb he hn m G hg
  simp only [ite_and]
  rw [mask_sum,mask_sum]
  simp only [mask_eq]
  rw [← sum_filter]
  exact hs

end Stretch.Cov
end

theorem OMA.P45proj_mo_496091.mainProof : type_of% @OMA.S_mo_496091.main :=
  Stretch.Flag.sufficient_rule Stretch.Cov.rule

theorem OMA.solution : OMA.R_mo_496091_R1.H2 := fun n hn => OMA.P45proj_mo_496091.mainProof n (by omega)
