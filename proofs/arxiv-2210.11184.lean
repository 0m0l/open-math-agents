import OMAStatements.S_arxiv_2210_11184
/- References:
I. Yu. Mogilnykh and K. V. Vorobev, On completely regular codes with minimum eigenvalue in geometric graphs, 2023, Theorem 8(3), https://arxiv.org/abs/2210.11184
LDJAI, disproof outline for the remaining Johnson graph case, 2026, https://lefttosolve.com/p/arxiv-2210.11184/agent.txt
-/

/-! Incidence operators on subsets, with the counting identity for their commutator. -/

namespace JohnsonIncidence

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def up (f : Finset α → ℚ) (s : Finset α) : ℚ :=
  ∑ i ∈ s, f (s.erase i)

def down (f : Finset α → ℚ) (s : Finset α) : ℚ :=
  ∑ j ∈ univ \ s, f (insert j s)

lemma expand_up_down (f : Finset α → ℚ) (s : Finset α) :
    up (down f) s =
      (s.card : ℚ) * f s +
      ∑ i ∈ s, ∑ j ∈ univ \ s, f (insert j (s.erase i)) := by
  unfold up down
  have hc : (∑ _i ∈ s, f s) = (s.card : ℚ) * f s := by simp [nsmul_eq_mul]
  rw [← hc, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hsets : univ \ s.erase i = insert i (univ \ s) := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_erase, mem_insert]
    by_cases hx : x = i
    · simp [hx]
    · simp [hx]
  rw [hsets, sum_insert (by simp [hi]), insert_erase hi]

lemma expand_down_up (f : Finset α → ℚ) (s : Finset α) :
    down (up f) s =
      ((Fintype.card α : ℚ) - s.card) * f s +
      ∑ i ∈ s, ∑ j ∈ univ \ s, f (insert j (s.erase i)) := by
  unfold down up
  rw [sum_comm]
  have hcard : ((univ \ s).card : ℚ) = (Fintype.card α : ℚ) - s.card := by
    rw [card_sdiff_of_subset (subset_univ s), card_univ, Nat.cast_sub (card_le_univ s)]
  have hc : (∑ _j ∈ univ \ s, f s) = ((univ \ s).card : ℚ) * f s := by
    simp [nsmul_eq_mul]
  rw [← hcard, ← hc, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hjs : j ∉ s := (mem_sdiff.mp hj).2
  rw [sum_insert hjs, erase_insert hjs]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hij : i ≠ j := fun h => hjs (h ▸ hi)
  congr 1
  ext x
  simp only [mem_erase, mem_insert]
  aesop

lemma commutator (f : Finset α → ℚ) (s : Finset α) :
    down (up f) s = up (down f) s + ((Fintype.card α : ℚ) - 2*s.card) * f s := by
  rw [expand_down_up, expand_up_down]
  ring


def rank (k : ℕ) : Finset (Finset α) := (univ : Finset α).powersetCard k

@[simp] lemma mem_rank {k : ℕ} {s : Finset α} : s ∈ rank k ↔ s.card = k := by
  simp [rank]

lemma up_eq_sum (f : Finset α → ℚ) {k : ℕ} {s : Finset α} (hs : s.card = k+1) :
    up f s = ∑ t ∈ (rank k).filter (· ⊆ s), f t := by
  unfold up
  apply sum_bij (fun i _ => s.erase i)
  · intro i hi
    simp [card_erase_of_mem hi, hs, erase_subset]
  · intro i hi j hj h
    by_contra hne
    have hm : i ∈ s.erase j := mem_erase.mpr ⟨hne, hi⟩
    rw [← h] at hm
    exact (notMem_erase i s) hm
  · intro t ht
    obtain ⟨ht, hts⟩ := mem_filter.mp ht
    have hcard : (s \ t).card = 1 := by
      rw [card_sdiff_of_subset hts, hs, mem_rank.mp ht]
      omega
    obtain ⟨i, hi⟩ := card_eq_one.mp hcard
    have hmi : i ∈ s \ t := by simp [hi]
    refine ⟨i, (mem_sdiff.mp hmi).1, ?_⟩
    ext j
    simp only [mem_erase]
    have hnot : i ∉ t := (mem_sdiff.mp hmi).2
    constructor
    · rintro ⟨hji, hjs⟩
      by_contra hjt
      have hj : j ∈ s \ t := mem_sdiff.mpr ⟨hjs, hjt⟩
      exact hji (by simpa [hi] using hj)
    · intro hj
      exact ⟨fun h => hnot (h ▸ hj), hts hj⟩
  · intro i hi
    rfl

lemma down_eq_sum (f : Finset α → ℚ) {k : ℕ} {s : Finset α} (hs : s.card = k) :
    down f s = ∑ t ∈ (rank (k+1)).filter (s ⊆ ·), f t := by
  unfold down
  apply sum_bij (fun i _ => insert i s)
  · intro i hi
    simp [card_insert_of_notMem (mem_sdiff.mp hi).2, hs, subset_insert]
  · intro i hi j hj h
    have hmi : i ∈ insert j s := h ▸ mem_insert_self i s
    exact (mem_insert.mp hmi).resolve_right (mem_sdiff.mp hi).2
  · intro t ht
    obtain ⟨ht, hst⟩ := mem_filter.mp ht
    have hcard : (t \ s).card = 1 := by
      rw [card_sdiff_of_subset hst, hs, mem_rank.mp ht]
      omega
    obtain ⟨i, hi⟩ := card_eq_one.mp hcard
    have hmi : i ∈ t \ s := by simp [hi]
    refine ⟨i, by simp [(mem_sdiff.mp hmi).2], ?_⟩
    ext j
    simp only [mem_insert]
    constructor
    · rintro (rfl | hj)
      · exact (mem_sdiff.mp hmi).1
      · exact hst hj
    · intro hj
      by_cases hjs : j ∈ s
      · exact Or.inr hjs
      · exact Or.inl (by simpa [hi] using (mem_sdiff.mpr ⟨hj, hjs⟩ : j ∈ t \ s))
  · intro i hi
    rfl

def dot (k : ℕ) (f g : Finset α → ℚ) : ℚ :=
  ∑ s ∈ rank k, f s * g s

lemma adjoint (k : ℕ) (f g : Finset α → ℚ) :
    dot (k+1) (up f) g = dot k f (down g) := by
  classical
  unfold dot
  calc
    _ = ∑ s ∈ rank (k+1), ∑ t ∈ rank k, if t ⊆ s then f t * g s else 0 := by
      apply sum_congr rfl
      intro s hs
      rw [up_eq_sum f (mem_rank.mp hs), sum_mul, sum_filter]
    _ = ∑ t ∈ rank k, ∑ s ∈ rank (k+1), if t ⊆ s then f t * g s else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t ht
      rw [down_eq_sum g (mem_rank.mp ht), mul_sum, sum_filter]


lemma up_congr {f g : Finset α → ℚ} {s : Finset α} {k : ℕ}
    (hs : s.card = k+1) (h : ∀ t, t.card = k → f t = g t) :
    up f s = up g s := by
  rw [up_eq_sum _ hs, up_eq_sum _ hs]
  exact sum_congr rfl fun t ht => h t (mem_rank.mp (mem_filter.mp ht).1)

lemma down_congr {f g : Finset α → ℚ} {s : Finset α} {k : ℕ}
    (hs : s.card = k) (h : ∀ t, t.card = k+1 → f t = g t) :
    down f s = down g s := by
  rw [down_eq_sum _ hs, down_eq_sum _ hs]
  exact sum_congr rfl fun t ht => h t (mem_rank.mp (mem_filter.mp ht).1)

lemma up_add (f g : Finset α → ℚ) (s : Finset α) :
    up (fun t => f t + g t) s = up f s + up g s := by simp [up, sum_add_distrib]

lemma down_add (f g : Finset α → ℚ) (s : Finset α) :
    down (fun t => f t + g t) s = down f s + down g s := by simp [down, sum_add_distrib]

lemma up_mul (f : Finset α → ℚ) (c : ℚ) (s : Finset α) :
    up (fun t => c * f t) s = c * up f s := by simp [up, mul_sum]

lemma down_mul (f : Finset α → ℚ) (c : ℚ) (s : Finset α) :
    down (fun t => c * f t) s = c * down f s := by unfold down; rw [mul_sum]

lemma down_norm_ge (k : ℕ) (g : Finset α → ℚ)
    (ha : 0 ≤ (Fintype.card α : ℚ) - 2*(k+1 : ℕ)) :
    ((Fintype.card α : ℚ) - 2*(k+1 : ℕ)) * dot (k+2) (up g) (up g) ≤
      dot (k+1) (down (up g)) (down (up g)) := by
  let a : ℚ := (Fintype.card α : ℚ) - 2*(k+1 : ℕ)
  let q := up (down g)
  have h_a : 0 ≤ a := ha
  change a * dot (k+2) (up g) (up g) ≤ dot (k+1) (down (up g)) (down (up g))
  rw [show k+2 = (k+1)+1 by omega, adjoint]
  apply sub_nonneg.mp
  have h : dot (k+1) (down (up g)) (down (up g)) -
      a * dot (k+1) g (down (up g)) =
      dot (k+1) q q + a * dot k (down g) (down g) := by
    have hq : dot (k+1) g q = dot k (down g) (down g) := by
      rw [← adjoint]
      apply sum_congr rfl
      intro s hs
      change g s * q s = q s * g s
      ring
    rw [← hq]
    unfold dot
    rw [mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    have hc : down (up g) s = q s + a * g s := by
      rw [commutator, mem_rank.mp hs]
    rw [hc]
    ring
  rw [h]
  exact add_nonneg
    (sum_nonneg fun _ _ => mul_self_nonneg _)
    (mul_nonneg h_a (sum_nonneg fun _ _ => mul_self_nonneg _))

end JohnsonIncidence

/-! Iterated incidence operators and their adjoints on fixed subset sizes. -/

namespace JohnsonIncidence

open Finset
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

def incidence (f : Finset α → ℚ) := up (down f)

def iterDown : ℕ → (Finset α → ℚ) → (Finset α → ℚ)
  | 0, f => f
  | k+1, f => down (iterDown k f)

lemma iterDown_congr {f g : Finset α → ℚ} (j k : ℕ) {s : Finset α} (hs : s.card = k)
    (h : ∀ t, t.card = k+j → f t = g t) :
    iterDown j f s = iterDown j g s := by
  induction j generalizing k s with
  | zero =>
    exact h s (by simpa using hs)
  | succ j ih =>
    apply down_congr hs
    intro t ht
    apply ih (k+1) ht
    intro a ha
    apply h a
    omega

lemma iterDown_const_mul (j : ℕ) (c : ℚ) (f : Finset α → ℚ) (s : Finset α) :
    iterDown j (fun t => c*f t) s = c * iterDown j f s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    simp only [iterDown]
    rw [← down_mul]
    apply down_congr rfl
    intro t ht
    exact ih t

lemma iterDown_incidence (j k : ℕ) (f : Finset α → ℚ) (s : Finset α) (hs : s.card = k) :
    iterDown j (incidence f) s =
      incidence (iterDown j f) s +
        (j : ℚ) * ((Fintype.card α : ℚ) - 2*(k : ℚ) - (j : ℚ)+1) * iterDown j f s := by
  induction j generalizing k s with
  | zero => simp [iterDown]
  | succ j ih =>
    simp only [iterDown]
    calc
      _ = down (fun t => incidence (iterDown j f) t +
            (j : ℚ) * ((Fintype.card α : ℚ) - 2*((k+1 : ℕ) : ℚ) - (j : ℚ)+1) *
              iterDown j f t) s := by
        exact down_congr hs fun t ht => ih (k+1) t ht
      _ = _ := by
        rw [down_add, down_mul]
        unfold incidence
        rw [commutator (down (iterDown j f)), hs]
        push_cast
        ring

lemma incidence_at_singleton (f : Finset α → ℚ) (i : α) :
    incidence f {i} = down f ∅ := by
  unfold incidence up
  simp

lemma incidence_zero_down_zero (f : Finset α → ℚ) (k : ℕ)
    (h : ∀ s, s.card = k+1 → incidence f s = 0) :
    ∀ s, s.card = k → down f s = 0 := by
  have h0 : dot (k+1) (incidence f) f = 0 := by
    unfold dot
    exact sum_eq_zero fun s hs => by rw [h s (mem_rank.mp hs), zero_mul]
  change dot (k+1) (up (down f)) f = 0 at h0
  rw [adjoint] at h0
  intro s hs
  have hd : down f s * down f s = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun t _ => mul_self_nonneg (down f t))).mp h0 s (mem_rank.mpr hs)
  exact (mul_self_eq_zero.mp hd)

end JohnsonIncidence

namespace JohnsonIncidence

open Finset
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

def iterUp : ℕ → (Finset α → ℚ) → (Finset α → ℚ)
  | 0, f => f
  | j+1, f => iterUp j (up f)

lemma iterUp_succ (j : ℕ) (f : Finset α → ℚ) :
    iterUp (j+1) f = up (iterUp j f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    change iterUp (j+1) (up f) = up (iterUp j (up f))
    exact ih (up f)

lemma iter_adjoint (j k : ℕ) (f g : Finset α → ℚ) :
    dot (k+j) (iterUp j f) g = dot k f (iterDown j g) := by
  induction j generalizing k f with
  | zero => rfl
  | succ j ih =>
    rw [show k+(j+1) = (k+1)+j by omega]
    change dot (k+1+j) (iterUp j (up f)) g = dot k f (down (iterDown j g))
    rw [ih (k+1), adjoint]

def delta (s t : Finset α) : ℚ := if s = t then 1 else 0

lemma up_delta (s t : Finset α) (j : ℕ) (h : t.card = s.card+j) :
    iterUp j (delta s) t = if s ⊆ t then (j.factorial : ℚ) else 0 := by
  induction j generalizing t with
  | zero =>
    have he : s ⊆ t ↔ s = t := by
      refine ⟨fun hst => eq_of_subset_of_card_le hst (by omega), fun h => h ▸ Subset.rfl⟩
    simp [iterUp, delta, he]
  | succ j ih =>
    rw [iterUp_succ]
    unfold up
    have hsum : (∑ i ∈ t, iterUp j (delta s) (t.erase i)) =
        ∑ i ∈ t, if s ⊆ t.erase i then (j.factorial : ℚ) else 0 := by
      apply sum_congr rfl
      intro i hi
      apply ih
      rw [card_erase_of_mem hi]
      omega
    rw [hsum]
    by_cases hst : s ⊆ t
    · have ht (i : α) : s ⊆ t.erase i ↔ i ∉ s := by
        refine ⟨fun hs hi => (notMem_erase i t) (hs hi), fun hi x hx => ?_⟩
        exact mem_erase.mpr ⟨fun h => hi (h ▸ hx), hst hx⟩
      simp only [ht, if_pos hst, ← sum_filter, filter_notMem_eq_sdiff, sum_const,
        card_sdiff_of_subset hst, nsmul_eq_mul, Nat.factorial_succ]
      rw [show t.card - s.card = j+1 by omega]
      push_cast
      ring
    · have ht (i : α) : ¬ s ⊆ t.erase i := fun hs => hst (hs.trans (erase_subset i t))
      simp [ht, hst]

lemma iterDown_eq_sum (f : Finset α → ℚ) (s : Finset α) (j : ℕ) :
    iterDown j f s = (j.factorial : ℚ) *
      ∑ t ∈ (rank (s.card+j)).filter (s ⊆ ·), f t := by
  classical
  have hd (g : Finset α → ℚ) : dot s.card (delta s) g = g s := by
    unfold dot
    simp only [delta, ite_mul, one_mul, zero_mul, sum_ite_eq, if_pos (mem_rank.mpr rfl)]
  rw [← hd (iterDown j f), ← iter_adjoint]
  unfold dot
  rw [mul_sum, sum_filter]
  apply sum_congr rfl
  intro t ht
  rw [up_delta s t j (mem_rank.mp ht)]
  by_cases h : s ⊆ t <;> simp [h]

end JohnsonIncidence

/-! The Johnson adjacency operator and its action on functions constant on layers. -/

namespace JohnsonGraph

open Finset JohnsonIncidence
open OMA.S_arxiv_2210_11184
open scoped BigOperators Matrix

variable {n : ℕ}

noncomputable def extend (f : Vertex n → ℚ) (s : Finset (Fin n)) : ℚ :=
  if hs : s.card = 4 then f ⟨s, hs⟩ else 0

lemma extend_at (f : Vertex n → ℚ) (s : Vertex n) :
    extend f s.val = f s := by
  cases s with
  | mk s hs => simp [extend, hs]

noncomputable def neighbors (s : Vertex n) : Finset (Vertex n) := by
  classical
  exact univ.filter fun t => johnsonDist s t = 1

lemma inter_card_of_neighbor (s t : Vertex n) (h : johnsonDist s t = 1) :
    (s.val ∩ t.val).card = 3 := by
  unfold johnsonDist at h
  omega

lemma card_diff_of_neighbor (s t : Vertex n) (h : johnsonDist s t = 1) :
    (s.val \ t.val).card = 1 := by
  have hc := inter_card_of_neighbor s t h
  have hset : s.val \ (s.val ∩ t.val) = s.val \ t.val := by ext j; simp
  rw [← hset, card_sdiff_of_subset inter_subset_left, s.property, hc]

lemma dist_comm (s t : Vertex n) : johnsonDist s t = johnsonDist t s := by
  simp [johnsonDist, inter_comm]

def exchange (s : Vertex n) (i j : Fin n) (hi : i ∈ s.val) (hj : j ∉ s.val) :
    Vertex n :=
  ⟨insert j (s.val.erase i), by
    rw [card_insert_of_notMem (fun hx => hj (erase_subset i s.val hx)),
      card_erase_of_mem hi, s.property]⟩

lemma inter_exchange (s : Vertex n) (i j : Fin n) (hi : i ∈ s.val) (hj : j ∉ s.val) :
    s.val ∩ (exchange s i j hi hj).val = s.val.erase i := by
  ext p
  change p ∈ s.val ∩ insert j (s.val.erase i) ↔ p ∈ s.val.erase i
  simp only [mem_inter, mem_insert]
  constructor
  · rintro ⟨hs, rfl | he⟩
    · exact (hj hs).elim
    · exact he
  · exact fun h => ⟨erase_subset i s.val h, Or.inr h⟩

lemma exchange_adj (s : Vertex n) (i j : Fin n) (hi : i ∈ s.val) (hj : j ∉ s.val) :
    johnsonDist s (exchange s i j hi hj) = 1 := by
  rw [johnsonDist, inter_exchange, card_erase_of_mem hi, s.property]

lemma exchange_inj (s : Vertex n) {i j i' j' : Fin n}
    (hi : i ∈ s.val) (hj : j ∉ s.val) (hi' : i' ∈ s.val) (hj' : j' ∉ s.val)
    (h : exchange s i j hi hj = exchange s i' j' hi' hj') :
    (i,j) = (i',j') := by
  have he : s.val.erase i = s.val.erase i' := by
    rw [← inter_exchange s i j hi hj, ← inter_exchange s i' j' hi' hj', h]
  have h₁ : i = i' := by
    by_contra hne
    have hm : i ∈ s.val.erase i' := mem_erase.mpr ⟨hne, hi⟩
    rw [← he] at hm
    exact (notMem_erase i s.val) hm
  have h₂ : j = j' := by
    have hm : j ∈ (exchange s i j hi hj).val := mem_insert_self _ _
    rw [h] at hm
    change j ∈ insert j' (s.val.erase i') at hm
    exact (mem_insert.mp hm).resolve_right (fun hx => hj (erase_subset i' s.val hx))
  exact Prod.ext h₁ h₂

lemma exchange_surj (s t : Vertex n) (h : johnsonDist s t = 1) :
    ∃ (i j : Fin n) (hi : i ∈ s.val) (hj : j ∉ s.val), exchange s i j hi hj = t := by
  have hr : johnsonDist t s = 1 := dist_comm t s ▸ h
  obtain ⟨i, hi⟩ := card_eq_one.mp (card_diff_of_neighbor s t h)
  obtain ⟨j, hj⟩ := card_eq_one.mp (card_diff_of_neighbor t s hr)
  have his : i ∈ s.val \ t.val := by simp [hi]
  have hjt : j ∈ t.val \ s.val := by simp [hj]
  refine ⟨i, j, (mem_sdiff.mp his).1, (mem_sdiff.mp hjt).2, Subtype.ext ?_⟩
  change insert j (s.val.erase i) = t.val
  ext p
  simp only [mem_insert, mem_erase]
  constructor
  · rintro (rfl | ⟨hp, hs⟩)
    · exact (mem_sdiff.mp hjt).1
    · by_contra hpt
      exact hp (by simpa [hi] using (mem_sdiff.mpr ⟨hs, hpt⟩ : p ∈ s.val \ t.val))
  · intro hpt
    by_cases hps : p ∈ s.val
    · exact Or.inr ⟨fun h => (mem_sdiff.mp his).2 (h ▸ hpt), hps⟩
    · exact Or.inl (by simpa [hj] using (mem_sdiff.mpr ⟨hpt, hps⟩ : p ∈ t.val \ s.val))

lemma exchange_sum (f : Finset (Fin n) → ℚ) (s : Vertex n) :
    (∑ i ∈ s.val, ∑ j ∈ univ \ s.val, f (insert j (s.val.erase i))) =
      ∑ t ∈ neighbors s, f t.val := by
  classical
  unfold Vertex at s
  rw [← sum_product (f := fun p : Fin n × Fin n => f (insert p.2 (s.val.erase p.1)))]
  apply sum_bij (fun p hp => exchange s p.1 p.2 (mem_product.mp hp).1
    (mem_sdiff.mp (mem_product.mp hp).2).2)
  · intro p hp
    simp only [neighbors, mem_filter, mem_univ, true_and]
    exact exchange_adj ..
  · intro p hp q hq h
    apply exchange_inj <;> assumption
  · intro t ht
    have h : johnsonDist s t = 1 := by simpa [neighbors] using ht
    obtain ⟨i,j,hi,hj,he⟩ := exchange_surj s t h
    exact ⟨(i,j), by simp [hi,hj], he⟩
  · intro p hp
    rfl

lemma adjacency_as_incidence (f : Vertex n → ℚ) (s : Vertex n) :
    up (down (extend f)) s.val = 4 * f s + ∑ t ∈ neighbors s, f t := by
  rw [expand_up_down, s.property, extend_at, exchange_sum]
  simp only [extend_at, Nat.cast_ofNat]

noncomputable def shifted (M : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℚ := M.map (Int.castRingHom ℚ) + Matrix.scalar (Fin 3) 4

lemma quotient_sum {layer : Vertex n → Fin 3} {M}
    (hM : HasQuotient layer M) (z : Fin 3 → ℚ) (s : Vertex n) :
    ∑ t ∈ neighbors s, z (layer t) = ((M.map (Int.castRingHom ℚ)) *ᵥ z) (layer s) := by
  classical
  calc
    _ = ∑ t ∈ neighbors s, ∑ j : Fin 3, if layer t = j then z j else 0 := by
      apply sum_congr rfl
      intro t ht
      simp
    _ = _ := by
      rw [sum_comm]
      unfold Matrix.mulVec dotProduct
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 1
      have h := (hM s j).symm
      simpa [neighbors, filter_filter, and_comm] using congrArg (fun x : ℤ => (x : ℚ)) h

lemma incidence_quotient {layer : Vertex n → Fin 3} {M}
    (hM : HasQuotient layer M) (z : Fin 3 → ℚ) (s : Finset (Fin n)) (hs : s.card = 4) :
    up (down (extend (fun x => z (layer x)))) s =
      extend (fun x => (shifted M *ᵥ z) (layer x)) s := by
  let x : Vertex n := ⟨s,hs⟩
  change _ = extend (fun x => (shifted M *ᵥ z) (layer x)) x.val
  rw [extend_at]
  have hx := adjacency_as_incidence (fun x => z (layer x)) x
  rw [quotient_sum hM] at hx
  rw [hx]
  simp [shifted, Matrix.add_mulVec, add_comm, smul_eq_mul]

end JohnsonGraph

/-! The quotient eigenvalues force equal point sums for every function constant on layers. -/

namespace JohnsonGraph

open Finset JohnsonIncidence
open OMA.S_arxiv_2210_11184
open scoped BigOperators Matrix

variable {n : ℕ}

lemma shift_det {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hp : M.charpoly =
      (Polynomial.X - Polynomial.C (theta n 0)) *
      (Polynomial.X - Polynomial.C (theta n 2)) *
      (Polynomial.X - Polynomial.C (theta n 3))) (t : ℚ) :
    (Matrix.scalar (Fin 3) t - shifted M).det =
      (t - (4*(n : ℚ)-12)) * (t - (2*(n : ℚ)-10)) * (t - ((n : ℚ)-6)) := by
  have hmat : Matrix.scalar (Fin 3) t - shifted M =
      Matrix.scalar (Fin 3) (t-4) - M.map (Int.castRingHom ℚ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [shifted, Matrix.scalar_apply, Matrix.one_apply]
      ring
    · simp [shifted, Matrix.scalar_apply, Matrix.one_apply, h]
  rw [hmat, ← Matrix.eval_charpoly, Matrix.charpoly_map, hp]
  simp [theta]
  ring

lemma matrix_onto (Q : Matrix (Fin 3) (Fin 3) ℚ) (h : Q.det ≠ 0) (z : Fin 3 → ℚ) :
    ∃ v, Q *ᵥ v = z := by
  obtain ⟨u, rfl⟩ := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr h)
  refine ⟨(↑u⁻¹ : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ z, ?_⟩
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

lemma equal_point_sums (hn : 8 ≤ n) {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hp : M.charpoly =
      (Polynomial.X - Polynomial.C (theta n 0)) *
      (Polynomial.X - Polynomial.C (theta n 2)) *
      (Polynomial.X - Polynomial.C (theta n 3)))
    {layer : Vertex n → Fin 3} (hM : HasQuotient layer M)
    (z : Fin 3 → ℚ) (i j : Fin n) :
    iterDown 3 (extend (fun x => z (layer x))) {i} =
      iterDown 3 (extend (fun x => z (layer x))) {j} := by
  let a : ℚ := 3*(n : ℚ)-12
  have hn' : (8 : ℚ) ≤ n := by exact_mod_cast hn
  have hdet : (Matrix.scalar (Fin 3) a - shifted M).det ≠ 0 := by
    rw [shift_det hp]
    change (3*(n : ℚ)-12-(4*(n : ℚ)-12)) *
        (3*(n : ℚ)-12-(2*(n : ℚ)-10)) * (3*(n : ℚ)-12-((n : ℚ)-6)) ≠ 0
    exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  obtain ⟨v,hv⟩ := matrix_onto _ hdet z
  let F := extend (fun x => v (layer x))
  have hF (s : Finset (Fin n)) (hs : s.card = 4) :
      extend (fun x => z (layer x)) s =
        a * F s - incidence F s := by
    rw [incidence, incidence_quotient hM v s hs]
    simp only [extend, hs, dite_true, F]
    rw [← hv, Matrix.sub_mulVec]
    simp [Matrix.scalar_apply]
  have hFunc (p : Fin n) :
      iterDown 3 (extend (fun x => z (layer x))) {p} = - down (iterDown 3 F) ∅ := by
    have hs : ({p} : Finset (Fin n)).card = 1 := card_singleton p
    rw [iterDown_congr 3 1 hs (g := fun s => a * F s - incidence F s) (by simpa using hF)]
    have hsub : iterDown 3 (fun s => a * F s - incidence F s) {p} =
        a * iterDown 3 F {p} - iterDown 3 (incidence F) {p} := by
      simp only [iterDown, down, sum_sub_distrib, ← mul_sum]
    rw [hsub, iterDown_incidence 3 1 F {p} hs]
    simp [incidence_at_singleton, Fintype.card_fin, a]
    ring
  rw [hFunc i, hFunc j]

end JohnsonGraph

/-! Fourth-moment sums for pair weights, classified by equalities among their indices. -/

namespace JohnsonQuartic

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def distinct3 (i j k : α) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k
def distinct4 (i j k l : α) : Prop := distinct3 i j k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l

instance (i j k : α) : Decidable (distinct3 i j k) := by unfold distinct3; infer_instance
instance (i j k l : α) : Decidable (distinct4 i j k l) := by unfold distinct4; infer_instance

def ordered3 (f : α → α → α → ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ k, if distinct3 i j k then f i j k else 0

def ordered4 (f : α → α → α → α → ℚ) : ℚ :=
  ∑ i, ∑ j, ∑ k, ∑ l, if distinct4 i j k l then f i j k l else 0

def rowEnergy (w : α → α → ℚ) (i : α) : ℚ := ∑ j, w i j ^ 2
def rowGram (w : α → α → ℚ) (i j : α) : ℚ := ∑ k, w i k * w j k

lemma star_weight (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (i j k : α) :
    (if distinct3 i j k then w i j ^ 2 * w i k ^ 2 else 0) =
      w i j ^ 2 * w i k ^ 2 - (if j = k then w i j ^ 4 else 0) := by
  by_cases h : j = k
  · subst k
    simp [distinct3]
    ring
  by_cases h' : i = j
  · subst j
    simp [distinct3, h0, h]
  by_cases h'' : i = k
  · subst k
    simp [distinct3, h0, h]
  simp [distinct3, h, h', h'']

lemma star_sum (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) :
    ordered3 (fun i j k => w i j ^ 2 * w i k ^ 2) =
      (∑ i, rowEnergy w i ^ 2) - ∑ i, ∑ j, w i j ^ 4 := by
  simp only [ordered3, star_weight w h0, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [rowEnergy, pow_two, sum_mul, mul_sum]
  exact sum_comm

lemma triangle_sum (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) :
    ordered3 (fun i j k => w i j ^ 2 * (w i k * w j k)) =
      ∑ i, ∑ j, w i j ^ 2 * rowGram w i j := by
  simp only [ordered3, rowGram, mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  by_cases h : distinct3 i j k
  · simp [h]
  · rw [if_neg h]
    simp only [distinct3, not_and_or, not_not] at h
    rcases h with rfl | rfl | rfl <;> simp [h0]

lemma disjoint_weight (w : α → α → ℚ) (h0 : ∀ i, w i i = 0)
    (hs : ∀ i j, w i j = w j i) (i j k l : α) :
    (if distinct4 i j k l then w i j ^ 2 * w k l ^ 2 else 0) =
      w i j ^ 2 * w k l ^ 2 -
      (if i = k then w i j ^ 2 * w i l ^ 2 else 0) -
      (if j = k then w i j ^ 2 * w j l ^ 2 else 0) -
      (if i = l then w i j ^ 2 * w k i ^ 2 else 0) -
      (if j = l then w i j ^ 2 * w k j ^ 2 else 0) +
      (if i = k ∧ j = l then w i j ^ 4 else 0) +
      (if j = k ∧ i = l then w i j ^ 4 else 0) := by
  by_cases hij : i = j
  · subst j
    simp [distinct4, distinct3, h0]
  by_cases hkl : k = l
  · subst l
    by_cases hik : i = k
    · subst k
      simp [distinct4, distinct3, h0, hij, Ne.symm hij]
    · by_cases hjk : j = k
      · subst k
        simp [distinct4, distinct3, h0, hij]
      · simp [distinct4, distinct3, h0, hik, hjk]
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      simp [distinct4, distinct3, hij, Ne.symm hij]
      ring
    · simp [distinct4, distinct3, hij, Ne.symm hij, hkl, hjl]
  by_cases hjk : j = k
  · subst k
    by_cases hil : i = l
    · subst l
      simp [distinct4, distinct3, hij, Ne.symm hij, ← hs i j]
      ring
    · simp [distinct4, distinct3, hij, hkl, hil]
  by_cases hil : i = l
  · subst l
    simp [distinct4, distinct3, hij, Ne.symm hij, hik, hjk]
  by_cases hjl : j = l
  · subst l
    simp [distinct4, distinct3, hij, hik, hjk]
  simp [distinct4, distinct3, hij, hik, hjk, hil, hjl, hkl]

lemma cycle_weight (w : α → α → ℚ) (h0 : ∀ i, w i i = 0)
    (hs : ∀ i j, w i j = w j i) (i j k l : α) :
    (if distinct4 i j k l then w i j * w k l * w i k * w j l else 0) =
      w i j * w k l * w i k * w j l -
      (if i = l then w i j ^ 2 * w i k ^ 2 else 0) -
      (if j = k then w i j ^ 2 * w j l ^ 2 else 0) +
      (if i = l ∧ j = k then w i j ^ 4 else 0) := by
  by_cases hil : i = l
  · subst l
    by_cases hjk : j = k
    · subst k
      simp [distinct4, distinct3, ← hs i j]
      ring
    · simp [distinct4, distinct3, hjk, ← hs i j, ← hs i k]
      ring
  by_cases hjk : j = k
  · subst k
    simp [distinct4, distinct3, hil]
    ring
  by_cases hij : i = j
  · subst j
    simp [distinct4, distinct3, h0, hil, hjk]
  by_cases hik : i = k
  · subst k
    simp [distinct4, distinct3, h0, hil, hjk, hij]
  by_cases hjl : j = l
  · subst l
    simp [distinct4, distinct3, h0, hjk, hij]
  by_cases hkl : k = l
  · subst l
    simp [distinct4, distinct3, h0, hil, hjk]
  simp [distinct4, distinct3, h0, hil, hjk, hij, hik, hjl, hkl]


lemma sum_doubled_filter (i : α) (f : α → α → ℚ) :
    (∑ k, ∑ l, if i = k then f k l else 0) = ∑ l, f i l := by
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]

lemma sum_two_equalities (i j : α) (f : α → α → ℚ) :
    (∑ k, ∑ l, if i = k ∧ j = l then f k l else 0) = f i j := by
  calc
    _ = ∑ k, ∑ l, if i = k then (if j = l then f k l else 0) else 0 := by
      simp only [ite_and]
    _ = f i j := by
      rw [sum_doubled_filter]
      simp only [sum_ite_eq, mem_univ, if_true]

lemma disjoint_sum (w : α → α → ℚ) (h0 : ∀ i, w i i = 0)
    (hs : ∀ i j, w i j = w j i) :
    ordered4 (fun i j k l => w i j ^ 2 * w k l ^ 2) =
      (∑ i, rowEnergy w i) ^ 2 - 4 * (∑ i, rowEnergy w i ^ 2) +
        2 * (∑ i, ∑ j, w i j ^ 4) := by
  let R := rowEnergy w
  let a : ℚ := ∑ i, R i ^ 2
  have h₀ : (∑ i, ∑ j, ∑ k, ∑ l, w i j ^ 2 * w k l ^ 2) = (∑ i, R i)^2 := by
    calc
      _ = ∑ i, ∑ j, w i j ^ 2 * (∑ k, ∑ l, w k l ^ 2) := by
        simp only [mul_sum]
      _ = _ := by simp only [R, rowEnergy, pow_two, sum_mul]
  have same (i : α) : (∑ j, ∑ l, w i j ^ 2 * w i l ^ 2) = R i ^ 2 := by
    simp only [R, rowEnergy, pow_two, mul_sum, sum_mul]
    exact sum_comm
  have h₁ : (∑ i, ∑ j, ∑ k, ∑ l, if i = k then w i j ^ 2*w i l ^ 2 else 0) = a := by
    simp only [sum_doubled_filter, same, a]
  have h₂ : (∑ i, ∑ j, ∑ k, ∑ l, if j = k then w i j ^ 2*w j l ^ 2 else 0) = a := by
    simp only [sum_doubled_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← same]
    apply sum_congr rfl
    intro i hi
    rw [hs i j]
  have h₃ : (∑ i, ∑ j, ∑ k, ∑ l, if i = l then w i j ^ 2*w k i ^ 2 else 0) = a := by
    simp only [sum_ite_eq, mem_univ, if_true]
    apply sum_congr rfl
    intro i hi
    rw [← same]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    rw [hs k i]
  have h₄ : (∑ i, ∑ j, ∑ k, ∑ l, if j = l then w i j ^ 2*w k j ^ 2 else 0) = a := by
    simp only [sum_ite_eq, mem_univ, if_true]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← same]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro k hk
    rw [hs k j, hs i j]
  simp only [ordered4, disjoint_weight w h0 hs, sum_sub_distrib, sum_add_distrib,
    h₀, h₁, h₂, h₃, h₄, sum_two_equalities]
  ring

lemma cycle_sum (w : α → α → ℚ) (h0 : ∀ i, w i i = 0)
    (hs : ∀ i j, w i j = w j i) :
    ordered4 (fun i j k l => w i j * w k l * w i k * w j l) =
      (∑ i, ∑ j, rowGram w i j ^ 2) - 2 * (∑ i, rowEnergy w i ^ 2) +
        (∑ i, ∑ j, w i j ^ 4) := by
  let R := rowEnergy w
  let P := rowGram w
  let a : ℚ := ∑ i, R i ^ 2
  have h₀ : (∑ i, ∑ j, ∑ k, ∑ l, w i j * w k l * w i k * w j l) =
      ∑ i, ∑ l, P i l ^ 2 := by
    apply sum_congr rfl
    intro i hi
    simp only [P, rowGram, pow_two, mul_sum, sum_mul]
    calc
      _ = ∑ j, ∑ l, ∑ k, w i j * w k l * w i k * w j l := by
        apply sum_congr rfl
        intro j hj
        exact sum_comm
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro l hl
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro k hk
        rw [hs k l, hs j l]
        ring
  have same (i : α) : (∑ j, ∑ k, w i j ^ 2 * w i k ^ 2) = R i ^ 2 := by
    simp only [R, rowEnergy, pow_two, mul_sum, sum_mul]
    exact sum_comm
  have h₁ : (∑ i, ∑ j, ∑ k, ∑ l, if i = l then w i j ^ 2*w i k ^ 2 else 0) = a := by
    simp only [sum_ite_eq, mem_univ, if_true, same, a]
  have h₂ : (∑ i, ∑ j, ∑ k, ∑ l, if j = k then w i j ^ 2*w j l ^ 2 else 0) = a := by
    simp only [sum_doubled_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← same]
    apply sum_congr rfl
    intro i hi
    rw [hs i j]
  have h₃ : (∑ i, ∑ j, ∑ k, ∑ l, if i = l ∧ j = k then w i j ^ 4 else 0) =
      ∑ i, ∑ j, w i j ^ 4 := by
    have h (i j k : α) : (∑ l, if i=l ∧ j=k then w i j^4 else 0) =
        if j=k then w i j^4 else 0 := by
      by_cases he : j=k <;> simp [he, sum_ite_eq]
    simp only [h, sum_ite_eq, mem_univ, if_true]
  simp only [ordered4, cycle_weight w h0 hs, sum_sub_distrib, sum_add_distrib, h₀, h₁, h₂, h₃]
  ring

end JohnsonQuartic

/-! The difference of the squared matching and triangle sums. -/

namespace JohnsonQuartic

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma ordered3_add (f g : α → α → α → ℚ) :
    ordered3 (fun i j k => f i j k + g i j k) = ordered3 f + ordered3 g := by
  simp only [ordered3, ← sum_add_distrib]
  congr 1 with i
  congr 1 with j
  congr 1 with k
  by_cases h : distinct3 i j k <;> simp [h]

lemma ordered3_mul (f : α → α → α → ℚ) (c : ℚ) :
    ordered3 (fun i j k => c * f i j k) = c * ordered3 f := by
  simp only [ordered3, mul_sum, mul_ite, mul_zero]

lemma ordered4_add (f g : α → α → α → α → ℚ) :
    ordered4 (fun i j k l => f i j k l + g i j k l) = ordered4 f + ordered4 g := by
  simp only [ordered4, ← sum_add_distrib]
  congr 1 with i
  congr 1 with j
  congr 1 with k
  congr 1 with l
  by_cases h : distinct4 i j k l <;> simp [h]

lemma ordered4_mul (f : α → α → α → α → ℚ) (c : ℚ) :
    ordered4 (fun i j k l => c * f i j k l) = c * ordered4 f := by
  simp only [ordered4, mul_sum, mul_ite, mul_zero]

lemma ordered3_swap12 (f : α → α → α → ℚ) :
    ordered3 (fun i j k => f j i k) = ordered3 f := by
  unfold ordered3
  rw [sum_comm]
  congr 1 with i
  congr 1 with j
  congr 1 with k
  simp only [show distinct3 j i k ↔ distinct3 i j k by grind [distinct3]]

lemma ordered3_swap23 (f : α → α → α → ℚ) :
    ordered3 (fun i j k => f i k j) = ordered3 f := by
  unfold ordered3
  congr 1 with i
  rw [sum_comm]
  congr 1 with j
  congr 1 with k
  simp only [show distinct3 i k j ↔ distinct3 i j k by grind [distinct3]]

lemma ordered4_swap23 (f : α → α → α → α → ℚ) :
    ordered4 (fun i j k l => f i k j l) = ordered4 f := by
  unfold ordered4
  congr 1 with i
  rw [sum_comm]
  congr 1 with j
  congr 1 with k
  congr 1 with l
  simp only [show distinct4 i k j l ↔ distinct4 i j k l by grind [distinct4, distinct3]]

lemma ordered4_swap34 (f : α → α → α → α → ℚ) :
    ordered4 (fun i j k l => f i j l k) = ordered4 f := by
  unfold ordered4
  congr 1 with i
  congr 1 with j
  rw [sum_comm]
  congr 1 with k
  congr 1 with l
  simp only [show distinct4 i j l k ↔ distinct4 i j k l by grind [distinct4, distinct3]]

lemma ordered_triangle_sq (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i) :
    ordered3 (fun i j k => (2*(w i j*w i k + w i j*w j k + w i k*w j k))^2) =
      12 * ordered3 (fun i j k => w i j^2*w i k^2) +
      24 * ordered3 (fun i j k => w i j^2*(w i k*w j k)) := by
  let a := ordered3 (fun i j k => w i j^2*w i k^2)
  let b := ordered3 (fun i j k => w i j^2*(w i k*w j k))
  have h₁ : ordered3 (fun i j k => w i j^2*w j k^2) = a := by
    simpa only [hs _ _] using ordered3_swap12 (fun i j k => w i j^2*w i k^2)
  have h₂ : ordered3 (fun i j k => w i k^2*w j k^2) = a := by
    rw [← h₁]
    simpa only [fun j k => hs k j] using ordered3_swap23 (fun i j k => w i j^2*w j k^2)
  have h₃ : ordered3 (fun i j k => w i k^2*(w i j*w j k)) = b := by
    simpa only [fun j k => hs k j] using ordered3_swap23 (fun i j k => w i j^2*(w i k*w j k))
  have h₄ : ordered3 (fun i j k => w j k^2*(w i j*w i k)) = b := by
    rw [← h₃]
    simpa only [fun j i => hs j i] using ordered3_swap12 (fun i j k => w i k^2*(w i j*w j k))
  have he (p q r : ℚ) :
      (2*(p*q+p*r+q*r))^2 =
        4*(p^2*q^2)+4*(p^2*r^2)+4*(q^2*r^2)+
        8*(p^2*(q*r))+8*(q^2*(p*r))+8*(r^2*(p*q)) := by ring
  simp only [he, ordered3_add, ordered3_mul, h₁, h₂, h₃, h₄]
  change 4*a+4*a+4*a+8*b+8*b+8*b = 12*a+24*b
  ring

lemma ordered_matching_sq (w : α → α → ℚ) (hs : ∀ i j, w i j = w j i) :
    ordered4 (fun i j k l => (w i j*w k l + w i k*w j l + w i l*w j k)^2) =
      3 * ordered4 (fun i j k l => w i j^2*w k l^2) +
      6 * ordered4 (fun i j k l => w i j*w k l*w i k*w j l) := by
  let a := ordered4 (fun i j k l => w i j^2*w k l^2)
  let b := ordered4 (fun i j k l => w i j*w k l*w i k*w j l)
  have h₁ : ordered4 (fun i j k l => w i k^2*w j l^2) = a :=
    ordered4_swap23 (fun i j k l => w i j^2*w k l^2)
  have h₂ : ordered4 (fun i j k l => w i l^2*w j k^2) = a := by
    rw [← h₁]
    exact ordered4_swap34 (fun i j k l => w i k^2*w j l^2)
  have h₃ : ordered4 (fun i j k l => w i j*w k l*w i l*w j k) = b := by
    calc
      _ = ordered4 (fun i j k l => w i j*w l k*w i l*w j k) := by
        apply congrArg ordered4
        funext i j k l
        rw [hs l k]
      _ = b := ordered4_swap34 (fun i j k l => w i j*w k l*w i k*w j l)
  have h₄ : ordered4 (fun i j k l => w i k*w j l*w i l*w j k) = b := by
    rw [← h₃]
    calc
      _ = ordered4 (fun i j k l => w i k*w j l*w i l*w k j) := by
        apply congrArg ordered4
        funext i j k l
        rw [hs k j]
      _ = _ := ordered4_swap23 (fun i j k l => w i j*w k l*w i l*w j k)
  have he (a b c d e f : ℚ) :
      (a*b+c*d+e*f)^2 =
        a^2*b^2+c^2*d^2+e^2*f^2+2*(a*b*c*d)+2*(a*b*e*f)+2*(c*d*e*f) := by ring
  simp only [he, ordered4_add, ordered4_mul, h₁, h₂, h₃, h₄]
  change a+a+a+2*b+2*b+2*b = 3*a+6*b
  ring

lemma quartic_energy (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hs : ∀ i j, w i j = w j i) :
    ordered4 (fun i j k l => (w i j*w k l + w i k*w j l + w i l*w j k)^2) -
      ordered3 (fun i j k => (2*(w i j*w i k + w i j*w j k + w i k*w j k))^2) =
    3 * (∑ i, rowEnergy w i)^2 - 30 * (∑ i, rowEnergy w i^2) +
      6 * (∑ i, ∑ j, if i = j then 0 else (rowGram w i j - 2*w i j^2)^2) := by
  rw [ordered_matching_sq w hs, ordered_triangle_sq w hs, disjoint_sum w h0 hs, cycle_sum w h0 hs,
    star_sum w h0, triangle_sum w h0]
  have he (i j : α) : (if i = j then 0 else (rowGram w i j - 2*w i j^2)^2) =
      rowGram w i j^2 - 4*(w i j^2*rowGram w i j) + 4*w i j^4 -
        (if i = j then rowEnergy w i^2 else 0) := by
    by_cases hij : i=j
    · subst j
      simp [h0,rowGram,rowEnergy,pow_two]
    · simp only [if_neg hij]
      ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true]
  ring

end JohnsonQuartic

/-! Lifting a Johnson eigenfunction to symmetric pair weights with zero row sums. -/

namespace JohnsonPairs

open Finset JohnsonIncidence JohnsonQuartic
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def edge (w : α → α → ℚ) (s : Finset α) : ℚ :=
  (∑ i ∈ s, ∑ j ∈ s, w i j)/2

lemma edge_pair (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hw : ∀ i j, w i j = w j i)
    (i j : α) (h : i ≠ j) : edge w {i,j} = w i j := by
  simp [edge, sum_insert, h, h0, ← hw i j]

theorem pair_representation (f : Finset α → ℚ) (hn : 8 ≤ Fintype.card α)
    (hf : ∀ s, s.card = 4 → incidence f s = (2*(Fintype.card α : ℚ)-10)*f s) :
    ∃ w : α → α → ℚ,
      (∀ i, w i i = 0) ∧ (∀ i j, w i j = w j i) ∧ (∀ i, ∑ j, w i j = 0) ∧
      (∀ s, s.card = 4 → f s = up (up (edge w)) s / 2) := by
  let N : ℚ := Fintype.card α
  have hnQ : 8 ≤ N := by dsimp [N]; exact_mod_cast hn
  let a : ℚ := (2*N-10)*(N-4)
  let d := down f
  let e := down d
  have he3 (s : Finset α) (hs : s.card = 3) : incidence d s = (N-4)*d s := by
    have h := iterDown_incidence 1 3 f s hs
    rw [iterDown_congr 1 3 hs hf, iterDown_const_mul] at h
    change (2*N-10)*d s = incidence d s + 1*(N-2*3-1+1)*d s at h
    linarith
  have he2 (s : Finset α) (hs : s.card = 2) : incidence e s = 0 := by
    have h := iterDown_incidence 2 2 f s hs
    rw [iterDown_congr 2 2 hs hf, iterDown_const_mul] at h
    change (2*N-10)*e s = incidence e s + 2*(N-2*2-2+1)*e s at h
    linarith
  have hde (i : α) : down e {i} = 0 :=
    incidence_zero_down_zero e 1 he2 _ (card_singleton i)
  let w : α → α → ℚ := fun i j => if i = j then 0 else (2/a) * e {i,j}
  have hd : ∀ i, w i i = 0 := by intro i; simp [w]
  have hsym (i j : α) : w i j = w j i := by
    simp only [w, eq_comm (a := j) (b := i), pair_comm j i]
  have hrow (i : α) : ∑ j, w i j = 0 := by
    have hset : (univ : Finset α).filter (i ≠ ·) = univ \ {i} := by
      ext j
      simp [ne_comm]
    have he (j : α) : w i j = (2/a) * (if i=j then 0 else e {i,j}) := by
      by_cases h : i=j <;> simp [w,h]
    simp only [he, ← mul_sum]
    have hsum : (∑ j, if i = j then 0 else e {i,j}) = down e {i} := by
      unfold down
      rw [← hset, sum_filter]
      apply sum_congr rfl
      intro j hj
      by_cases hij : i = j <;> simp [hij, pair_comm i j]
    rw [hsum, hde i, mul_zero]
  refine ⟨w, hd, hsym, hrow, ?_⟩
  intro s hs
  have hp (t : Finset α) (ht : t.card = 2) : edge w t = (2/a)*e t := by
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ht
    rw [edge_pair w hd hsym i j hij]
    simp [w, hij]
  have hu : up (up (edge w)) s = (2/a) * up (up e) s := by
    rw [← up_mul]
    apply up_congr hs
    intro t ht
    rw [← up_mul]
    exact up_congr ht hp
  have hu' : up (up e) s = (N-4) * up d s := by
    rw [← up_mul]
    exact up_congr hs fun t ht => he3 t ht
  have hn1 : 2*N-10 ≠ 0 := by linarith
  have hn2 : N-4 ≠ 0 := by linarith
  rw [hu, hu', show up d s = (2*N-10)*f s from hf s hs]
  dsimp [a]
  field_simp

end JohnsonPairs

/-! The degree-two, degree-three, and degree-four terms in the square of the lifted function. -/

namespace JohnsonPairs

open Finset JohnsonIncidence JohnsonQuartic
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def qedge (w : α → α → ℚ) := edge (fun i j => w i j ^ 2)

def triangle (w : α → α → ℚ) (s : Finset α) : ℚ :=
  up (edge w) s ^ 2 - up (qedge w) s

def matching (w : α → α → ℚ) (s : Finset α) : ℚ :=
  ((up (up (edge w)) s / 2)^2 - up (up (qedge w)) s / 2 - up (triangle w) s) / 2

lemma up_triple (f : Finset α → ℚ) (i j k : α)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    up f {i,j,k} = f {j,k} + f {i,k} + f {i,j} := by
  have h₁ : i ∉ ({j,k} : Finset α) := by simp [hij,hik]
  have h₂ : j ∉ ({k} : Finset α) := by simp [hjk]
  unfold up
  rw [sum_insert h₁, sum_insert h₂, sum_singleton]
  simp [erase_insert_of_ne, hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk, add_assoc]

lemma up_quad (f : Finset α → ℚ) (i j k l : α)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    up f {i,j,k,l} = f {j,k,l} + f {i,k,l} + f {i,j,l} + f {i,j,k} := by
  have h₁ : i ∉ ({j,k,l} : Finset α) := by simp [hij,hik,hil]
  have h₂ : j ∉ ({k,l} : Finset α) := by simp [hjk,hjl]
  have h₃ : k ∉ ({l} : Finset α) := by simp [hkl]
  unfold up
  rw [sum_insert h₁, sum_insert h₂, sum_insert h₃, sum_singleton]
  simp [erase_insert_of_ne, hij, hik, hil, hjk, hjl, hkl, Ne.symm hij, Ne.symm hik,
    Ne.symm hil, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl, add_assoc]

lemma triangle_eval (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hw : ∀ i j, w i j = w j i)
    (i j k : α) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triangle w {i,j,k} = 2 * (w i j*w i k + w i j*w j k + w i k*w j k) := by
  unfold triangle qedge
  rw [up_triple _ i j k hij hik hjk, up_triple _ i j k hij hik hjk]
  simp only [edge_pair w h0 hw _ _ hij, edge_pair w h0 hw _ _ hik, edge_pair w h0 hw _ _ hjk,
    edge_pair (fun i j => w i j ^ 2) (by simp [h0]) (by simp [hw])
      _ _ hij,
    edge_pair (fun i j => w i j ^ 2) (by simp [h0]) (by simp [hw])
      _ _ hik,
    edge_pair (fun i j => w i j ^ 2) (by simp [h0]) (by simp [hw])
      _ _ hjk]
  ring

lemma matching_eval (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hw : ∀ i j, w i j = w j i)
    (i j k l : α) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    matching w {i,j,k,l} = w i j*w k l + w i k*w j l + w i l*w j k := by
  unfold matching
  rw [up_quad _ i j k l hij hik hil hjk hjl hkl,
    up_quad _ i j k l hij hik hil hjk hjl hkl,
    up_quad _ i j k l hij hik hil hjk hjl hkl]
  simp only [triangle_eval w h0 hw _ _ _ hjk hjl hkl, triangle_eval w h0 hw _ _ _ hik hil hkl,
    triangle_eval w h0 hw _ _ _ hij hil hjl, triangle_eval w h0 hw _ _ _ hij hik hjk]
  unfold qedge
  have h₀ : ∀ i, w i i ^ 2 = 0 := by simp [h0]
  have h₁ : ∀ i j, w i j ^ 2 = w j i ^ 2 := by intro i j; rw [hw i j]
  simp only [up_triple _ _ _ _ hjk hjl hkl, up_triple _ _ _ _ hik hil hkl,
    up_triple _ _ _ _ hij hil hjl, up_triple _ _ _ _ hij hik hjk,
    edge_pair w h0 hw _ _ hij, edge_pair w h0 hw _ _ hik, edge_pair w h0 hw _ _ hil,
    edge_pair w h0 hw _ _ hjk, edge_pair w h0 hw _ _ hjl, edge_pair w h0 hw _ _ hkl,
    edge_pair (fun i j => w i j ^ 2) h₀ h₁ _ _ hij,
    edge_pair (fun i j => w i j ^ 2) h₀ h₁ _ _ hik,
    edge_pair (fun i j => w i j ^ 2) h₀ h₁ _ _ hil,
    edge_pair (fun i j => w i j ^ 2) h₀ h₁ _ _ hjk,
    edge_pair (fun i j => w i j ^ 2) h₀ h₁ _ _ hjl,
    edge_pair (fun i j => w i j ^ 2) h₀ h₁ _ _ hkl]
  ring

lemma sum_outside (f : α → ℚ) (s : Finset α) :
    ∑ i ∈ univ \ s, f i = ∑ i, f i - ∑ i ∈ s, f i := by
  linarith [sum_sdiff (f := f) (subset_univ s)]

lemma down_matching (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hw : ∀ i j, w i j = w j i)
    (hr : ∀ i, ∑ j, w i j = 0) (s : Finset α) (hs : s.card = 3) :
    down (matching w) s = -triangle w s := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp hs
  unfold down
  calc
    _ = ∑ l ∈ univ \ {i,j,k}, (w i l*w j k + w j l*w i k + w k l*w i j) := by
      apply sum_congr rfl
      intro l hl
      have h : l ∉ ({i,j,k} : Finset α) := (mem_sdiff.mp hl).2
      simp only [mem_insert, mem_singleton, not_or] at h
      rw [matching_eval w h0 hw l i j k h.1 h.2.1 h.2.2 hij hik hjk,
        hw l i, hw l j, hw l k]
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, sum_outside, hr, zero_sub,
        triangle_eval w h0 hw i j k hij hik hjk]
      have hi : i ∉ ({j,k} : Finset α) := by simp [hij,hik]
      have hj : j ∉ ({k} : Finset α) := by simp [hjk]
      simp only [sum_insert hi, sum_insert hj, sum_singleton, h0, zero_add, add_zero]
      rw [hw j i, hw k i, hw k j]
      ring

lemma down_triangle_pair (w : α → α → ℚ) (h0 : ∀ i, w i i = 0)
    (hw : ∀ i j, w i j = w j i) (hr : ∀ i, ∑ j, w i j = 0)
    (i j : α) (hij : i ≠ j) :
    down (triangle w) {i,j} = 2*(rowGram w i j - 2*w i j ^ 2) := by
  unfold down
  calc
    _ = ∑ k ∈ univ \ {i,j},
        2*(w i j*w i k + w i j*w j k + w i k*w j k) := by
      apply sum_congr rfl
      intro k hk
      have h : k ∉ ({i,j} : Finset α) := (mem_sdiff.mp hk).2
      simp only [mem_insert, mem_singleton, not_or] at h
      rw [triangle_eval w h0 hw k i j h.1 h.2 hij, hw k i, hw k j]
      ring
    _ = _ := by
      have hi : i ∉ ({j} : Finset α) := by simpa using hij
      simp only [← mul_sum, sum_add_distrib, sum_outside, hr, zero_sub,
        sum_insert hi, sum_singleton, h0, zero_add, add_zero, zero_mul, mul_zero]
      rw [hw j i]
      unfold rowGram
      ring

lemma down_qedge_point (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hw : ∀ i j, w i j = w j i)
    (i : α) : down (qedge w) {i} = rowEnergy w i := by
  unfold down
  calc
    _ = ∑ j ∈ univ \ {i}, w i j ^ 2 := by
      apply sum_congr rfl
      intro j hj
      have h : j ≠ i := by simpa using (mem_sdiff.mp hj).2
      unfold qedge
      rw [edge_pair (fun i j => w i j ^ 2) (by simp [h0]) (by simp [hw]) j i h, hw j i]
    _ = _ := by simp [sum_outside, rowEnergy, h0]

lemma down_down_triangle_point (w : α → α → ℚ) (h0 : ∀ i, w i i = 0)
    (hw : ∀ i j, w i j = w j i) (hr : ∀ i, ∑ j, w i j = 0)
    (i : α) : down (down (triangle w)) {i} = -6 * rowEnergy w i := by
  have hrow (i : α) : ∑ j, rowGram w i j = 0 := by
    unfold rowGram
    rw [sum_comm]
    simp_rw [← mul_sum, fun j k => hw j k, hr, mul_zero, sum_const_zero]
  have hdiag : rowGram w i i = rowEnergy w i := by simp [rowEnergy, rowGram, pow_two]
  unfold down
  calc
    _ = ∑ j ∈ univ \ {i}, 2*(rowGram w j i - 2*w j i ^ 2) := by
      apply sum_congr rfl
      intro j hj
      have h : j ≠ i := by simpa using (mem_sdiff.mp hj).2
      exact down_triangle_pair w h0 hw hr j i h
    _ = _ := by
      have hg (j : α) : rowGram w j i = rowGram w i j := by simp [rowGram, mul_comm]
      simp only [hg, fun j => hw j i, ← mul_sum, sum_sub_distrib, sum_outside,
        hrow, hdiag, sum_singleton, h0, zero_pow (by decide : 2 ≠ 0), sub_zero, zero_sub]
      change 2 * (-rowEnergy w i - 2 * rowEnergy w i) = _
      ring

end JohnsonPairs

/-! The norm inequality that prevents the degree-four term from lifting from triples. -/

namespace JohnsonPairs

open Finset JohnsonIncidence JohnsonQuartic
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma ordered3_iterDown (f : Finset α → ℚ) :
    ordered3 (fun i j k => f {k,j,i}) = iterDown 3 f ∅ := by
  unfold ordered3
  simp only [iterDown, down, sdiff_empty, insert_empty_eq,
    ← filter_notMem_eq_sdiff, sum_filter, mem_insert, mem_singleton, not_or]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hij : i = j
  · subst j
    simp [distinct3]
  · rw [if_pos (Ne.symm hij)]
    apply sum_congr rfl
    intro k hk
    simp [distinct3, hij, ne_comm (a := k), and_comm]

lemma ordered4_iterDown (f : Finset α → ℚ) :
    ordered4 (fun i j k l => f {l,k,j,i}) = iterDown 4 f ∅ := by
  unfold ordered4
  simp only [iterDown, down, sdiff_empty, insert_empty_eq,
    ← filter_notMem_eq_sdiff, sum_filter, mem_insert, mem_singleton, not_or]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hij : i = j
  · subst j
    simp [distinct4, distinct3]
  · rw [if_pos (Ne.symm hij)]
    apply sum_congr rfl
    intro k hk
    by_cases hik : i = k
    · subst k
      simp [distinct4, distinct3]
    by_cases hjk : j = k
    · subst k
      simp [distinct4, distinct3]
    rw [if_pos ⟨Ne.symm hjk,Ne.symm hik⟩]
    apply sum_congr rfl
    intro l hl
    simp only [show distinct4 i j k l ↔ l ≠ k ∧ l ≠ j ∧ l ≠ i by grind [distinct4,distinct3]]

lemma triangle_ord_norm (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hs : ∀ i j, w i j = w j i) :
    ordered3 (fun i j k => (2*(w i j*w i k + w i j*w j k + w i k*w j k))^2) =
      6 * dot 3 (triangle w) (triangle w) := by
  calc
    _ = ordered3 (fun i j k => triangle w {k,j,i} ^ 2) := by
      unfold ordered3
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro k hk
      by_cases h : distinct3 i j k
      · have h' : i ≠ j ∧ i ≠ k ∧ j ≠ k := h
        rw [if_pos h, if_pos h]
        dsimp only
        rw [triangle_eval w h0 hs k j i h'.2.2.symm h'.2.1.symm h'.1.symm,
          hs k j, hs k i, hs j i]
        ring
      · simp [h]
    _ = _ := by
      rw [ordered3_iterDown (fun x => triangle w x ^ 2), iterDown_eq_sum]
      norm_num [dot, pow_two, Nat.factorial]

lemma matching_ord_norm (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hs : ∀ i j, w i j = w j i) :
    ordered4 (fun i j k l => (w i j*w k l + w i k*w j l + w i l*w j k)^2) =
      24 * dot 4 (matching w) (matching w) := by
  calc
    _ = ordered4 (fun i j k l => matching w {l,k,j,i} ^ 2) := by
      unfold ordered4
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro l hl
      by_cases h : distinct4 i j k l
      · rw [if_pos h, if_pos h]
        obtain ⟨⟨hij,hik,hjk⟩,hil,hjl,hkl⟩ : (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧
          i ≠ l ∧ j ≠ l ∧ k ≠ l := h
        dsimp only
        rw [matching_eval w h0 hs l k j i
          hkl.symm hjl.symm hil.symm hjk.symm hik.symm hij.symm,
          hs l k, hs l j, hs l i, hs k j, hs k i, hs j i]
        ring
      · simp [h]
    _ = _ := by
      rw [ordered4_iterDown (fun x => matching w x ^ 2), iterDown_eq_sum]
      norm_num [dot, pow_two, Nat.factorial]

lemma no_matching_lift (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hw : ∀ i j, w i j = w j i)
    (hr : ∀ i, ∑ j, w i j = 0) (hn : 11 ≤ Fintype.card α)
    (r : ℚ) (hrpos : 0 < r) (he : ∀ i, rowEnergy w i = r)
    (g : Finset α → ℚ) (hg : ∀ s, s.card = 4 → matching w s = up g s) : False := by
  let N : ℚ := Fintype.card α
  have hnQ : (11 : ℚ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have ha : 0 ≤ N-2*(3 : ℕ) := by norm_num; linarith
  have hnorm := down_norm_ge 2 g ha
  norm_num at hnorm
  change (N-6) * dot 4 (up g) (up g) ≤ dot 3 (down (up g)) (down (up g)) at hnorm
  have hmatch : dot 4 (up g) (up g) = dot 4 (matching w) (matching w) := by
    unfold dot
    apply sum_congr rfl
    intro s hs
    rw [hg s (mem_rank.mp hs)]
  have htri : dot 3 (down (up g)) (down (up g)) = dot 3 (triangle w) (triangle w) := by
    unfold dot
    apply sum_congr rfl
    intro s hs
    have hs' : s.card = 3 := mem_rank.mp hs
    have hd := down_congr hs' (fun t ht => (hg t ht).symm) 
    rw [hd, down_matching w h0 hw hr s hs']
    ring
  rw [hmatch,htri] at hnorm
  have hnonneg : 0 ≤ dot 4 (matching w) (matching w) :=
    sum_nonneg fun s hs => mul_self_nonneg _
  have hf : 0 ≤ (N-10)*dot 4 (matching w) (matching w) :=
    mul_nonneg (by linarith) hnonneg
  have hquart := quartic_energy w h0 hw
  rw [matching_ord_norm w h0 hw, triangle_ord_norm w h0 hw] at hquart
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at hquart
  have hsnon : 0 ≤ ∑ i, ∑ j, if i=j then 0 else (rowGram w i j - 2*w i j^2)^2 := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    split_ifs <;> positivity
  have hpos : 0 < 3*N*(N-10)*r^2 := by
    have hN : 0 < N := by linarith
    have hN' : 0 < N-10 := by linarith
    positivity
  change 24 * dot 4 (matching w) (matching w) - 6 * dot 3 (triangle w) (triangle w) =
     3*(N*r)^2-30*(N*r^2)+6*(∑ i, ∑ j, if i=j then 0 else (rowGram w i j - 2*w i j^2)^2)
    at hquart
  nlinarith only [hnorm,hf,hquart,hsnon,hpos]

end JohnsonPairs

/-! The difference of the point sums is a positive multiple of the row energy difference. -/

namespace JohnsonPairs

open Finset JohnsonIncidence JohnsonQuartic
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma down_up_up_rank3 (A : Finset α → ℚ) (s : Finset α) (hs : s.card = 3) :
    down (up (up A)) s =
      up (up (down A)) s + (2*(Fintype.card α : ℚ)-10)*up A s := by
  let N : ℚ := Fintype.card α
  rw [JohnsonIncidence.commutator, hs]
  have he : up (down (up A)) s =
      up (fun t => up (down A) t + (N-4)*A t) s := by
    apply up_congr hs
    intro t ht
    rw [JohnsonIncidence.commutator, ht]
    norm_num [N]
  rw [he, up_add, up_mul]
  change up (up (down A)) s + (N-4)*up A s + (N-2*3)*up A s = _
  ring

lemma down_up_point (A : Finset α → ℚ) (i : α) :
    down (up A) {i} = down A ∅ + ((Fintype.card α : ℚ)-2)*A {i} := by
  rw [JohnsonIncidence.commutator, card_singleton]
  change incidence A {i} + _ = _
  rw [incidence_at_singleton]
  ring

lemma down2_up_point (A : Finset α → ℚ) (i : α) :
    down (down (up A)) {i} =
      down (down A) ∅ + (2*(Fintype.card α : ℚ)-6)*down A {i} := by
  let N : ℚ := Fintype.card α
  have he : down (down (up A)) {i} =
      down (fun t => up (down A) t + (N-4)*A t) {i} := by
    apply down_congr (card_singleton i)
    intro t ht
    rw [JohnsonIncidence.commutator, ht]
    norm_num [N]
  rw [he, down_add, down_mul, down_up_point]
  change down (down A) ∅ + (N-2)*down A {i} + (N-4)*down A {i} = _
  ring

lemma down_add_fun (f g : Finset α → ℚ) :
    down (fun s => f s + g s) = fun s => down f s + down g s :=
  funext (down_add f g)

lemma down_mul_fun (f : Finset α → ℚ) (c : ℚ) :
    down (fun s => c*f s) = fun s => c*down f s :=
  funext (down_mul f c)

lemma point_moment (w : α → α → ℚ) (h0 : ∀ i, w i i = 0) (hw : ∀ i j, w i j = w j i)
    (hr : ∀ i, ∑ j, w i j = 0) (f : Finset α → ℚ)
    (hf : ∀ s, s.card = 4 → f s = up (up (edge w)) s / 2) (i j : α) :
    iterDown 3 (fun s => f s^2) {i} - iterDown 3 (fun s => f s^2) {j} =
      3*((Fintype.card α : ℚ)-5)*((Fintype.card α : ℚ)-8)*
        (rowEnergy w i - rowEnergy w j) := by
  let A := qedge w
  let B := triangle w
  let N : ℚ := Fintype.card α
  let F := fun s => f s ^ 2
  have hF (s : Finset α) (hs : s.card = 4) :
      F s = (1/2)*up (up A) s + up B s + 2*matching w s := by
    dsimp [F,A,B]
    rw [hf s hs]
    unfold matching
    ring
  have hD (s : Finset α) (hs : s.card = 3) :
      down F s = (1/2)*up (up (down A)) s + (N-5)*up A s + up (down B) s + (N-8)*B s := by
    rw [down_congr hs hF, down_add, down_add, down_mul, down_mul, down_up_up_rank3 A s hs,
      JohnsonIncidence.commutator B, hs, down_matching w h0 hw hr s hs]
    change _ = (1/2)*up (up (down A)) s + (N-5)*up A s + up (down B) s + (N-8)*B s
    change (1/2)*(up (up (down A)) s + (2*N-10)*up A s) +
        (up (down B) s + (N-2*3)*B s) + 2 * -B s = _
    ring
  have hp (i : α) :
      iterDown 3 F {i} =
        (1/2)*(down (down (up (down A))) ∅ +
          (2*N-6)*(down (down A) ∅ + (N-2)*rowEnergy w i)) +
        (N-5)*(down (down A) ∅ + (2*N-6)*rowEnergy w i) +
        (down (down (down B)) ∅ + (2*N-6)*(-6*rowEnergy w i)) +
        (N-8)*(-6*rowEnergy w i) := by
    change iterDown 2 (down F) {i} = _
    rw [iterDown_congr 2 1 (card_singleton i) hD]
    simp only [iterDown, down_add_fun, down_mul_fun, down2_up_point, down_up_point,
      A, B, down_qedge_point w h0 hw, down_down_triangle_point w h0 hw hr]
    rfl
  change iterDown 3 F {i} - iterDown 3 F {j} = _
  rw [hp i, hp j]
  change _ = 3*(N-5)*(N-8)*(rowEnergy w i - rowEnergy w j)
  ring

end JohnsonPairs

/-! Nonexistence at orders at least eleven. -/

namespace JohnsonGraph

open Finset JohnsonIncidence JohnsonPairs JohnsonQuartic
open OMA.S_arxiv_2210_11184
open scoped BigOperators Matrix
variable {n : ℕ}

lemma no_large (hn : 11 ≤ n) {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hp : M.charpoly =
      (Polynomial.X - Polynomial.C (theta n 0)) *
      (Polynomial.X - Polynomial.C (theta n 2)) *
      (Polynomial.X - Polynomial.C (theta n 3)))
    {layer : Vertex n → Fin 3} (hL : Function.Surjective layer) (hM : HasQuotient layer M) :
    False := by
  let Q := shifted M
  let a : ℚ := 2*(n : ℚ)-10
  have hn' : (11 : ℚ) ≤ n := by exact_mod_cast hn
  have hdeta : (Matrix.scalar (Fin 3) a - Q).det = 0 := by
    rw [shift_det hp]
    change _ * (a-a) * _ = 0
    simp
  obtain ⟨z,hz,hza⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdeta
  have hza' : Q *ᵥ z = a • z := by
    rw [Matrix.sub_mulVec] at hza
    simpa using (sub_eq_zero.mp hza).symm
  let f := extend (fun x => z (layer x))
  have hf (s : Finset (Fin n)) (hs : s.card = 4) : incidence f s = a*f s := by
    rw [incidence, incidence_quotient hM z s hs, hza']
    simp [f, hs, extend, smul_eq_mul]
  obtain ⟨w,h0,hw,hr,hwf⟩ := pair_representation f (by simpa using (show 8 ≤ n by omega))
    (by simpa [Fintype.card_fin, a] using hf)
  let F := fun s => f s ^ 2
  let zz := fun i : Fin 3 => z i ^ 2
  have hF (s : Finset (Fin n)) (hs : s.card = 4) :
      F s = extend (fun x => zz (layer x)) s := by simp [F,f,extend,hs,zz]
  have hE (i j : Fin n) : rowEnergy w i = rowEnergy w j := by
    have he := point_moment w h0 hw hr f hwf i j
    change iterDown 3 F {i} - iterDown 3 F {j} = _ at he
    rw [iterDown_congr 3 1 (card_singleton i) hF, iterDown_congr 3 1 (card_singleton j) hF,
      equal_point_sums (show 8 ≤ n by omega) hp hM zz i j, sub_self, Fintype.card_fin] at he
    have hpos : 0 < 3*((n : ℚ)-5)*((n : ℚ)-8) :=
      mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hpos.ne')
  have hnonzero : ∃ i j, w i j ≠ 0 := by
    by_contra! hzero
    apply hz
    funext i
    obtain ⟨x,hx⟩ := hL i
    have h := hwf x.val x.property
    rw [show f x.val = z i by simp [f, extend_at, hx]] at h
    simpa [up, edge, hzero] using h
  obtain ⟨i,j,hij⟩ := hnonzero
  have hR : 0 < rowEnergy w i := by
    unfold rowEnergy
    apply sum_pos' (fun j hj => sq_nonneg (w i j))
    exact ⟨j, mem_univ j, sq_pos_of_ne_zero hij⟩
  have hdet : Q.det ≠ 0 := by
    have he := shift_det hp 0
    have hN0 : (4*(n : ℚ)-12) ≠ 0 := by linarith
    have hN2 : (2*(n : ℚ)-10) ≠ 0 := by linarith
    have hN3 : ((n : ℚ)-6) ≠ 0 := by linarith
    intro h
    simp [← show Q = shifted M by rfl, h, Matrix.det_neg, hN0,hN2,hN3] at he
    rcases he with (he|he)|he <;> linarith
  obtain ⟨v,hv⟩ := matrix_onto Q hdet zz
  let G := extend (fun x => v (layer x))
  let g := fun s => (1/2)*down G s - (1/4)*up (qedge w) s - (1/2)*triangle w s
  have hlift (s : Finset (Fin n)) (hs : s.card = 4) :
      matching w s = up g s := by
    have hInc : incidence G s = F s := by
      rw [incidence, incidence_quotient hM v s hs, hv, hF s hs]
    have huv : up g s =
        (1/2)*incidence G s - (1/4)*up (up (qedge w)) s - (1/2)*up (triangle w) s := by
      simp only [g, incidence, up, sum_sub_distrib, ← mul_sum]
    rw [huv, hInc]
    dsimp [F,matching]
    rw [hwf s hs]
    ring
  exact no_matching_lift w h0 hw hr (by simpa using hn) _ hR (fun j => hE j i) g hlift

end JohnsonGraph

/-! Layer sizes, edge balance, and point-incidence divisibility. -/

namespace JohnsonGraph

open Finset JohnsonIncidence
open OMA.S_arxiv_2210_11184
open scoped BigOperators Matrix
variable {n : ℕ}

lemma neighbor_card (s : Vertex n) : (neighbors s).card = 4*(n-4) := by
  have h := exchange_sum (fun _ => 1) s
  have h' : ((univ \ s.val).card : ℚ) = ((n-4 : ℕ) : ℚ) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, s.property]
  simp only [sum_const, nsmul_eq_mul, mul_one, h', s.property, Nat.cast_ofNat] at h
  exact_mod_cast h.symm

lemma row_sum {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hL : Function.Surjective layer) (hM : HasQuotient layer M) (i : Fin 3) :
    ∑ j, M i j = (4 : ℤ)*((n-4 : ℕ) : ℤ) := by
  obtain ⟨x, hx⟩ := hL i
  have h := quotient_sum hM (fun _ => 1) x
  simp [neighbor_card, Matrix.mulVec, dotProduct, hx, ← Int.cast_sum] at h
  exact_mod_cast h.symm

lemma dist_step (s t v : Vertex n) (h : johnsonDist s t = 1) :
    johnsonDist s v ≤ johnsonDist t v + 1 := by
  obtain ⟨i,j,hi,hj,rfl⟩ := exchange_surj s t h
  have hc : (insert j (s.val.erase i) ∩ v.val).card ≤ (s.val ∩ v.val).card + 1 := by
    have he : insert j (s.val.erase i) ∩ v.val ⊆ insert j (s.val ∩ v.val) := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_inter.mp hp
      rcases mem_insert.mp h1 with rfl | he
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨erase_subset _ _ he,h2⟩)
    exact (card_le_card he).trans (card_insert_le _ _)
  simp only [johnsonDist]
  change 4-(s.val ∩ v.val).card ≤ 4-(insert j (s.val.erase i) ∩ v.val).card+1
  omega

lemma layer_step {C : Finset (Vertex n)} {layer : Vertex n → Fin 3}
    (hL : IsDistancePartition C layer) {s t : Vertex n} (h : johnsonDist s t = 1) :
    (layer s).val ≤ (layer t).val+1 := by
  obtain ⟨v,hv,hd⟩ := (hL.2 t).1
  exact ((hL.2 s).2 v hv).trans (hd ▸ dist_step s t v h)

lemma far_quotient_zero {C : Finset (Vertex n)} {layer : Vertex n → Fin 3} {M}
    (hL : IsDistancePartition C layer) (hM : HasQuotient layer M)
    (i j : Fin 3) (hij : i.val > j.val+1 ∨ j.val > i.val+1) : M i j = 0 := by
  classical
  obtain ⟨x,hx⟩ := hL.1 i
  have h := hM x j
  rw [hx] at h
  have he : (univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = j) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y hy ⟨hd,hy'⟩
    have h₁ := layer_step hL hd
    have h₂ : (layer y).val ≤ (layer x).val+1 := layer_step hL ((dist_comm y x).trans hd)
    rw [hx,hy'] at h₁ h₂
    omega
  rw [he, card_empty, Nat.cast_zero] at h
  exact h

noncomputable def layerSet (layer : Vertex n → Fin 3) (j : Fin 3) : Finset (Vertex n) := by
  classical
  exact univ.filter fun x => layer x = j

lemma layer_nonempty {layer : Vertex n → Fin 3} (hL : Function.Surjective layer) (j : Fin 3) :
    0 < (layerSet layer j).card := by
  classical
  obtain ⟨x,hx⟩ := hL j
  exact card_pos.mpr ⟨x, by simp [layerSet,hx]⟩

lemma layer_balance {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : HasQuotient layer M) (i j : Fin 3) :
    ((layerSet layer i).card : ℤ) * M i j = ((layerSet layer j).card : ℤ) * M j i := by
  classical
  have h (a b : Fin 3) : ((layerSet layer a).card : ℤ) * M a b =
      ∑ x ∈ layerSet layer a, ∑ y ∈ layerSet layer b, if johnsonDist x y = 1 then 1 else 0 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    have hx' : layer x = a := by simpa [layerSet] using hx
    rw [← hx', hM x b]
    have he : (univ.filter fun y : Vertex n => johnsonDist x y = 1 ∧ layer y = b) =
        (layerSet layer b).filter (fun y => johnsonDist x y = 1) := by
      ext y
      simp [layerSet,and_comm]
    rw [he, ← nsmul_one, ← sum_const, sum_filter]
  rw [h i j,h j i,sum_comm]
  simp only [dist_comm]

lemma vertex_sum (f : Vertex n → ℚ) :
    ∑ x : Vertex n, f x = ∑ s ∈ rank 4, extend f s := by
  classical
  apply sum_bij (fun x _ => x.val)
  · intro x hx
    exact mem_rank.mpr x.property
  · intro x hx y hy h
    exact Subtype.ext h
  · intro s hs
    exact ⟨⟨s,mem_rank.mp hs⟩, mem_univ _, rfl⟩
  · intro x hx
    exact (extend_at f x).symm

lemma order_choose : Fintype.card (Vertex n) = n.choose 4 := by
  have hf (s : Finset (Fin n)) (hs : s ∈ rank 4) : extend (fun _ => 1) s = 1 := by
    simp [extend,mem_rank.mp hs]
  have h := vertex_sum (fun _ : Vertex n => 1)
  rw [sum_congr rfl hf] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, rank, card_powersetCard,
    Fintype.card_fin] at h
  exact_mod_cast h

lemma total_layers (layer : Vertex n → Fin 3) :
    (layerSet layer 0).card+(layerSet layer 1).card+(layerSet layer 2).card = n.choose 4 := by
  classical
  have hm : (∑ j : Fin 3, (layerSet layer j).card) = Fintype.card (Vertex n) := by
    simp only [layerSet, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp
  simpa [Fin.sum_univ_three, order_choose] using hm

noncomputable def pointCount (layer : Vertex n → Fin 3) (i : Fin 3) (p : Fin n) : ℕ := by
  classical
  exact ((layerSet layer i).filter fun x => p ∈ x.val).card

lemma point_count_as_down (layer : Vertex n → Fin 3) (i : Fin 3) (p : Fin n) :
    iterDown 3 (extend (fun x => if layer x=i then 1 else 0)) {p} =
      6*(pointCount layer i p : ℚ) := by
  classical
  rw [iterDown_eq_sum, card_singleton, sum_filter]
  norm_num
  congr 1
  let f : Vertex n → ℚ := fun x => if layer x=i ∧ p∈x.val then 1 else 0
  have he (s : Finset (Fin n)) (hs : s∈rank 4) :
      (if p ∈ s then extend (fun x => if layer x=i then 1 else 0) s else 0) =
      extend f s := by
    simp only [extend, mem_rank.mp hs, dite_true, singleton_subset_iff, f]
    by_cases h : p ∈ s <;> simp [h]
  rw [sum_congr rfl he, ← vertex_sum]
  simp [f, pointCount, layerSet, filter_filter, ← sum_filter, sum_const, nsmul_eq_mul]

lemma layer_design_dvd {layer : Vertex n → Fin 3} {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hn : 8 ≤ n) (hM : HasQuotient layer M)
    (hp : M.charpoly =
       (Polynomial.X - Polynomial.C (theta n 0)) *
       (Polynomial.X - Polynomial.C (theta n 2)) *
       (Polynomial.X - Polynomial.C (theta n 3))) (i : Fin 3) :
    n ∣ 4*(layerSet layer i).card := by
  classical
  let p : Fin n := ⟨0,by omega⟩
  have he (q : Fin n) : pointCount layer i q = pointCount layer i p := by
    have h := equal_point_sums hn hp hM (fun j => if j=i then 1 else 0) q p
    rw [point_count_as_down,point_count_as_down] at h
    exact_mod_cast (show (pointCount layer i q : ℚ) = pointCount layer i p by linarith)
  refine ⟨pointCount layer i p, ?_⟩
  calc
    _ = ∑ x ∈ layerSet layer i, ∑ j : Fin n, if j ∈ x.val then 1 else 0 := by
      have hcard (x : Vertex n) : x.val.card = 4 := x.property
      simp [← sum_filter, sum_const, hcard, Nat.mul_comm]
    _ = ∑ j : Fin n, pointCount layer i j := by
      rw [sum_comm]
      simp [pointCount, ← sum_filter, sum_const]
    _ = _ := by simp [he]

end JohnsonGraph

/-! Finite enumeration of possible intersection numbers at orders eight through ten. -/

namespace JohnsonSmall
private def admissible (n b c d : ℕ) : Bool :=
  let e := 5*n - 8 - (b+c+d)
  let t := n.choose 4
  let s₀ := c*d
  let s₁ := b*d
  let s₂ := b*e
  let s := s₀+s₁+s₂
  decide (b+c+d < 5*n-8 ∧ c+e ≤ 4*(n-4) ∧
    b*d+b*e+c*d = (2*n-2)*(3*n-6) ∧
    s ∣ t*s₀ ∧ s ∣ t*s₁ ∧ s ∣ t*s₂ ∧
    n*s ∣ 4*t*s₀ ∧ n*s ∣ 4*t*s₁ ∧ n*s ∣ 4*t*s₂)

private def test (n b : ℕ) : Bool :=
  (List.range (4*(n-4))).any fun c =>
    (List.range (4*(n-4))).any fun d =>
      admissible n b (c+1) (d+1)


private theorem testFalse {n b : ℕ} (hn : n = 8 ∨ n = 9 ∨ n = 10)
    (hb : 1 ≤ b) (hb' : b ≤ 4*(n-4)) : test n b = false := by
  rcases hn with rfl | rfl | rfl <;> norm_num at hb' <;>
    interval_cases b <;> rfl


theorem no_small_parameters (n b c e d s₀ s₁ s₂ : ℕ)
    (hn : n = 8 ∨ n = 9 ∨ n = 10)
    (hb : 1 ≤ b) (hb' : b ≤ 4*(n-4)) (hc : 1 ≤ c) (hc' : c+e ≤ 4*(n-4))
    (he : 1 ≤ e) (hd : 1 ≤ d) (hd' : d ≤ 4*(n-4))
    (hsum : b+c+d+e = 5*n-8)
    (hprod : b*d+b*e+c*d = (2*n-2)*(3*n-6))
    (ht : s₀+s₁+s₂ = n.choose 4)
    (h₁ : b*s₀ = c*s₁) (h₂ : e*s₁ = d*s₂)
    (h₀p : n ∣ 4*s₀) (h₁p : n ∣ 4*s₁) (h₂p : n ∣ 4*s₂) : False := by
  let P := c*d+b*d+b*e
  let t := n.choose 4
  have heq : 5*n-8-(b+c+d) = e := by omega
  have g₀ : P*s₀ = t*(c*d) := by
    have a : (b : ℤ)*(s₀ : ℤ) = (c : ℤ)*(s₁ : ℤ) := by exact_mod_cast h₁
    have b' : (e : ℤ)*(s₁ : ℤ) = (d : ℤ)*(s₂ : ℤ) := by exact_mod_cast h₂
    have ht' : (s₀ : ℤ)+s₁+s₂ = t := by exact_mod_cast ht
    exact_mod_cast (show (c*d+(b : ℤ)*d+(b : ℤ)*e)*(s₀ : ℤ) = (t : ℤ)*(c*d) by
      linear_combination ((d : ℤ)+e)*a + (c : ℤ)*b' + ((c : ℤ)*d)*ht')
  have g₁ : P*s₁ = t*(b*d) := by
    have a : (b : ℤ)*(s₀ : ℤ) = (c : ℤ)*(s₁ : ℤ) := by exact_mod_cast h₁
    have b' : (e : ℤ)*(s₁ : ℤ) = (d : ℤ)*(s₂ : ℤ) := by exact_mod_cast h₂
    have ht' : (s₀ : ℤ)+s₁+s₂ = t := by exact_mod_cast ht
    exact_mod_cast (show ((c : ℤ)*d+(b : ℤ)*d+(b : ℤ)*e)*(s₁ : ℤ) = (t : ℤ)*(b*d) by
      linear_combination -(d : ℤ)*a + (b : ℤ)*b' + ((b : ℤ)*d)*ht')
  have g₂ : P*s₂ = t*(b*e) := by
    have a : (b : ℤ)*(s₀ : ℤ) = (c : ℤ)*(s₁ : ℤ) := by exact_mod_cast h₁
    have b' : (e : ℤ)*(s₁ : ℤ) = (d : ℤ)*(s₂ : ℤ) := by exact_mod_cast h₂
    have ht' : (s₀ : ℤ)+s₁+s₂ = t := by exact_mod_cast ht
    exact_mod_cast (show ((c : ℤ)*d+(b : ℤ)*d+(b : ℤ)*e)*(s₂ : ℤ) = (t : ℤ)*(b*e) by
      linear_combination -(e : ℤ)*a - ((b : ℤ)+c)*b' + ((b : ℤ)*e)*ht')
  have mulDvd (a s : ℕ) (h : P*s=t*a) (hp : n ∣ 4*s) : n*P ∣ 4*t*a := by
    obtain ⟨v,hv⟩ := hp
    use v
    calc
      _ = P*(4*s) := by rw [mul_assoc, ← h]; ring
      _ = _ := by rw [hv]; ring
  have hgood : admissible n b c d = true := by
    unfold admissible
    dsimp only
    rw [heq, decide_eq_true_eq]
    exact ⟨by omega, hc', hprod, ⟨s₀,g₀.symm⟩, ⟨s₁,g₁.symm⟩, ⟨s₂,g₂.symm⟩,
      mulDvd _ _ g₀ h₀p, mulDvd _ _ g₁ h₁p, mulDvd _ _ g₂ h₂p⟩
  have hf : test n b = true := by
    unfold test
    rw [List.any_eq_true]
    refine ⟨c-1,List.mem_range.mpr (by omega),?_⟩
    rw [List.any_eq_true]
    refine ⟨d-1,List.mem_range.mpr (by omega),?_⟩
    rwa [show c-1+1=c by omega, show d-1+1=d by omega]
  simp [testFalse hn hb hb'] at hf

end JohnsonSmall

/-! The quotient of a distance partition satisfies the finite enumeration constraints. -/

namespace JohnsonGraph

open Finset JohnsonIncidence JohnsonSmall
open OMA.S_arxiv_2210_11184
open scoped BigOperators Matrix
variable {n : ℕ}

lemma no_small (hn : 8 ≤ n) (hn' : n ≤ 10) {C : Finset (Vertex n)}
    {layer : Vertex n → Fin 3} (hL : IsDistancePartition C layer)
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hM : HasQuotient layer M)
    (hp : M.charpoly =
      (Polynomial.X - Polynomial.C (theta n 0)) *
      (Polynomial.X - Polynomial.C (theta n 2)) *
      (Polynomial.X - Polynomial.C (theta n 3))) : False := by
  let K : ℕ := 4*(n-4)
  let b := (M 0 1).toNat
  let c := (M 1 0).toNat
  let e := (M 1 2).toNat
  let d := (M 2 1).toNat
  let s₀ := (layerSet layer 0).card
  let s₁ := (layerSet layer 1).card
  let s₂ := (layerSet layer 2).card
  have hnonneg (i j : Fin 3) : 0 ≤ M i j := by
    obtain ⟨x,hx⟩ := hL.1 i
    have h := hM x j
    rw [hx] at h
    rw [h]
    positivity
  have hbZ : M 0 1 = (b : ℤ) := (Int.toNat_of_nonneg (hnonneg 0 1)).symm
  have hcZ : M 1 0 = (c : ℤ) := (Int.toNat_of_nonneg (hnonneg 1 0)).symm
  have heZ : M 1 2 = (e : ℤ) := (Int.toNat_of_nonneg (hnonneg 1 2)).symm
  have hdZ : M 2 1 = (d : ℤ) := (Int.toNat_of_nonneg (hnonneg 2 1)).symm
  have hz₀ := far_quotient_zero hL hM 0 2 (by decide)
  have hz₂ := far_quotient_zero hL hM 2 0 (by decide)
  have hrows (i : Fin 3) : M i 0 + M i 1 + M i 2 = (K : ℤ) := by
    simpa [Fin.sum_univ_three,K] using row_sum hL.1 hM i
  have h₀ : M 0 0 = (K : ℤ)-b := by linarith only [hrows 0,hbZ,hz₀]
  have h₁ : M 1 1 = (K : ℤ)-c-e := by linarith only [hrows 1,hcZ,heZ]
  have h₂ : M 2 2 = (K : ℤ)-d := by linarith only [hrows 2,hdZ,hz₂]
  have hbK : b ≤ K := by exact_mod_cast (show (b : ℤ) ≤ K by linarith [hnonneg 0 0])
  have hceK : c+e ≤ K := by exact_mod_cast (show (c : ℤ)+e ≤ K by linarith [hnonneg 1 1])
  have hdK : d ≤ K := by exact_mod_cast (show (d : ℤ) ≤ K by linarith [hnonneg 2 2])
  have heq (t : ℚ) :
      (Matrix.scalar (Fin 3) ((K : ℚ)+4-t) - shifted M).det =
      -t*(t^2-((b : ℚ)+c+d+e)*t + ((b : ℚ)*d+(b : ℚ)*e+(c : ℚ)*d)) := by
    rw [Matrix.det_fin_three]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    norm_num [shifted, Matrix.scalar_apply, Matrix.diagonal_apply, h01,h02,h12,
      h01.symm,h02.symm,h12.symm,hbZ,hcZ,hdZ,heZ,hz₀,hz₂,h₀,h₁,h₂]
    ring
  have hK : (K : ℚ) = 4*((n : ℚ)-4) := by
    simp [K,Nat.cast_sub (by omega : 4 ≤ n)]
  have hdet (t : ℚ) :
      -t*(t^2-((b : ℚ)+c+d+e)*t + ((b : ℚ)*d+(b : ℚ)*e+(c : ℚ)*d)) =
      -t*(t^2-(((2 : ℚ)*n-2)+(3*n-6))*t + ((2 : ℚ)*n-2)*(3*n-6)) := by
    rw [← heq, shift_det hp, hK]
    ring
  have he1 := hdet 1
  have he2 := hdet 2
  ring_nf at he1 he2
  have hsumQ : (b : ℚ)+c+d+e = 5*(n : ℚ)-8 := by linarith only [he1,he2]
  have hprodQ : (b : ℚ)*d+(b : ℚ)*e+(c : ℚ)*d = (2*(n : ℚ)-2)*(3*(n : ℚ)-6) := by
    linarith only [he1,he2]
  have hsum : b+c+d+e = 5*n-8 := by
    exact_mod_cast (show (b : ℚ)+c+d+e = ((5*n-8 : ℕ) : ℚ) by
      simpa [Nat.cast_sub (by omega : 8 ≤ 5*n)] using hsumQ)
  have hprod : b*d+b*e+c*d = (2*n-2)*(3*n-6) := by
    exact_mod_cast (show (b : ℚ)*d+(b : ℚ)*e+(c : ℚ)*d =
      ((2*n-2 : ℕ) : ℚ)*((3*n-6 : ℕ) : ℚ) by
      simpa [Nat.cast_sub (by omega : 2 ≤ 2*n), Nat.cast_sub (by omega : 6 ≤ 3*n)] using hprodQ)
  have hbalance₀ : b*s₀ = c*s₁ := by
    have h := layer_balance hM 0 1
    rw [hbZ,hcZ, mul_comm (a := ((layerSet layer 0).card : ℤ)),
      mul_comm (a := ((layerSet layer 1).card : ℤ))] at h
    exact_mod_cast h
  have hbalance₁ : e*s₁ = d*s₂ := by
    have h := layer_balance hM 1 2
    rw [heZ,hdZ, mul_comm (a := ((layerSet layer 1).card : ℤ)),
      mul_comm (a := ((layerSet layer 2).card : ℤ))] at h
    exact_mod_cast h
  have hs₀ : 0 < s₀ := layer_nonempty hL.1 0
  have hs₁ : 0 < s₁ := layer_nonempty hL.1 1
  have hs₂ : 0 < s₂ := layer_nonempty hL.1 2
  have hp0 : 0 < (2*n-2)*(3*n-6) := Nat.mul_pos (by omega) (by omega)
  have hb : 1 ≤ b := by
    by_contra! h
    have hb0 : b=0 := by omega
    have hc0 : c=0 := (mul_eq_zero.mp (by simpa [hb0] using hbalance₀.symm)).resolve_right (by omega)
    exact hp0.ne' (by simpa only [hb0,hc0,zero_mul,zero_add] using hprod.symm)
  have hd : 1 ≤ d := by
    by_contra! h
    have hd0 : d=0 := by omega
    have he0 : e=0 := (mul_eq_zero.mp (by simpa [hd0] using hbalance₁)).resolve_right (by omega)
    exact hp0.ne' (by simpa only [hd0,he0,mul_zero,zero_add] using hprod.symm)
  have hc : 1 ≤ c := by
    by_contra! h
    have hc0 : c=0 := by omega
    exact (Nat.mul_pos hb hs₀).ne' (by simpa [hc0] using hbalance₀)
  have he : 1 ≤ e := by
    by_contra! h
    have he0 : e=0 := by omega
    exact (Nat.mul_pos hd hs₂).ne' (by simpa [he0] using hbalance₁.symm)
  exact no_small_parameters n b c e d s₀ s₁ s₂ (by omega) hb hbK hc hceK he hd hdK hsum hprod
    (total_layers layer) hbalance₀ hbalance₁
    (layer_design_dvd hn hM hp 0) (layer_design_dvd hn hM hp 1) (layer_design_dvd hn hM hp 2)

end JohnsonGraph

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_11184.main) := by
  rintro ⟨n, C, layer, M, hn, _, _, hLayer, hQuotient, hCharpoly⟩
  by_cases hLarge : 11 ≤ n
  · exact JohnsonGraph.no_large hLarge hCharpoly hLayer.1 hQuotient
  · exact JohnsonGraph.no_small hn (by omega) hLayer hQuotient hCharpoly
