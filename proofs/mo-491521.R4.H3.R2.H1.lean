import OMAReductions.R_mo_491521_R4_H3_R2

namespace Mo491521EvenMixed

namespace TwoMarkGeometry

def Neighbor {n : ℕ} (a b : Fin n) : Prop := a.val + 1 = b.val ∨ b.val + 1 = a.val

end TwoMarkGeometry

namespace WalkReflection

def height {n : ℕ} (word : Fin n → Bool) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), if word i then -1 else 1

def LastMinimum {n : ℕ} (word : Fin n → Bool) (j : Fin n) : Prop :=
  (∀ k ≤ n, height word j.val ≤ height word k) ∧
    ∀ k, j.val < k → k ≤ n → height word j.val < height word k

def flip {n : ℕ} (word : Fin n → Bool) (j : Fin n) : Fin n → Bool :=
  Function.update word j true

theorem height_succ {n : ℕ} (word : Fin n → Bool) (j : Fin n) :
    height word (j.val + 1) = height word j.val + (if word j then -1 else 1) := by
  have h : (Finset.univ.filter fun i : Fin n => i.val < j.val + 1) =
      insert j (Finset.univ.filter fun i : Fin n => i.val < j.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold height
  rw [h, Finset.sum_insert (by simp), add_comm]

theorem lastMinimum_exists {n : ℕ} (word : Fin n → Bool)
    (h : ∃ k ≤ n, height word k < height word n) :
    ∃ j : Fin n, LastMinimum word j := by
  let indices := Finset.range (n + 1)
  have hindices : indices.Nonempty := ⟨0, by simp [indices]⟩
  obtain ⟨a, ha, amin⟩ := Finset.exists_min_image indices (height word) hindices
  let minima := indices.filter fun k => height word k = height word a
  have hm : minima.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  let j := minima.max' hm
  obtain ⟨hj, he⟩ := Finset.mem_filter.mp (Finset.max'_mem minima hm)
  change j ∈ indices at hj
  change height word j = height word a at he
  have hjle : j ≤ n := by simpa [indices, Nat.lt_succ_iff] using hj
  have hjmin (k : ℕ) (hk : k ≤ n) : height word j ≤ height word k := by
    rw [he]
    exact amin k (by simpa [indices, Nat.lt_succ_iff] using hk)
  obtain ⟨k, hk, hkn⟩ := h
  have hjlt : j < n := by
    by_contra! hnj
    have eq : j = n := by omega
    have := hjmin k hk
    rw [eq] at this
    omega
  refine ⟨⟨j, hjlt⟩, hjmin, ?_⟩
  intro k hjk hkn'
  rcases lt_or_eq_of_le (hjmin k hkn') with hlt | hkmin
  · exact hlt
  · have hin : k ∈ minima := Finset.mem_filter.mpr
      ⟨by simpa [indices, Nat.lt_succ_iff] using hkn', hkmin.symm.trans he⟩
    have hkj := Finset.le_max' minima k hin
    change k ≤ j at hkj
    exact False.elim (not_le_of_gt hjk hkj)

theorem lastMinimum_zero {n : ℕ} {word : Fin n → Bool} {j : Fin n}
    (h : LastMinimum word j) : word j = false := by
  have hinc := h.2 (j.val + 1) (by omega) (by omega)
  rw [height_succ] at hinc
  cases he : word j <;> simp [he] at *

theorem predecessor_one {n : ℕ} {word : Fin n → Bool} {i j : Fin n}
    (hij : i.val + 1 = j.val) (h : LastMinimum word j) : word i = true := by
  have hmin := h.1 i.val (by omega)
  rw [← hij, height_succ] at hmin
  cases he : word i <;> simp [he] at *

theorem height_flip {n : ℕ} {word : Fin n → Bool} {j : Fin n}
    (zero : word j = false) (k : ℕ) :
    height (flip word j) k = height word k + if j.val < k then -2 else 0 := by
  classical
  have delta (i : Fin n) : (if flip word j i then (-1 : ℤ) else 1) =
      (if word i then -1 else 1) + if i = j then -2 else 0 := by
    by_cases h : i = j
    · subst i
      simp [flip, zero]
    · simp [flip, h]
  unfold height
  rw [Finset.sum_congr rfl (fun i _ => delta i), Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', Finset.mem_filter]

theorem firstMinimum_after_flip {n : ℕ} {word : Fin n → Bool} {j : Fin n}
    (h : LastMinimum word j) :
    height (flip word j) (j.val + 1) = height word j.val - 1 ∧
      (∀ k ≤ n, height (flip word j) (j.val + 1) ≤ height (flip word j) k) ∧
      ∀ k ≤ j.val, height (flip word j) (j.val + 1) < height (flip word j) k := by
  have zero := lastMinimum_zero h
  have atNext : height (flip word j) (j.val + 1) = height word j.val - 1 := by
    rw [height_flip zero, height_succ, if_pos (Nat.lt_succ_self j.val)]
    simp [zero]
    omega
  refine ⟨atNext, ?_, ?_⟩
  · intro k hk
    rw [atNext, height_flip zero]
    by_cases hlt : j.val < k
    · have hgt := h.2 k hlt hk
      rw [if_pos hlt]
      omega
    · have hlo := h.1 k hk
      rw [if_neg hlt]
      omega
  · intro k hk
    have hlo := h.1 k (by omega)
    rw [atNext, height_flip zero, if_neg (by omega)]
    omega

theorem flip_injective {n : ℕ} {word other : Fin n → Bool} {j l : Fin n}
    (hj : LastMinimum word j) (hl : LastMinimum other l)
    (same : flip word j = flip other l) : word = other := by
  obtain ⟨_, jmin, jfirst⟩ := firstMinimum_after_flip hj
  obtain ⟨_, lmin, lfirst⟩ := firstMinimum_after_flip hl
  rw [same] at jmin jfirst
  have hjl : j = l := by
    apply Fin.ext
    rcases lt_trichotomy j.val l.val with lt | eq | gt
    · exact False.elim ((not_lt_of_ge (jmin (l.val + 1) (by omega))) (lfirst _ (by omega)))
    · exact eq
    · exact False.elim ((not_lt_of_ge (lmin (j.val + 1) (by omega))) (jfirst _ (by omega)))
  subst l
  funext k
  by_cases hk : k = j
  · subst k
    rw [lastMinimum_zero hj, lastMinimum_zero hl]
  · simpa [flip, Function.update_of_ne hk] using congrFun same k

def Trace {n : ℕ} : ℕ → (Fin n → Bool) → (Fin n → Bool) → Prop
  | 0, word, result => word = result
  | k + 1, word, result =>
    ∃ previous j, Trace k word previous ∧ LastMinimum previous j ∧ result = flip previous j

theorem trace_source_unique {n k : ℕ} {word other result : Fin n → Bool}
    (hw : Trace k word result) (ho : Trace k other result) : word = other := by
  induction k generalizing result with
  | zero => exact hw.trans ho.symm
  | succ k ih =>
    obtain ⟨x, i, hx, hi, he⟩ := hw
    obtain ⟨y, j, hy, hj, hf⟩ := ho
    have eq := flip_injective hi hj (he.symm.trans hf)
    subst y
    exact ih hx hy

theorem trace_exists {n : ℕ} (word : Fin n → Bool) (r : ℕ) (m : ℤ)
    (minimum : ∀ i ≤ n, m ≤ height word i)
    (attained : ∃ i ≤ n, height word i = m)
    (enough : m + r ≤ height word n) :
    ∃ result, Trace r word result ∧ height result n = height word n - 2 * r ∧
      (∀ i ≤ n, m - r ≤ height result i) ∧ ∃ i ≤ n, height result i = m - r := by
  induction r with
  | zero => exact ⟨word, rfl, by simp, by simpa using minimum, by simpa using attained⟩
  | succ r ih =>
    obtain ⟨previous, htrace, hend, hmin, i, hi, hiEq⟩ := ih (by omega)
    obtain ⟨j, hj⟩ := lastMinimum_exists previous ⟨i, hi, by omega⟩
    have hlast : height previous j.val = m - r := by
      apply le_antisymm
      · exact (hj.1 i hi).trans_eq hiEq
      · exact hmin j.val (by omega)
    obtain ⟨hnext, hnextMin, _⟩ := firstMinimum_after_flip hj
    have hval : height (flip previous j) (j.val + 1) = m - (r + 1 : ℕ) := by
      rw [hnext, hlast]
      omega
    refine ⟨flip previous j, ⟨previous, j, htrace, hj, rfl⟩, ?_, ?_, ⟨j.val + 1, by omega, hval⟩⟩
    · rw [height_flip (lastMinimum_zero hj), if_pos j.isLt, hend]
      omega
    · intro k hk
      rw [← hval]
      exact hnextMin k hk

def zeros {n : ℕ} (word : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => word i = false).card

theorem height_final {n : ℕ} (word : Fin n → Bool) : height word n = 2 * (zeros word : ℤ) - n := by
  classical
  have hall : (Finset.univ.filter fun i : Fin n => i.val < n) = Finset.univ := by
    ext i
    simp
  have hstep (i : Fin n) : (if word i then (-1 : ℤ) else 1) =
      2 * (if word i = false then 1 else 0) - 1 := by
    cases word i <;> simp
  unfold height
  rw [hall, Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_filter]
  simp [zeros]

theorem reflect_zeros {n : ℕ} (word : Fin n → Bool) (lower : n ≤ 2 * zeros word) :
    ∃ result, Trace (2 * zeros word - n) word result ∧ zeros result = n - zeros word := by
  let indices := Finset.range (n + 1)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image indices (height word) ⟨0, by simp [indices]⟩
  let m := height word i
  have mmin (j : ℕ) (hj : j ≤ n) : m ≤ height word j :=
    hmin j (by simpa [indices, Nat.lt_succ_iff] using hj)
  have mnonpos : m ≤ 0 := by simpa [height] using mmin 0 (Nat.zero_le n)
  have enough : m + ((2 * zeros word - n : ℕ) : ℤ) ≤ height word n := by
    rw [height_final]
    omega
  obtain ⟨result, htrace, hend, _⟩ := trace_exists word (2 * zeros word - n) m mmin
    ⟨i, by simpa [indices, Nat.lt_succ_iff] using hi, rfl⟩ enough
  refine ⟨result, htrace, ?_⟩
  rw [height_final, height_final] at hend
  have hz : zeros word ≤ n := by
    simpa [zeros] using Finset.card_filter_le
      (Finset.univ : Finset (Fin n)) (fun i => word i = false)
  omega

end WalkReflection

namespace PinnedGeometry

open TwoMarkGeometry

/-- Read left of the pivot in descending order and the rest in ascending order. -/
private def orient {n : ℕ} (p i : Fin n) : Fin n :=
  ⟨if i.val < p.val then p.val - (i.val + 1) else i.val, by
    have hp := p.isLt
    have hi := i.isLt
    split_ifs <;> omega⟩

private theorem orient_val {n : ℕ} (p i : Fin n) : (orient p i).val =
    if i.val < p.val then p.val - (i.val + 1) else i.val := rfl

private theorem orient_twice {n : ℕ} (p i : Fin n) : orient p (orient p i) = i := by
  apply Fin.ext
  rw [orient_val, orient_val]
  split_ifs <;> omega

private theorem orient_pivot {n : ℕ} (p : Fin n) : orient p p = p := by
  apply Fin.ext
  simp [orient_val]

def unpinned {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => orient p i ∉ pins

private theorem mem_unpinned {n : ℕ} (pins : Finset (Fin n)) (p i : Fin n) :
    i ∈ unpinned pins p ↔ orient p i ∉ pins := by simp [unpinned]

private noncomputable def axis {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) :
    Fin (unpinned pins p).card ↪o Fin n := (unpinned pins p).orderEmbOfFin rfl

noncomputable def indexEquiv {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) :
    Fin (unpinned pins p).card ≃ {x : Fin n // x ∉ pins} :=
  ((unpinned pins p).orderIsoOfFin rfl).toEquiv.trans {
    toFun := fun i => ⟨orient p i.val, (mem_unpinned pins p i.val).mp i.property⟩
    invFun := fun x => ⟨orient p x.val,
      (mem_unpinned pins p (orient p x.val)).mpr (by simpa only [orient_twice] using x.property)⟩
    left_inv := fun _ => Subtype.ext (orient_twice _ _)
    right_inv := fun _ => Subtype.ext (orient_twice _ _) }

noncomputable def position {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (i : Fin (unpinned pins p).card) : Fin n := (indexEquiv pins p i).val

private theorem position_eq {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (i : Fin (unpinned pins p).card) : position pins p i = orient p (axis pins p i) := rfl

theorem position_free {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (i : Fin (unpinned pins p).card) : position pins p i ∉ pins :=
  (indexEquiv pins p i).property

end PinnedGeometry


namespace Mo491521Cyclic

open OMA.S_mo_491521

def cyclicJumps {n : ℕ} (word : Fin n → Fin 2) : ℕ :=
  ∑ i, if word i ≠ word (finRotate n i) then 1 else 0

theorem cyclicJumps_even {n : ℕ} (word : Fin n → Fin 2) : Even (cyclicJumps word) := by
  have local_difference : ∀ a b : Fin 2,
      (if a ≠ b then 1 else 0 : ZMod 2) = (b.val : ZMod 2) - (a.val : ZMod 2) := by decide
  have eq : ((cyclicJumps word : ℕ) : ZMod 2) = 0 := by
    unfold cyclicJumps
    push_cast
    simp only [local_difference, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate n) (fun i => (word i).val : Fin n → ZMod 2), sub_self]
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff (cyclicJumps word) 2).mp eq)

theorem cyclicJumps_eq {n : ℕ} (word : Fin (n + 1) → Fin 2) :
    cyclicJumps word = jumps word + if word (Fin.last n) ≠ word 0 then 1 else 0 := by
  have forward (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  unfold cyclicJumps jumps
  rw [Fin.sum_univ_castSucc, finRotate_last, Finset.card_filter, Fin.sum_univ_castSucc]
  have last : ¬∃ j : Fin (n + 1), j.val = (Fin.last n).val + 1 ∧ word (Fin.last n) ≠ word j := by
    rintro ⟨j, h, _⟩
    have := j.isLt
    simp at h
    omega
  simp only [last, if_false, add_zero, forward]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  constructor
  · intro differs
    exact ⟨i.succ, rfl, differs⟩
  · rintro ⟨j, h, differs⟩
    exact (show j = i.succ from Fin.ext h) ▸ differs

theorem jumps_le_iff_even {n k : ℕ} (word : Fin (n + 1) → Fin 2) (hk : Even k) :
    jumps word ≤ k ↔ cyclicJumps word ≤ k := by
  rw [cyclicJumps_eq]
  have even := cyclicJumps_even word
  rw [cyclicJumps_eq] at even
  obtain ⟨u, hu⟩ := even
  obtain ⟨v, hv⟩ := hk
  split_ifs at hu ⊢ <;> omega

def Neighbor {n : ℕ} (p q : Fin n) : Prop := finRotate n p = q ∨ finRotate n q = p

theorem cyclicJumps_update_le {n : ℕ} (word : Fin n → Fin 2) {p q : Fin n}
    (adj : Neighbor p q) (zero : word p = 0) (one : word q = 1) :
    cyclicJumps (Function.update word p 1) ≤ cyclicJumps word := by
  let new := Function.update word p 1
  let rotate := finRotate n
  let oldEdges := Finset.univ.filter (fun i : Fin n => word i ≠ word (rotate i))
  let newEdges := Finset.univ.filter (fun i : Fin n => new i ≠ new (rotate i))
  have count (w : Fin n → Fin 2) :
      cyclicJumps w = (Finset.univ.filter fun i => w i ≠ w (rotate i)).card := by
    rw [cyclicJumps, Finset.card_filter]
  change cyclicJumps new ≤ cyclicJumps word
  rw [count, count]
  change newEdges.card ≤ oldEdges.card
  have pq : p ≠ q := by
    intro same
    subst q
    rw [zero] at one
    contradiction
  obtain ⟨a, edge⟩ : ∃ a : Fin n, (a = p ∧ rotate a = q) ∨ (a = q ∧ rotate a = p) := by
    rcases adj with h | h
    · exact ⟨p, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨q, Or.inr ⟨rfl, h⟩⟩
  have aOld : a ∈ oldEdges := by
    rcases edge with ⟨rfl, eq⟩ | ⟨rfl, eq⟩
    · simp [oldEdges, eq, zero, one]
    · simp [oldEdges, eq, zero, one]
  have gone : a ∉ newEdges := by
    rcases edge with ⟨rfl, eq⟩ | ⟨rfl, eq⟩
    · simp [newEdges, eq, new, pq.symm, one]
    · simp [newEdges, eq, new, pq.symm, one]
  have incident {x : Fin n} (hx : x ∈ newEdges) (ho : x ∉ oldEdges) : x = p ∨ rotate x = p := by
    by_contra! h
    have differs := (Finset.mem_filter.mp hx).2
    exact ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [new, h.1, h.2] using differs⟩)
  let f (x : Fin n) := if x ∈ oldEdges then x else a
  apply Finset.card_le_card_of_injOn f
  · intro x _
    by_cases h : x ∈ oldEdges <;> simp [f, h, aOld]
  · intro x hx y hy eq
    have hxne : x ≠ a := fun h => gone (h ▸ hx)
    have hyne : y ≠ a := fun h => gone (h ▸ hy)
    by_cases xOld : x ∈ oldEdges <;> by_cases yOld : y ∈ oldEdges
    · simpa [f, xOld, yOld] using eq
    · exact False.elim (hxne (by simpa [f, xOld, yOld] using eq))
    · exact False.elim (hyne (by simpa [f, xOld, yOld] using eq.symm))
    · rcases incident hx xOld with rfl | xp <;> rcases incident hy yOld with rfl | yp
      · rfl
      · rcases edge with ⟨ha, _⟩ | ⟨_, ha⟩
        · exact False.elim (hxne ha.symm)
        · exact False.elim (hyne (rotate.injective (yp.trans ha.symm)))
      · rcases edge with ⟨ha, _⟩ | ⟨_, ha⟩
        · exact False.elim (hyne ha.symm)
        · exact False.elim (hxne (rotate.injective (xp.trans ha.symm)))
      · exact rotate.injective (xp.trans yp.symm)

end Mo491521Cyclic

namespace AnchoredCyclicReflection

open Mo491521Cyclic WalkReflection

abbrev Free {n : ℕ} (pins : Finset (Fin n)) := {i : Fin n // i ∉ pins}

def Anchored {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue : Fin n → Fin 2) : Prop :=
  ∀ j, (∃ i ∈ pins, pinValue i = 1 ∧ Neighbor i (e j).val) ∨
    ∃ i : Fin L, i.val + 1 = j.val ∧ Neighbor (e i).val (e j).val

def encode {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (word : Fin n → Fin 2) (i : Fin L) : Bool := decide (word (e i).val = 1)

private def decode {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue : Fin n → Fin 2) (bits : Fin L → Bool) (x : Fin n) : Fin 2 :=
  if h : x ∉ pins then if bits (e.symm ⟨x, h⟩) then 1 else 0 else pinValue x

private theorem decode_pin {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue : Fin n → Fin 2) (bits : Fin L → Bool) {x : Fin n} (h : x ∈ pins) :
    decode e pinValue bits x = pinValue x := by simp [decode, h]

private theorem decode_free {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue : Fin n → Fin 2) (bits : Fin L → Bool) (i : Fin L) :
    decode e pinValue bits (e i).val = (if bits i then 1 else 0) := by
  unfold decode
  rw [dif_pos (e i).property]
  exact congrArg (fun x => if bits x then (1 : Fin 2) else 0) (e.symm_apply_apply i)

private theorem encode_decode {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue : Fin n → Fin 2) (bits : Fin L → Bool) : encode e (decode e pinValue bits) = bits := by
  funext i
  unfold encode
  rw [decode_free]
  cases bits i <;> decide

private theorem word_ext {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    {u v : Fin n → Fin 2} (on : ∀ x ∈ pins, u x = v x)
    (off : ∀ i, u (e i).val = v (e i).val) : u = v := by
  funext x
  by_cases hx : x ∈ pins
  · exact on x hx
  have eq : (e (e.symm ⟨x, hx⟩)).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  simpa only [eq] using off (e.symm ⟨x, hx⟩)

private theorem decode_encode {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue word : Fin n → Fin 2) (on : ∀ x ∈ pins, word x = pinValue x) :
    decode e pinValue (encode e word) = word := by
  refine word_ext e (fun x hx => (decode_pin e pinValue _ hx).trans (on x hx).symm) fun i => ?_
  rw [decode_free]
  unfold encode
  generalize word (e i).val = a
  exact (show ∀ a : Fin 2, (if decide (a = 1) then 1 else 0) = a by decide) a

private theorem decode_flip {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue : Fin n → Fin 2) (bits : Fin L → Bool) (j : Fin L) :
    decode e pinValue (WalkReflection.flip bits j) =
      Function.update (decode e pinValue bits) (e j).val 1 := by
  apply word_ext e
  · intro x hx
    have hne : x ≠ (e j).val := fun eq => (e j).property (eq ▸ hx)
    rw [Function.update_of_ne hne, decode_pin e pinValue _ hx, decode_pin e pinValue _ hx]
  · intro i
    by_cases h : i = j
    · subst i
      simp [decode_free, WalkReflection.flip]
    · have hpos : (e i).val ≠ (e j).val := fun eq => h (e.injective (Subtype.ext eq))
      simp only [Function.update_of_ne hpos, decode_free, WalkReflection.flip, Function.update_of_ne h]

private theorem jumps_flip_le {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue : Fin n → Fin 2) (layout : Anchored e pinValue)
    {bits : Fin L → Bool} {j : Fin L} (minimum : LastMinimum bits j) :
    cyclicJumps (decode e pinValue (WalkReflection.flip bits j)) ≤ cyclicJumps (decode e pinValue bits) := by
  rw [decode_flip]
  have zero : decode e pinValue bits (e j).val = 0 := by
    simp [decode_free, lastMinimum_zero minimum]
  rcases layout j with ⟨i, hi, one, adj⟩ | ⟨i, step, adj⟩
  · exact cyclicJumps_update_le _ (Or.symm adj) zero ((decode_pin e pinValue _ hi).trans one)
  · exact cyclicJumps_update_le _ (Or.symm adj) zero (by simp [decode_free, predecessor_one step minimum])

private theorem trace_jumps_le {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue : Fin n → Fin 2) (layout : Anchored e pinValue)
    {r : ℕ} {u v : Fin L → Bool} (trace : Trace r u v) :
    cyclicJumps (decode e pinValue v) ≤ cyclicJumps (decode e pinValue u) := by
  induction r generalizing v with
  | zero =>
    change u = v at trace
    subst v
    rfl
  | succ r ih =>
    obtain ⟨previous, j, htrace, minimum, rfl⟩ := trace
    exact (jumps_flip_le e pinValue layout minimum).trans (ih htrace)

/-- Reflect the free zero count with the fixed bits on the pins. The reflection
certificate allows the source to be recovered from the output. -/
theorem reflect_word {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (pinValue word : Fin n → Fin 2) (layout : Anchored e pinValue)
    (fixed : ∀ i ∈ pins, word i = pinValue i) (enough : L ≤ 2 * zeros (encode e word)) :
    ∃ result : Fin n → Fin 2, (∀ i ∈ pins, result i = pinValue i) ∧ cyclicJumps result ≤ cyclicJumps word ∧
      zeros (encode e result) = L - zeros (encode e word) ∧
      Trace (2 * zeros (encode e word) - L) (encode e word) (encode e result) := by
  obtain ⟨bits, trace, rank⟩ := reflect_zeros (encode e word) enough
  refine ⟨decode e pinValue bits, fun _ => decode_pin e pinValue bits, ?_, ?_, ?_⟩
  · simpa only [decode_encode e pinValue word fixed] using trace_jumps_le e pinValue layout trace
  · simpa only [encode_decode] using rank
  · simpa only [encode_decode] using trace

theorem reflection_source_unique {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    {pinValue u v result : Fin n → Fin 2} (uFixed : ∀ i ∈ pins, u i = pinValue i)
    (vFixed : ∀ i ∈ pins, v i = pinValue i)
    (uRank : zeros (encode e result) = L - zeros (encode e u))
    (vRank : zeros (encode e result) = L - zeros (encode e v))
    (uTrace : Trace (2 * zeros (encode e u) - L) (encode e u) (encode e result))
    (vTrace : Trace (2 * zeros (encode e v) - L) (encode e v) (encode e result)) : u = v := by
  have bound (bits : Fin L → Bool) : zeros bits ≤ L := by
    simpa [zeros] using Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun i => bits i = false)
  have stepCount : 2 * zeros (encode e u) - L = 2 * zeros (encode e v) - L := by
    have := bound (encode e u)
    have := bound (encode e v)
    omega
  have uv := trace_source_unique uTrace (stepCount.symm ▸ vTrace)
  simpa only [decode_encode e pinValue u uFixed, decode_encode e pinValue v vFixed] using
    congrArg (decode e pinValue) uv

end AnchoredCyclicReflection

namespace PinnedGeometry

open TwoMarkGeometry

/-- In the order directed from a nonzero pivot, a pin at position zero is never
the predecessor of a free bit. -/
theorem position_predecessor_away_from_zero {n : ℕ} (pins : Finset (Fin n)) (p : Fin n)
    (hp : p ∈ pins) (pivot_ne : p.val ≠ 0) (j : Fin (unpinned pins p).card) :
    (∃ x ∈ pins, x.val ≠ 0 ∧ Neighbor x (position pins p j)) ∨
      ∃ i : Fin (unpinned pins p).card, i.val + 1 = j.val ∧
        Neighbor (position pins p i) (position pins p j) := by
  let time := axis pins p j
  have htime : time ≠ p := fun h =>
    position_free pins p j (by
      simpa [position_eq, ← show time = axis pins p j from rfl, h, orient_pivot] using hp)
  have val_ne : time.val ≠ p.val := fun h => htime (Fin.ext h)
  have spatial : position pins p j = orient p time := rfl
  by_cases zero : time.val = 0
  · left
    refine ⟨p, hp, pivot_ne, ?_⟩
    rw [spatial, Neighbor, orient_val]
    split_ifs <;> omega
  let prev : Fin n := ⟨time.val - 1, by have := time.isLt; omega⟩
  have step : prev.val + 1 = time.val := by dsimp [prev]; omega
  have adj : Neighbor (orient p prev) (position pins p j) := by
    rw [spatial, Neighbor, orient_val, orient_val]
    split_ifs <;> omega
  by_cases pinned : orient p prev ∈ pins
  · left
    refine ⟨_, pinned, ?_, adj⟩
    rw [orient_val]
    split_ifs <;> omega
  right
  let i := ((unpinned pins p).orderIsoOfFin rfl).symm ⟨prev, (mem_unpinned pins p prev).mpr pinned⟩
  have axis_i : axis pins p i = prev :=
    congrArg Subtype.val (((unpinned pins p).orderIsoOfFin rfl).apply_symm_apply
      ⟨prev, (mem_unpinned pins p prev).mpr pinned⟩)
  have ilt : i < j := (axis pins p).lt_iff_lt.mp (by
    rw [axis_i]
    exact show prev.val < time.val by omega)
  have consecutive : i.val + 1 = j.val := by
    have lt : i.val < j.val := ilt
    by_contra h
    let mid : Fin (unpinned pins p).card := ⟨i.val + 1, by have := j.isLt; omega⟩
    have left := (axis pins p).strictMono (show i < mid from Nat.lt_succ_self _)
    have right := (axis pins p).strictMono (show mid < j from show i.val + 1 < j.val by omega)
    rw [axis_i] at left
    change prev.val < (axis pins p mid).val at left
    change (axis pins p mid).val < time.val at right
    omega
  exact ⟨i, consecutive, by simpa only [position_eq, axis_i] using adj⟩

end PinnedGeometry

namespace AnchoredCyclicReflection

private theorem cyclic_neighbor_of_linear {n : ℕ} {a b : Fin (n + 1)}
    (adj : TwoMarkGeometry.Neighbor a b) : Mo491521Cyclic.Neighbor a b := by
  rcases adj with h | h
  · left
    have ha : a.val < n := by have := b.isLt; omega
    rw [finRotate_of_lt ha]
    exact Fin.ext h
  · right
    have hb : b.val < n := by have := a.isLt; omega
    rw [finRotate_of_lt hb]
    exact Fin.ext h

theorem anchored_when_zero_first {n : ℕ} (pins : Finset (Fin (n + 1))) (p : Fin (n + 1))
    (hp : p ∈ pins) (pn : p.val ≠ 0) (values : Fin (n + 1) → Fin 2)
    (on : ∀ i ∈ pins, i.val ≠ 0 → values i = 1) :
    Anchored (PinnedGeometry.indexEquiv pins p) values := by
  intro j
  rcases PinnedGeometry.position_predecessor_away_from_zero pins p hp pn j with
    ⟨i, hi, ne, adj⟩ | ⟨i, step, adj⟩
  · exact Or.inl ⟨i, hi, on i hi ne, cyclic_neighbor_of_linear adj⟩
  · exact Or.inr ⟨i, step, cyclic_neighbor_of_linear adj⟩

end AnchoredCyclicReflection

namespace AnchoredMixed

open OMA.S_mo_491521 WalkReflection Mo491521Cyclic AnchoredCyclicReflection

private theorem bit_cases (a : Fin 2) : a = 0 ∨ a = 1 :=
  (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) a

private theorem zero_iff_ne_one (a : Fin 2) : a = 0 ↔ a ≠ 1 :=
  (show ∀ a : Fin 2, a = 0 ↔ a ≠ 1 by decide) a

private theorem one_iff_ne_zero (a : Fin 2) : a = 1 ↔ a ≠ 0 :=
  (show ∀ a : Fin 2, a = 1 ↔ a ≠ 0 by decide) a

private def pinValue {n : ℕ} (p i : Fin n) : Fin 2 := if i = p then 0 else 1

structure Plan {n : ℕ} (pins : Finset (Fin n)) (p : Fin n) where
  length : ℕ
  order : Fin length ≃ Free pins
  anchored : Anchored order (pinValue p)

theorem plan_exists {n : ℕ} (pins : Finset (Fin (n + 1))) {p q : Fin (n + 1)}
    (hq : q ∈ pins) (hne : q ≠ p) : Nonempty (Plan pins p) := by
  let shift : Equiv.Perm (Fin (n + 1)) := Equiv.addRight p
  have zero : shift 0 = p := by simp [shift]
  let shifted := Finset.univ.filter fun i => shift i ∈ pins
  have mem (i : Fin (n + 1)) : i ∈ shifted ↔ shift i ∈ pins := by simp [shifted]
  let pivot := shift.symm q
  have hp : pivot ∈ shifted := (mem pivot).mpr (by simpa [pivot] using hq)
  have pivotNe : pivot.val ≠ 0 := by
    intro eq
    have key : pivot = 0 := Fin.ext eq
    apply hne
    rw [← zero, ← key]
    exact (shift.apply_symm_apply _).symm
  let e := PinnedGeometry.indexEquiv shifted pivot
  let move : Free shifted ≃ Free pins := {
    toFun := fun i => ⟨shift i.val, fun h => i.property ((mem i.val).mpr h)⟩
    invFun := fun i => ⟨shift.symm i.val, fun h => i.property (by simpa using (mem _).mp h)⟩
    left_inv := fun i => Subtype.ext (shift.symm_apply_apply i.val)
    right_inv := fun i => Subtype.ext (shift.apply_symm_apply i.val) }
  have good : Anchored e (pinValue p ∘ shift) := by
    apply anchored_when_zero_first shifted pivot hp pivotNe
    intro i _ ne
    have h : shift i ≠ p := fun h => ne (congrArg Fin.val (shift.injective (h.trans zero.symm)))
    simp [pinValue, h]
  have commute (i : Fin (n + 1)) : shift (finRotate (n + 1) i) = finRotate (n + 1) (shift i) := by
    change (finRotate (n + 1) i) + p = finRotate (n + 1) (i + p)
    simp only [finRotate_apply]
    ac_rfl
  have moveAdj {i j : Fin (n + 1)} (a : Neighbor i j) : Neighbor (shift i) (shift j) := by
    rcases a with h | h
    · exact Or.inl ((commute i).symm.trans (congrArg shift h))
    · exact Or.inr ((commute j).symm.trans (congrArg shift h))
  refine ⟨⟨_, e.trans move, fun j => ?_⟩⟩
  rcases good j with ⟨i, hi, bit, adj⟩ | ⟨i, step, adj⟩
  · exact Or.inl ⟨shift i, (mem i).mp hi, bit, moveAdj adj⟩
  · exact Or.inr ⟨i, step, moveAdj adj⟩

private def freeZeros {n : ℕ} (pins : Finset (Fin n)) (word : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => i ∉ pins ∧ word i = 0).card

private def pinZeros {n : ℕ} (pins : Finset (Fin n)) (word : Fin n → Fin 2) : ℕ :=
  (pins.filter fun i => word i = 0).card

private theorem free_count {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins) :
    L + pins.card = n := by
  let f : Fin L ↪ Fin n := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have mapped : Finset.univ.map f = Finset.univ \ pins := by
    ext x
    simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ pins)
  rw [← mapped, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin] at h
  exact h

private theorem encode_zeros {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (word : Fin n → Fin 2) : zeros (encode e word) = freeZeros pins word := by
  let f : Fin L ↪ Fin n := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have binary (a : Fin 2) : (decide (a = 1) = false) ↔ a = 0 := by
    simpa using (zero_iff_ne_one a).symm
  have map_eq : (Finset.univ.filter fun i => encode e word i = false).map f =
      Finset.univ.filter (fun i => i ∉ pins ∧ word i = 0) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, encode, binary]
    constructor
    · rintro ⟨i, h, rfl⟩
      exact ⟨(e i).property, h⟩
    · intro hx
      let i := e.symm ⟨x, hx.1⟩
      have eq : (e i).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
      exact ⟨i, by rw [eq]; exact hx.2, eq⟩
  simpa only [Finset.card_map, zeros, freeZeros] using congrArg Finset.card map_eq

private theorem dist_split {n : ℕ} (pins : Finset (Fin n)) (word center : Fin n → Fin 2)
    (off : ∀ i ∉ pins, center i = 1) :
    hammingDist word center = freeZeros pins word + (pins.filter fun i => word i ≠ center i).card := by
  have div : Finset.univ.filter (fun i : Fin n => word i ≠ center i) =
      (Finset.univ.filter (fun i => i ∉ pins ∧ word i = 0)) ∪ (pins.filter fun i => word i ≠ center i) := by
    ext i
    by_cases h : i ∈ pins
    · simp [h]
    · simp [off i h, h, zero_iff_ne_one]
  have disjoint : Disjoint (Finset.univ.filter (fun i => i ∉ pins ∧ word i = 0))
      (pins.filter fun i => word i ≠ center i) := by
    rw [Finset.disjoint_left]
    intro i f p
    exact (Finset.mem_filter.mp f).2.1 (Finset.mem_filter.mp p).1
  rw [hammingDist, div, Finset.card_union_of_disjoint disjoint]
  rfl

private theorem dist_ones {n : ℕ} (pins : Finset (Fin n)) (word : Fin n → Fin 2) :
    hammingDist word (fun _ => 1) = freeZeros pins word + pinZeros pins word := by
  rw [dist_split pins word (fun _ => 1) (fun _ _ => rfl)]
  simp only [pinZeros, ← zero_iff_ne_one]

private theorem dist_center {n : ℕ} (pins : Finset (Fin n)) (word center : Fin n → Fin 2)
    (on : ∀ i ∈ pins, center i = 0) (off : ∀ i ∉ pins, center i = 1) :
    hammingDist word center = freeZeros pins word + (pins.card - pinZeros pins word) := by
  have pin_eq : (pins.filter fun i => word i ≠ center i) = pins.filter fun i => word i ≠ 0 := by
    apply Finset.filter_congr
    intro i hi
    rw [on i hi]
  rw [dist_split pins word center off, pin_eq]
  have h : pinZeros pins word + (pins.filter fun i => word i ≠ 0).card = pins.card :=
    Finset.card_filter_add_card_filter_not (s := pins) (fun i => word i = 0)
  rw [← h, Nat.add_sub_cancel_left]

private def complement {n : ℕ} (word : Fin n → Fin 2) : Fin n → Fin 2 := fun i => 1 - word i

private theorem complement_twice {n : ℕ} (word : Fin n → Fin 2) :
    complement (complement word) = word := by
  funext i
  exact (show ∀ a : Fin 2, 1 - (1 - a) = a by decide) (word i)

private theorem complement_jumps {n : ℕ} (word : Fin n → Fin 2) :
    cyclicJumps (complement word) = cyclicJumps word := by
  have different : ∀ a b : Fin 2, 1 - a ≠ 1 - b ↔ a ≠ b := by decide
  simp only [cyclicJumps, complement, different]

private theorem complement_rank {n L : ℕ} {pins : Finset (Fin n)} (e : Fin L ≃ Free pins)
    (word : Fin n → Fin 2) : zeros (encode e (complement word)) + zeros (encode e word) = L := by
  have opposite : ∀ a : Fin 2, (decide (1 - a = 1) = false) ↔ ¬ (decide (a = 1) = false) := by decide
  have filter_eq :
      (Finset.univ.filter fun i => encode e (complement word) i = false) =
        Finset.univ.filter fun i => ¬(encode e word i = false) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact opposite (word (e i).val)
  rw [zeros, zeros, filter_eq, add_comm, Finset.card_filter_add_card_filter_not]
  simp

private def Output {n : ℕ} {pins : Finset (Fin n)} {p : Fin n} (plan : Plan pins p)
    (d : ℕ) (u v : Fin n → Fin 2) : Prop :=
  (∀ i ∈ pins, v i = pinValue p i) ∧ cyclicJumps v ≤ cyclicJumps (complement u) ∧
    (if zeros (encode plan.order (complement u)) + 1 ≤ d then v = complement u else
      zeros (encode plan.order v) = plan.length - zeros (encode plan.order (complement u)) ∧
      Trace (2 * zeros (encode plan.order (complement u)) - plan.length)
        (encode plan.order (complement u)) (encode plan.order v))

private theorem output_exists {n : ℕ} {pins : Finset (Fin n)} {p : Fin n} (plan : Plan pins p)
    (d : ℕ) (u : Fin n → Fin 2) (fixed : ∀ i ∈ pins, complement u i = pinValue p i)
    (near : freeZeros pins u + 1 ≤ d) : ∃ v, Output plan d u v := by
  have sum := complement_rank plan.order u
  rw [encode_zeros plan.order u] at sum
  by_cases keep : zeros (encode plan.order (complement u)) + 1 ≤ d
  · exact ⟨complement u, fixed, le_rfl, by rw [if_pos keep]⟩
  obtain ⟨v, on, jump, rank, cert⟩ := reflect_word plan.order (pinValue p)
    (complement u) plan.anchored fixed (by omega)
  exact ⟨v, on, jump, by rw [if_neg keep]; exact ⟨rank, cert⟩⟩

private theorem output_rank {n : ℕ} {pins : Finset (Fin n)} {p : Fin n} (plan : Plan pins p)
    {d : ℕ} {u v : Fin n → Fin 2} (h : Output plan d u v) :
    freeZeros pins v = if freeZeros pins (complement u) + 1 ≤ d
      then freeZeros pins (complement u) else freeZeros pins u := by
  have hs := complement_rank plan.order u
  obtain ⟨_, _, out⟩ := h
  by_cases keep : zeros (encode plan.order (complement u)) + 1 ≤ d
  · rw [if_pos keep] at out
    rw [← encode_zeros plan.order (complement u), if_pos keep, out, encode_zeros]
  · rw [if_neg keep] at out
    rw [← encode_zeros plan.order (complement u), if_neg keep,
      ← encode_zeros plan.order v, out.1, ← encode_zeros plan.order u]
    omega

private theorem output_unique {n : ℕ} {pins : Finset (Fin n)} {p : Fin n} (plan : Plan pins p)
    {d : ℕ} {u w v : Fin n → Fin 2} (uFixed : ∀ i ∈ pins, complement u i = pinValue p i)
    (wFixed : ∀ i ∈ pins, complement w i = pinValue p i)
    (uNear : freeZeros pins u + 1 ≤ d) (wNear : freeZeros pins w + 1 ≤ d)
    (hu : Output plan d u v) (hw : Output plan d w v) : u = w := by
  have significant (x : Fin n → Fin 2) (h : Output plan d x v) (near : freeZeros pins x + 1 ≤ d) :
      zeros (encode plan.order (complement x)) + 1 ≤ d ↔
        plan.length + 1 ≤ d + zeros (encode plan.order v) := by
    have sum := complement_rank plan.order x
    rw [← encode_zeros plan.order x] at near
    obtain ⟨_, _, cert⟩ := h
    by_cases keep : zeros (encode plan.order (complement x)) + 1 ≤ d
    · rw [if_pos keep] at cert
      rw [cert]
      simp only [keep, true_iff]
      omega
    · rw [if_neg keep] at cert
      rw [cert.1]
      simp only [keep, false_iff]
      omega
  have branches : zeros (encode plan.order (complement u)) + 1 ≤ d ↔
      zeros (encode plan.order (complement w)) + 1 ≤ d :=
    (significant u hu uNear).trans (significant w hw wNear).symm
  obtain ⟨_, _, ru⟩ := hu
  obtain ⟨_, _, rw'⟩ := hw
  have eq : complement u = complement w := by
    by_cases keep : zeros (encode plan.order (complement u)) + 1 ≤ d
    · rw [if_pos keep] at ru
      rw [if_pos (branches.mp keep)] at rw'
      exact ru.symm.trans rw'
    · rw [if_neg keep] at ru
      rw [if_neg (keep ∘ branches.mpr)] at rw'
      exact reflection_source_unique plan.order uFixed wFixed ru.1 rw'.1 ru.2 rw'.2
  simpa only [complement_twice] using congrArg complement eq

theorem mixed_le {n k d : ℕ} (y : Fin (n + 1) → Fin 2) (small : 2 * d + 1 < n + 1)
    (even : Even k) (marks : hammingDist y (fun _ => 1) = 3 ∨ hammingDist y (fun _ => 1) = 4) :
    let uniform (x : Fin (n + 1) → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x y ≤ d
    let constant := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d
    (((marked \ constant).filter fun x => ¬ uniform x).card) ≤
      (((constant \ marked).filter fun x => ¬ uniform x).card) := by
  classical
  let pins := Finset.univ.filter fun i : Fin (n + 1) => y i = 0
  have pin (i : Fin (n + 1)) : i ∈ pins ↔ y i = 0 := by simp [pins]
  have off (i : Fin (n + 1)) (h : i ∉ pins) : y i = 1 :=
    (bit_cases (y i)).resolve_left fun eq => h ((pin i).mpr eq)
  have mk : pins.card = 3 ∨ pins.card = 4 := by
    simpa [hammingDist, pins, ← zero_iff_ne_one] using marks
  have distinct (p : Fin (n + 1)) : ∃ q ∈ pins, q ≠ p := by
    have many : 1 < pins.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp many
    by_cases h : a = p
    · exact ⟨b, hb, fun eq => hab (h.trans eq.symm)⟩
    · exact ⟨a, ha, h⟩
  let plan (p : Fin (n + 1)) : Plan pins p := Classical.choice (by
    obtain ⟨q, hq, ne⟩ := distinct p
    exact plan_exists pins hq ne)
  let uniform (x : Fin (n + 1) → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
  let marked := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x y ≤ d
  let background := Finset.univ.filter fun x : Fin (n + 1) → Fin 2 =>
    jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d
  let lost := (marked \ background).filter fun x => ¬ uniform x
  let gained := (background \ marked).filter fun x => ¬ uniform x
  change lost.card ≤ gained.card
  have marked_mem (x : Fin (n + 1) → Fin 2) : x ∈ marked ↔ jumps x ≤ k ∧ hammingDist x y ≤ d := by
    simp [marked]
  have bg_mem (x : Fin (n + 1) → Fin 2) :
      x ∈ background ↔ jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d := by simp [background]
  have lost_data (u : Fin (n + 1) → Fin 2) (hu : u ∈ lost) :
      ∃ p ∈ pins, (∀ i ∈ pins, complement u i = pinValue p i) ∧ jumps u ≤ k ∧
        freeZeros pins u + 1 ≤ d ∧ d < freeZeros pins u + (pins.card - 1) := by
    obtain ⟨exclusive, nonuniform⟩ := Finset.mem_filter.mp hu
    obtain ⟨source, ntarget⟩ := Finset.mem_sdiff.mp exclusive
    obtain ⟨hj, near⟩ := (marked_mem u).mp source
    have far : d < hammingDist u (fun _ => 1) :=
      Nat.lt_of_not_ge (fun h => ntarget ((bg_mem u).mpr ⟨hj, h⟩))
    rw [dist_center pins u y (fun i => (pin i).mp) off] at near
    rw [dist_ones pins u] at far
    let positive := pins.filter fun i => u i = 1
    have count : pinZeros pins u + positive.card = pins.card := by
      simpa only [pinZeros, positive, ← one_iff_ne_zero] using
        Finset.card_filter_add_card_filter_not (s := pins) (fun i => u i = 0)
    have pos : 0 < positive.card := by
      apply Finset.card_pos.mpr
      by_contra no
      apply nonuniform
      intro i j hi hj'
      have allZero (x : Fin (n + 1)) (hx : y x = 0) : u x = 0 :=
        (bit_cases (u x)).resolve_right fun h => no ⟨x, Finset.mem_filter.mpr ⟨(pin x).mpr hx, h⟩⟩
      exact (allZero i hi).trans (allZero j hj').symm
    have singleton : positive.card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp singleton
    have atP : p ∈ positive := by rw [hp]; simp
    obtain ⟨pPin, pOne⟩ := Finset.mem_filter.mp atP
    refine ⟨p, pPin, ?_, hj, by omega, by omega⟩
    intro i hi
    by_cases ie : i = p
    · subst i
      simp [pinValue, complement, pOne]
    · have hzero : u i = 0 := (bit_cases (u i)).resolve_right fun h => by
        have mem : i ∈ positive := Finset.mem_filter.mpr ⟨hi, h⟩
        rw [hp, Finset.mem_singleton] at mem
        exact ie mem
      simp [pinValue, complement, ie, hzero]
  let tag (u : Fin (n + 1) → Fin 2) (hu : u ∈ lost) := Classical.choose (lost_data u hu)
  have tag_spec (u : Fin (n + 1) → Fin 2) (hu : u ∈ lost) :=
    Classical.choose_spec (lost_data u hu)
  have image_exists (u : Fin (n + 1) → Fin 2) (hu : u ∈ lost) :
      ∃ v ∈ gained, Output (plan (tag u hu)) d u v := by
    obtain ⟨hp, fixed, jumpU, near, far⟩ := tag_spec u hu
    let p := tag u hu
    change p ∈ pins at hp
    change ∀ i ∈ pins, complement u i = pinValue p i at fixed
    obtain ⟨v, hv⟩ := output_exists (plan p) d u fixed near
    have rank := output_rank (plan p) hv
    have len := free_count (plan p).order
    have sum := complement_rank (plan p).order u
    rw [encode_zeros, encode_zeros] at sum
    have vPin : pinZeros pins v = 1 := by
      have singleton : (pins.filter fun i => v i = 0) = {p} := by
        ext i
        by_cases ie : i = p
        · subst i
          simp only [Finset.mem_filter, Finset.mem_singleton, iff_true]
          exact ⟨hp, by simpa [pinValue] using hv.1 p hp⟩
        · by_cases hi : i ∈ pins
          · simp [hi, ie, hv.1 i hi, pinValue]
          · simp [hi, ie]
      simp [pinZeros, singleton]
    have djump : jumps v ≤ k := by
      apply (jumps_le_iff_even v even).mpr
      exact hv.2.1.trans ((complement_jumps u).symm ▸ (jumps_le_iff_even u even).mp jumpU)
    have dOne : hammingDist v (fun _ => 1) ≤ d := by
      rw [dist_ones, vPin, rank]
      split_ifs <;> omega
    have dY : d < hammingDist v y := by
      rw [dist_center pins v y (fun i => (pin i).mp) off, vPin, rank]
      split_ifs <;> omega
    have different : ¬ uniform v := by
      obtain ⟨q, hq, ne⟩ := distinct p
      intro same
      have key := same p q ((pin p).mp hp) ((pin q).mp hq)
      simp [hv.1 p hp, hv.1 q hq, pinValue, ne] at key
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(bg_mem _).mpr ⟨djump, dOne⟩,
      fun h => (Nat.not_le_of_lt dY) ((marked_mem _).mp h).2⟩, different⟩, hv⟩
  let image (u : Fin (n + 1) → Fin 2) (hu : u ∈ lost) := Classical.choose (image_exists u hu)
  have image_spec (u : Fin (n + 1) → Fin 2) (hu : u ∈ lost) :
      image u hu ∈ gained ∧ Output (plan (tag u hu)) d u (image u hu) :=
    Classical.choose_spec (image_exists u hu)
  let f (u : Fin (n + 1) → Fin 2) := if hu : u ∈ lost then image u hu else u
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    change u ∈ lost at hu
    simpa [f, hu] using (image_spec u hu).1
  · intro u hu w hw eq
    change u ∈ lost at hu
    change w ∈ lost at hw
    have he : image u hu = image w hw := by simpa [f, hu, hw] using eq
    have outU := (image_spec u hu).2
    have outW := (image_spec w hw).2
    rw [← he] at outW
    have sameTag : tag u hu = tag w hw := by
      have h := (outU.1 (tag u hu) (tag_spec u hu).1).symm.trans
        (outW.1 (tag u hu) (tag_spec u hu).1)
      by_contra ne
      simp [pinValue, ne] at h
    have nearU := (tag_spec u hu).2.2.2.1
    have nearW := (tag_spec w hw).2.2.2.1
    have fixedU := (tag_spec u hu).2.1
    have fixedW := (tag_spec w hw).2.1
    change ∀ i ∈ pins, complement w i = pinValue (tag w hw) i at fixedW
    rw [← sameTag] at outW fixedW
    exact output_unique (plan (tag u hu)) fixedU fixedW nearU nearW outU outW

end AnchoredMixed

end Mo491521EvenMixed

theorem OMA.solution : OMA.R_mo_491521_R4_H3_R2.H1 := by
  intro n k d y _ small even marks
  cases n with
  | zero => omega
  | succ n => exact Mo491521EvenMixed.AnchoredMixed.mixed_le y small even marks

