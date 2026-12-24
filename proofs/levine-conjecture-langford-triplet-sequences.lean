import OMAStatements.S_levine_conjecture_langford_triplet_sequences

namespace OMA.S_levine_conjecture_langford_triplet_sequences

abbrev Hits {n : ℕ} (a : Fin n → ℕ) (j : Fin n) (i : ℕ) : Prop :=
  i = a j ∨ i = a j + (j.val + 2) ∨ i = a j + 2 * (j.val + 2)

abbrev IsCover (n : ℕ) (a : Fin n → ℕ) : Prop :=
  (∀ j, a j + 2 * (j.val + 2) < 3 * n) ∧
  ∀ i : Fin (3 * n), ∃ j : Fin n, Hits a j i.val ∧ ∀ k : Fin n, Hits a k i.val → k = j

private theorem sorted_three {m : ℕ} (s : Fin m → ℕ) (j : ℕ)
    (hc : (Finset.univ.filter (fun i => s i = j)).card = 3) :
    ∃ x y z : Fin m, x < y ∧ y < z ∧ ∀ i, s i = j ↔ i = x ∨ i = y ∨ i = z := by
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp hc
  have hs (i : Fin m) : s i = j ↔ i = a ∨ i = b ∨ i = c := by
    have h := congrArg (fun t : Finset (Fin m) => i ∈ t) he
    simpa using Iff.of_eq h
  have ht : (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨
      (b < c ∧ c < a) ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by omega
  rcases ht with h | h | h | h | h | h
  · exact ⟨a, b, c, h.1, h.2, hs⟩
  · exact ⟨a, c, b, h.1, h.2, fun i => (hs i).trans (by omega)⟩
  · exact ⟨b, a, c, h.1, h.2, fun i => (hs i).trans (by omega)⟩
  · exact ⟨b, c, a, h.1, h.2, fun i => (hs i).trans (by omega)⟩
  · exact ⟨c, a, b, h.1, h.2, fun i => (hs i).trans (by omega)⟩
  · exact ⟨c, b, a, h.1, h.2, fun i => (hs i).trans (by omega)⟩

theorem fiber_iff {m : ℕ} (s : Fin m → ℕ) (j : ℕ) :
    ((Finset.univ.filter (fun i => s i = j)).card = 3 ∧
      ∀ p q : Fin m, p < q → s p = j → s q = j →
        (∀ r : Fin m, p < r → r < q → s r ≠ j) → (q : ℕ) = (p : ℕ) + j + 1) ↔
    ∃ a : ℕ, a + 2 * (j + 1) < m ∧
      ∀ i : Fin m, s i = j ↔ i.val = a ∨ i.val = a + (j + 1) ∨
        i.val = a + 2 * (j + 1) := by
  constructor
  · rintro ⟨hc, hd⟩
    obtain ⟨x, y, z, hxy, hyz, hs⟩ := sorted_three s j hc
    have hx := (hs x).mpr (.inl rfl)
    have hy := (hs y).mpr (.inr (.inl rfl))
    have hz := (hs z).mpr (.inr (.inr rfl))
    have d₁ := hd x y hxy hx hy (by
      intro r hr₁ hr₂ hr
      have := (hs r).mp hr
      omega)
    have d₂ := hd y z hyz hy hz (by
      intro r hr₁ hr₂ hr
      have := (hs r).mp hr
      omega)
    exact ⟨x.val, by omega, fun i => (hs i).trans (by omega)⟩
  · rintro ⟨a, ha, hs⟩
    let x : Fin m := ⟨a, by omega⟩
    let y : Fin m := ⟨a + (j + 1), by omega⟩
    let z : Fin m := ⟨a + 2 * (j + 1), ha⟩
    have hx : x.val = a := rfl
    have hy : y.val = a + (j + 1) := rfl
    have hz : z.val = a + 2 * (j + 1) := rfl
    constructor
    · refine Finset.card_eq_three.mpr ⟨x, y, z, by omega, by omega, by omega, ?_⟩
      apply Finset.ext
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact (hs i).trans (by omega)
    · intro p q hpq hp hq hgap
      have hp' := (hs p).mp hp
      have hq' := (hs q).mp hq
      have hm : ¬(p < y ∧ y < q) := fun h =>
        hgap y h.1 h.2 ((hs y).mpr (.inr (.inl hy)))
      omega

theorem word_to_cover {n : ℕ} {s : Fin (3 * n) → ℕ} (hs : IsLangfordTriplet n s) :
    ∃ a : Fin n → ℕ, IsCover n a := by
  have h (j : Fin n) := (fiber_iff s (j.val + 1)).mp
    (hs.2 _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  let a := fun j => Classical.choose (h j)
  have ha (j : Fin n) := Classical.choose_spec (h j)
  have he (j : Fin n) (i : Fin (3 * n)) : s i = j.val + 1 ↔ Hits a j i.val :=
    (ha j).2 i
  refine ⟨a, fun j => (ha j).1, ?_⟩
  intro i
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hs.1 i)
  let j : Fin n := ⟨s i - 1, by omega⟩
  have hj : s i = j.val + 1 := by
    change s i = s i - 1 + 1
    omega
  refine ⟨j, (he j i).mp hj, ?_⟩
  intro k hk
  exact Fin.ext (Nat.add_right_cancel (((he k i).mpr hk).symm.trans hj))

theorem cover_to_word {n : ℕ} {a : Fin n → ℕ} (h : IsCover n a) :
    ∃ s : Fin (3 * n) → ℕ, IsLangfordTriplet n s := by
  let f := fun i => Classical.choose (h.2 i)
  have hf (i : Fin (3 * n)) : Hits a (f i) i.val ∧
      ∀ k : Fin n, Hits a k i.val → k = f i := Classical.choose_spec (h.2 i)
  refine ⟨fun i => (f i).val + 1,
    fun i => Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (f i).isLt⟩, ?_⟩
  intro j hj
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
  let k : Fin n := ⟨j - 1, by omega⟩
  have he : k.val + 1 = j := by
    change j - 1 + 1 = j
    omega
  rw [← he]
  apply (fiber_iff _ _).mpr
  refine ⟨a k, h.1 k, ?_⟩
  intro i
  change (f i).val + 1 = k.val + 1 ↔ Hits a k i.val
  constructor
  · intro hi
    have hk : f i = k := Fin.ext (Nat.add_right_cancel hi)
    rw [← hk]
    exact (hf i).1
  · intro hi
    rw [(hf i).2 k hi]

theorem exact_cover_iff (n : ℕ) :
    (∃ s : Fin (3 * n) → ℕ, IsLangfordTriplet n s) ↔ (∃ a : Fin n → ℕ, IsCover n a) :=
  ⟨fun ⟨_, hs⟩ => word_to_cover hs, fun ⟨_, ha⟩ => cover_to_word ha⟩

end OMA.S_levine_conjecture_langford_triplet_sequences

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Crossing

variable {n m : ℕ}

private def pack (j : Fin n) (b : Fin 3) : Fin (3 * n) := ⟨3 * j.val + b.val, by omega⟩
private def block (z : Fin (3 * n)) : Fin n := ⟨z.val / 3, by omega⟩
private def positionSlot (z : Fin (3 * n)) : Fin 3 := ⟨z.val % 3, by omega⟩

private theorem block_pack (j : Fin n) (b : Fin 3) : block (pack j b) = j := by
  apply Fin.ext
  simp only [block, pack]
  omega

private theorem slot_pack (j : Fin n) (b : Fin 3) : positionSlot (pack j b) = b := by
  apply Fin.ext
  simp only [positionSlot, pack]
  omega

abbrev OnAP (a d z : ℤ) : Prop := z = a ∨ z = a + d ∨ z = a + 2 * d

private def visit (a : Fin n → ℤ) (z : Fin (3 * n)) : ℤ :=
  let j := block z
  let d := (j.val : ℤ) + 2
  if (positionSlot z).val = 0 then a j
  else if (positionSlot z).val = 1 then a j + d else a j + 2 * d

private theorem visit_iff (a : Fin n → ℤ) (j : Fin n) (z : ℤ) :
    OnAP (a j) (j.val + 2) z ↔ ∃ b : Fin 3, visit a (pack j b) = z := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp [visit, block_pack, slot_pack]⟩
    · exact ⟨1, by simp [visit, block_pack, slot_pack]⟩
    · exact ⟨2, by simp [visit, block_pack, slot_pack]⟩
  · rintro ⟨b, rfl⟩
    simp only [visit, block_pack, slot_pack, OnAP]
    split_ifs <;> simp

private theorem finite_onto {N : ℕ} (f : Fin N → Fin N) (hf : Function.Injective f) :
    Function.Surjective f := by
  have he : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ hf]
  intro x
  have h : x ∈ Finset.univ.image f := by rw [he]; exact Finset.mem_univ _
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
  exact ⟨y, hy⟩

theorem cover_of_coverage (a : Fin n → ℤ)
    (hits : ∀ i : Fin (3 * n), ∃ j : Fin n, OnAP (a j) (j.val + 2) i.val) :
    IsCover n (fun j => (a j).toNat) := by
  have pick (i : Fin (3 * n)) : ∃ z : Fin (3 * n), visit a z = i.val := by
    obtain ⟨j, hj⟩ := hits i
    obtain ⟨b, hb⟩ := (visit_iff a j _).mp hj
    exact ⟨pack j b, hb⟩
  let f := fun i => Classical.choose (pick i)
  have hf (i) : visit a (f i) = i.val := Classical.choose_spec (pick i)
  have onto : Function.Surjective f := by
    apply finite_onto
    intro i j he
    have hv := congrArg (visit a) he
    rw [hf, hf] at hv
    omega
  have bounds (z : Fin (3 * n)) : 0 ≤ visit a z ∧ visit a z < 3 * (n : ℤ) := by
    obtain ⟨i, rfl⟩ := onto z
    rw [hf]
    omega
  have injective : Function.Injective (visit a) := by
    intro z w he
    obtain ⟨i, rfl⟩ := onto z
    obtain ⟨j, rfl⟩ := onto w
    rw [hf, hf] at he
    exact congrArg f (show i = j by omega)
  have hlo (j : Fin n) : 0 ≤ a j := by
    simpa [visit, block_pack, slot_pack] using (bounds (pack j 0)).1
  have hh (j : Fin n) (i : Fin (3 * n)) :
      Hits (fun k => (a k).toNat) j i.val ↔ ∃ b : Fin 3, visit a (pack j b) = i.val := by
    rw [← visit_iff]
    have := hlo j
    simp only [Hits, OnAP]
    omega
  constructor
  · intro j
    have hb : a j + 2 * ((j.val : ℤ) + 2) < 3 * (n : ℤ) := by
      simpa [visit, block_pack, slot_pack] using (bounds (pack j 2)).2
    have := hlo j
    dsimp only
    omega
  · intro i
    obtain ⟨j, hj⟩ := hits i
    have hex := (visit_iff a j _).mp hj
    refine ⟨j, (hh j i).mpr hex, ?_⟩
    intro k hk
    obtain ⟨b, hb⟩ := hex
    obtain ⟨c, hc⟩ := (hh k i).mp hk
    have he := congrArg block (injective (hc.trans hb.symm))
    rwa [block_pack, block_pack] at he

end OMA.S_levine_conjecture_langford_triplet_sequences.Crossing

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber

abbrev Good (M : ℕ) := M % 2 = 1 ∧ M % 3 ≠ 0
abbrev Rep (M r : ℕ) := 0 < r ∧ 2 * r < M

def succ (M r : ℕ) : ℕ := if 6 * r < M then 3 * r else if 3 * r < M then M - 3 * r else 3 * r - M

def phase (M r : ℕ) : ℕ := if 6 * r < M then 0 else if 3 * r < M then 1 else 2

abbrev State := ℕ
abbrev Triple := ℤ × ℤ × Bool

abbrev delta (w : Triple) : ℤ := w.1 - w.2.1

def output (t : ℕ) (w : Triple) : Bool × ℤ :=
  let carry : ℤ := if t = 0 then 0 else 1
  (if t = 1 then !w.2.2 else w.2.2,
   if w.2.2 then w.1 + delta w + carry else w.2.1 - delta w - carry)

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber

theorem succ_rep {M r : ℕ} (h : Good M) (hr : Rep M r) : Rep M (succ M r) := by
  unfold Good at h
  unfold Rep at hr ⊢
  unfold succ
  split_ifs <;> omega

theorem succ_inj {M r s : ℕ} (h : Good M)
    (he : succ M r = succ M s) : r = s := by
  unfold Good at h
  unfold succ at he
  split_ifs at he <;> omega

theorem rep_fin (M : ℕ) (hM : Good M) (i : Fin (M / 2)) : Rep M (i.val + 1) := by
  unfold Good at hM
  unfold Rep
  omega

def perm (M : ℕ) (hM : Good M) (i : Fin (M / 2)) : Fin (M / 2) :=
  ⟨succ M (i.val + 1) - 1, by
    have := succ_rep hM (rep_fin M hM i)
    unfold Rep at this
    omega⟩

theorem perm_val (M : ℕ) (hM : Good M) (i : Fin (M / 2)) :
    (perm M hM i).val + 1 = succ M (i.val + 1) := by
  have := (succ_rep hM (rep_fin M hM i)).1
  simp only [perm]
  omega

theorem perm_injective (M : ℕ) (hM : Good M) : Function.Injective (perm M hM) := by
  intro i j he
  have hv := congrArg (fun x : Fin (M / 2) => x.val + 1) he
  simp only [perm_val] at hv
  have := succ_inj hM hv
  omega

theorem perm_surjective (M : ℕ) (hM : Good M) : Function.Surjective (perm M hM) := by
  have he : Finset.univ.image (perm M hM) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ (perm_injective M hM)]
  intro x
  have hx : x ∈ Finset.univ.image (perm M hM) := by rw [he]; exact Finset.mem_univ _
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx
  exact ⟨y, hy⟩

theorem predecessor {M s : ℕ} (hM : Good M) (hs : Rep M s) :
    ∃ r, Rep M r ∧ succ M r = s := by
  unfold Rep at hs
  let j : Fin (M / 2) := ⟨s - 1, by omega⟩
  obtain ⟨i, hi⟩ := perm_surjective M hM j
  refine ⟨i.val + 1, rep_fin M hM i, ?_⟩
  rw [← perm_val M hM i, hi]
  simp only [j]
  omega

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber

def gap (M r : ℕ) (d : ℤ) : ℤ := (d * (M : ℤ) + 2 * (r : ℤ)).natAbs

private theorem unique_remainder {M : ℕ} {d e i j : ℤ}
    (hi : 0 ≤ i ∧ i < M) (hj : 0 ≤ j ∧ j < M)
    (he : d * M + i = e * M + j) : d = e ∧ i = j := by
  have hm := Int.natCast_nonneg M
  rcases (show d + 1 ≤ e ∨ e + 1 ≤ d ∨ d = e by omega) with h | h | h
  · have hle := Int.mul_le_mul_of_nonneg_right h hm
    rw [Int.add_mul, Int.one_mul] at hle
    omega
  · have hle := Int.mul_le_mul_of_nonneg_right h hm
    rw [Int.add_mul, Int.one_mul] at hle
    omega
  · subst d
    omega

theorem gap_inj {M r s : ℕ} {d e : ℤ} (h : Good M) (hr : Rep M r) (hs : Rep M s)
    (he : gap M r d = gap M s e) : r = s ∧ d = e := by
  unfold gap at he
  unfold Rep at hr hs
  have hi : 0 ≤ 2 * (r : ℤ) ∧ 2 * (r : ℤ) < M := by omega
  rcases (show d * M + 2 * (r : ℤ) = e * M + 2 * (s : ℤ) ∨
      d * M + 2 * (r : ℤ) = -(e * M + 2 * (s : ℤ)) by omega) with eq | eq
  · obtain ⟨_, _⟩ := unique_remainder hi (by omega) eq
    omega
  · have eq' : d * M + 2 * (r : ℤ) = (-e - 1) * M + ((M : ℤ) - 2 * s) := by
      rw [Int.sub_mul, Int.neg_mul, Int.one_mul]
      omega
    have heq := (unique_remainder hi (by omega) eq').2
    have hodd := h.1
    omega

theorem gap_ne {M r : ℕ} {d k : ℤ} (h : Good M) (hr : Rep M r) :
    gap M r d ≠ k * (M : ℤ) := by
  intro he
  unfold gap at he
  unfold Rep at hr
  have hi : 0 ≤ 2 * (r : ℤ) ∧ 2 * (r : ℤ) < M := by omega
  have hj : 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < M := by omega
  have hex : ∃ q : ℤ, d * M + 2 * (r : ℤ) = q * M + 0 := by
    by_cases hsgn : 0 ≤ d * M + 2 * (r : ℤ)
    · exact ⟨k, by omega⟩
    · exact ⟨-k, by rw [Int.neg_mul]; omega⟩
  obtain ⟨_, heq⟩ := hex
  have := (unique_remainder hi hj heq).2
  omega

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber

variable {α : Type*}

def tags (f : α → α) (digit : α → ℕ) (i : α) : ℕ → List ℕ
  | 0 => []
  | n + 1 => digit i :: tags f digit (f i) n

def IsPeriod (f : α → α) (i : α) (n : ℕ) : Prop :=
  0 < n ∧ f^[n] i = i ∧ ∀ t, 0 < t → t < n → f^[t] i ≠ i

theorem tags_add (f : α → α) (digit : α → ℕ) (i : α) (m n : ℕ) :
    tags f digit i (m+n) = tags f digit i m ++ tags f digit (f^[m] i) n := by
  induction m generalizing i with
  | zero => simp [tags]
  | succ m ih =>
    rw [Nat.succ_add, tags, tags, List.cons_append, Function.iterate_succ_apply, ih]

variable {f : α → α} {i : α} {n : ℕ}

theorem exists_period [Finite α] (hf : Function.Injective f) (x : α) :
    ∃ k, IsPeriod f x k := by
  classical
  have hx : ∃ t, 0 < t ∧ f^[t] x = x := by
    by_contra bad
    apply not_injective_infinite_finite (fun j : ℕ => f^[j] x)
    have lt {a b : ℕ} (h : a < b) (he : f^[a] x = f^[b] x) : False := by
      apply bad
      refine ⟨b-a, by omega, hf.iterate a ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le h.le]
      exact he.symm
    intro a b h
    exact le_antisymm (le_of_not_gt (fun he => lt he h.symm))
      (le_of_not_gt (fun he => lt he h))
  exact ⟨Nat.find hx, (Nat.find_spec hx).1, (Nat.find_spec hx).2,
    fun t hpos hlt he => Nat.find_min hx hlt ⟨hpos, he⟩⟩

theorem IsPeriod.distinct (h : IsPeriod f i n) (hf : Function.Injective f)
    {a b : ℕ} (ha : a < n) (hb : b < n) (he : f^[a] i = f^[b] i) : a = b := by
  have lt {s t : ℕ} (ht : t < n) (hst : s < t) (e : f^[s] i = f^[t] i) : False := by
    apply h.2.2 (t-s) (by omega) (by omega)
    apply hf.iterate s
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hst.le]
    exact e.symm
  exact le_antisymm (le_of_not_gt (fun hab => lt ha hab he.symm))
    (le_of_not_gt (fun hab => lt hb hab he))

def Along (f : α → α) (R : α → State → State → Prop) (i : α) :
    ℕ → State → State → Prop
  | 0, u, v => u = v
  | n+1, u, v => ∃ x, R i u x ∧ Along f R (f i) n x v

variable {R : α → State → State → Prop} {u v : State}

private def Walk (f : α → α) (R : α → State → State → Prop)
    (i : α) (n : ℕ) (u v : State) : Prop :=
  ∃ a : ℕ → State, a 0 = u ∧ a n = v ∧ ∀ t < n,
    R (f^[t] i) (a t) (a (t+1))

private theorem path_to_walk (h : Along f R i n u v) :
    Walk f R i n u v := by
  induction n generalizing i u with
  | zero =>
    rw [Along] at h
    exact ⟨fun _ => u, rfl, h, by simp⟩
  | succ n ih =>
    rw [Along] at h
    obtain ⟨x, ex, tail⟩ := h
    obtain ⟨a, a0, an, ok⟩ := ih tail
    refine ⟨fun t => Nat.casesOn t u a, rfl, an, ?_⟩
    intro t ht
    cases t with
    | zero => simpa [a0] using ex
    | succ t => exact ok t (by omega)

private theorem patch
    (hf : Function.Injective f) (hp : IsPeriod f i n)
    (hw : Walk f R i n u u) (old : α → State) :
    ∃ a : α → State, ∀ x,
      ((∃ t < n, f^[t] i = x) ∨
        R x (old x) (old (f x))) →
      R x (a x) (a (f x)) := by
  classical
  obtain ⟨z, h0, hn, step⟩ := hw
  let ix : Fin n → α := fun j => f^[j.val] i
  have inj : Function.Injective ix := by
    intro a b he
    exact Fin.ext (hp.distinct hf a.isLt b.isLt he)
  let a := Function.extend ix (fun j => z j.val) old
  have val (t : ℕ) (ht : t < n) : a (f^[t] i) = z t :=
    inj.extend_apply _ _ ⟨t, ht⟩
  have next (t : ℕ) (ht : t < n) : a (f (f^[t] i)) = z (t+1) := by
    rw [← Function.iterate_succ_apply' f t i, Nat.succ_eq_add_one]
    by_cases h : t+1 < n
    · exact val _ h
    · rw [show t+1 = n by omega, hp.2.1, hn, ← h0]
      exact val 0 hp.1
  refine ⟨a, ?_⟩
  intro x hx
  by_cases h : ∃ t < n, f^[t] i = x
  · obtain ⟨t, ht, rfl⟩ := h
    rw [next t ht, val t ht]
    exact step t ht
  · have h1 : ¬∃ b, ix b = x := by
      rintro ⟨b, hb⟩
      exact h ⟨b.val, b.isLt, hb⟩
    have h2 : ¬∃ b, ix b = f x := by
      rintro ⟨⟨t, ht⟩, he⟩
      change f^[t] i = f x at he
      apply h
      cases t with
      | zero =>
        refine ⟨n-1, by omega, hf ?_⟩
        rw [← Function.iterate_succ_apply' f (n-1) i, show (n-1).succ = n by omega, hp.2.1]
        exact he
      | succ t =>
        rw [Function.iterate_succ_apply'] at he
        exact ⟨t, by omega, hf he⟩
    unfold a
    rw [Function.extend_apply' _ _ _ h1, Function.extend_apply' _ _ _ h2]
    exact hx.resolve_left h

theorem assign [Finite α] (hf : Function.Injective f)
    (free : ∀ i n, IsPeriod f i n → ∃ u, Along f R i n u u) :
    ∃ x : α → State, ∀ i, R i (x i) (x (f i)) := by
  classical
  let := Fintype.ofFinite α
  have partialSol (s : Finset α) : ∃ x : α → State, ∀ i ∈ s,
      R i (x i) (x (f i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨old, hold⟩ := ih
      obtain ⟨n, hn⟩ := exists_period hf i
      obtain ⟨a, ha⟩ := free i n hn
      obtain ⟨x, hx⟩ := patch hf hn (path_to_walk ha) old
      refine ⟨x, fun v hv => hx v ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | h
      · exact Or.inl ⟨0, hn.1, rfl⟩
      · exact Or.inr (hold v h)
  obtain ⟨x, hx⟩ := partialSol Finset.univ
  exact ⟨x, fun i => hx i (Finset.mem_univ _)⟩

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

def tag (M T r : ℕ) : ℕ :=
  phase M r + (if 2*r ≤ T then 3 else 0) + (if M - 2*r ≤ T then 6 else 0)

abbrev digit (M T : ℕ) (i : Fin (M / 2)) : ℕ := tag M T (i.val + 1)

abbrev Allowed (t : ℕ) (d : ℤ) : Prop :=
  -10 ≤ d ∧ d ≤ 9 ∧
  (if t / 3 % 2 = 1 then d ≠ 0 else d ≠ 9) ∧
  (if 6 ≤ t then d ≠ -1 else d ≠ -10)

abbrev output (t : ℕ) (w : Triple) := Fiber.output (t % 3) w

abbrev Check (t : ℕ) (u v : State) (rows : List Triple) : Prop :=
  (∀ w ∈ rows, Allowed t (delta w)) ∧
  rows.Pairwise (fun x y => delta x ≠ delta y) ∧
  ∀ k : Fin 27,
    (u.testBit k.val = false → ∃ w ∈ rows, w.1 = (k.val : ℤ)) ∧
    (u.testBit (27 + k.val) = false → ∃ w ∈ rows, w.2.1 = (k.val : ℤ) + 1) ∧
    (v.testBit k.val = true → ∃ w ∈ rows, output t w = (true, (k.val : ℤ))) ∧
    (v.testBit (27 + k.val) = true → ∃ w ∈ rows, output t w = (false, (k.val : ℤ) + 1))

def Edge (t : ℕ) (u v : State) : Prop := ∃ rows, Check t u v rows

def Path : State → List ℕ → State → Prop
  | u, [], v => u = v
  | u, t :: ts, v => ∃ w, Edge t u w ∧ Path w ts v

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

private theorem tag_parts (M T r : ℕ) :
    tag M T r % 3 = phase M r ∧
    (tag M T r / 3 % 2 = 1 ↔ 2*r ≤ T) ∧
    (6 ≤ tag M T r ↔ M - 2*r ≤ T) := by
  have hp : phase M r ≤ 2 := by unfold phase; split_ifs <;> decide
  unfold tag
  split_ifs <;> omega

theorem tag_phase (M T r : ℕ) : tag M T r % 3 = phase M r :=
  (tag_parts M T r).1

theorem shifted_bounds {M T r : ℕ} {d : ℤ} (hT : T < M) (hr : Rep M r)
    (hd : Allowed (tag M T r) d) :
    (T : ℤ) < gap M r d ∧ gap M r d ≤ 9 * (M : ℤ) + T := by
  obtain ⟨_, h₀, h₁⟩ := tag_parts M T r
  simp only [Allowed, h₀, h₁] at hd
  unfold Rep at hr
  have hb : -10 ≤ d ∧ d ≤ 9 ∧ (d = -10 → M - 2*r ≤ T) ∧ (d = 9 → 2*r ≤ T) ∧
      (d = -1 → T < M - 2*r) ∧ (d = 0 → T < 2*r) := by
    split_ifs at hd <;> omega
  unfold gap
  have hm := Int.natCast_nonneg M
  constructor
  · rcases (show d ≤ -2 ∨ d = -1 ∨ d = 0 ∨ 1 ≤ d by omega) with hl | hl | hl | hl
    · have := Int.mul_le_mul_of_nonneg_right hl hm
      omega
    · subst d
      omega
    · subst d
      omega
    · have := Int.mul_le_mul_of_nonneg_right hl hm
      omega
  · rcases (show d = -10 ∨ d = 9 ∨ (-9 ≤ d ∧ d ≤ 8) by omega) with hu | hu | hu
    · subst d
      omega
    · subst d
      omega
    · have hlo := Int.mul_le_mul_of_nonneg_right hu.1 hm
      have hhi := Int.mul_le_mul_of_nonneg_right hu.2 hm
      omega

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

open Crossing

abbrev slot (M r : ℕ) (b : Bool) (k : Fin 27) : ℤ :=
  if b then k.val * (M : ℤ) + r else ((k.val : ℤ) + 1) * M - r

abbrev sparse (u : State) (b : Bool) (k : Fin 27) : Bool :=
  u.testBit (if b then k.val else 27 + k.val)

def X (M r : ℕ) (w : Triple) : ℤ := w.1 * M + r
def Y (M r : ℕ) (w : Triple) : ℤ := w.2.1 * M - r
def third (M r : ℕ) (w : Triple) : ℤ :=
  if w.2.2 then 2 * X M r w - Y M r w else 2 * Y M r w - X M r w
def first (M r : ℕ) (w : Triple) : ℤ :=
  (if w.2.2 then X M r w else Y M r w) - gap M r (delta w)

theorem local_hit (M r : ℕ) (w : Triple) (z : ℤ)
    (hz : z = X M r w ∨ z = Y M r w ∨ z = third M r w) :
    OnAP (first M r w) (gap M r (delta w)) z := by
  have hd : gap M r (delta w) = X M r w - Y M r w ∨
      gap M r (delta w) = Y M r w - X M r w := by
    unfold gap delta X Y
    rw [Int.sub_mul]
    omega
  unfold first OnAP
  unfold third at hz
  split_ifs at hz ⊢ <;> omega

private def interpret (M r : ℕ) (p : Bool × ℤ) : ℤ :=
  if p.1 then p.2 * M + r else p.2 * M - r

private theorem third_eq {M T r : ℕ} (hm : Good M) (w : Triple) :
    third M r w = interpret M (succ M r) (output (tag M T r) w) := by
  unfold output
  rw [tag_phase]
  unfold Good at hm
  by_cases h₀ : 6 * r < M
  · cases he : w.2.2 <;>
      simp [third, interpret, Fiber.output, phase, X, Y, he, succ, h₀, delta,
        Int.add_mul, Int.sub_mul] <;> omega
  by_cases h₁ : 3 * r < M
  · cases he : w.2.2 <;>
      simp [third, interpret, Fiber.output, phase, X, Y, he, succ, h₀, h₁, delta,
        Int.add_mul, Int.sub_mul] <;> omega
  cases he : w.2.2 <;>
    simp [third, interpret, Fiber.output, phase, X, Y, he, succ, h₀, h₁, delta,
      Int.add_mul, Int.sub_mul] <;> omega

theorem dense_hit {M T r u v : ℕ} {rows : List Triple}
    (hc : Check (tag M T r) u v rows) (b : Bool) (k : Fin 27) (hb : sparse u b k = false) :
    ∃ w ∈ rows, slot M r b k = X M r w ∨ slot M r b k = Y M r w := by
  cases b
  · obtain ⟨w, hw, he⟩ := (hc.2.2 k).2.1 hb
    exact ⟨w, hw, .inr (by simp [slot, Y, he])⟩
  · obtain ⟨w, hw, he⟩ := (hc.2.2 k).1 hb
    exact ⟨w, hw, .inl (by simp [slot, X, he])⟩

theorem sparse_hit {M T r u v : ℕ} {rows : List Triple} (hm : Good M)
    (hc : Check (tag M T r) u v rows) (b : Bool) (k : Fin 27) (hb : sparse v b k = true) :
    ∃ w ∈ rows, slot M (succ M r) b k = third M r w := by
  cases b
  · obtain ⟨w, hw, he⟩ := (hc.2.2 k).2.2.2 hb
    exact ⟨w, hw, by rw [third_eq (T := T) hm, he]; rfl⟩
  · obtain ⟨w, hw, he⟩ := (hc.2.2 k).2.2.1 hb
    exact ⟨w, hw, by rw [third_eq (T := T) hm, he]; rfl⟩

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

open Crossing

private def sk (j : Fin 9) : ℤ :=
  [22,3,11,2,16,13,1,4,0][j.val]'(j.isLt)

private theorem sk_hits :
    ∀ k : Fin 27, ∃ j : Fin 9, OnAP (sk j) (j.val + 1) k.val := by
  decide +kernel

private theorem zero_hit (M : ℕ) (k : Fin 27) :
    ∃ j : Fin 9, OnAP (sk j * M) ((j.val + 1 : ℤ) * M) (k.val * (M : ℤ)) := by
  obtain ⟨j, h⟩ := sk_hits k
  refine ⟨j, ?_⟩
  unfold OnAP at h ⊢
  rcases h with h | h | h
  · exact .inl (by rw [h])
  · exact .inr (.inl (by rw [h, Int.add_mul]))
  · exact .inr (.inr (by rw [h, Int.add_mul, Int.mul_assoc]))

private theorem partition {M z : ℕ} (hM : Good M) (hz : z < 27*M) :
    (∃ k : Fin 27, (z : ℤ) = k.val * (M : ℤ)) ∨
    ∃ r, Rep M r ∧ ∃ (b : Bool) (k : Fin 27), (z : ℤ) = slot M r b k := by
  have hp : 0 < M := by omega
  let k : Fin 27 := ⟨z/M, (Nat.div_lt_iff_lt_mul hp).mpr hz⟩
  let a := z % M
  have ha : a < M := Nat.mod_lt z hp
  have hz' : k.val * M + a = z := by
    change z / M * M + z % M = z
    rw [Nat.mul_comm, Nat.div_add_mod]
  have he : (z : ℤ) = k.val * (M : ℤ) + a := by
    simpa using congrArg (fun x : ℕ => (x : ℤ)) hz'.symm
  by_cases ha₀ : a = 0
  · exact .inl ⟨k, by omega⟩
  right
  by_cases hlo : 2*a < M
  · exact ⟨a, ⟨by omega, hlo⟩, true, k, he⟩
  · have hodd := hM.1
    refine ⟨M-a, ⟨by omega, by omega⟩, false, k, ?_⟩
    simp only [slot, Bool.false_eq_true, if_false, Int.add_mul, Int.one_mul]
    omega

private theorem unique_row {L : List Triple}
    (hl : L.Pairwise (fun w v => delta w ≠ delta v)) {w v : Triple}
    (hw : w ∈ L) (hv : v ∈ L) (hd : delta w = delta v) : w = v := by
  induction L with
  | nil => simp at hw
  | cons a L ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hw with rfl | hw' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · rfl
    · exact False.elim (ha v hv' hd)
    · exact False.elim (ha w hw' hd.symm)
    · exact ih hl hw' hv'

private def Placed (M : ℕ) (R : ℕ → List Triple) (d a : ℤ) : Prop :=
  (∃ j : Fin 9, d = (j.val + 1 : ℤ) * M ∧ a = sk j * M) ∨
  ∃ r, Rep M r ∧ ∃ w ∈ R r, d = gap M r (delta w) ∧ a = first M r w

private theorem unique_start {M : ℕ} {R : ℕ → List Triple} (hM : Good M)
    (sep : ∀ r, Rep M r → (R r).Pairwise (fun w v => delta w ≠ delta v))
    {d a b : ℤ} (ha : Placed M R d a) (hb : Placed M R d b) : a = b := by
  rcases ha with ⟨i, hi, rfl⟩ | ⟨r, hr, w, hw, h₁, rfl⟩ <;>
    rcases hb with ⟨j, hj, rfl⟩ | ⟨s, hs, v, hv, h₂, rfl⟩
  · have hp := hM.1
    have hij : i = j := by
      apply Fin.ext
      rcases (show (i.val : ℤ) + 1 + 1 ≤ j.val + 1 ∨
          (j.val : ℤ) + 1 + 1 ≤ i.val + 1 ∨ i.val = j.val by omega) with h | h | h
      · have hle := Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg M)
        rw [Int.add_mul, Int.one_mul] at hle
        omega
      · have hle := Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg M)
        rw [Int.add_mul, Int.one_mul] at hle
        omega
      · exact h
    rw [hij]
  · exact False.elim (gap_ne hM hs (h₂.symm.trans hi))
  · exact False.elim (gap_ne hM hr (h₁.symm.trans hj))
  · obtain ⟨hrs, hδ⟩ := gap_inj hM hr hs (h₁.symm.trans h₂)
    subst s
    rw [unique_row (sep r hr) hw hv hδ]

private theorem as_function {M : ℕ} {R : ℕ → List Triple} (hM : Good M)
    (sep : ∀ r, Rep M r → (R r).Pairwise (fun w v => delta w ≠ delta v)) :
    ∃ f : ℤ → ℤ, ∀ d a, Placed M R d a → f d = a := by
  classical
  have hex (d : ℤ) : ∃ b, ∀ a, Placed M R d a → b = a := by
    by_cases h : ∃ b, Placed M R d b
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, fun _ ha => unique_start hM sep hb ha⟩
    · exact ⟨0, fun a ha => False.elim (h ⟨a, ha⟩)⟩
  exact ⟨fun d => Classical.choose (hex d), fun d => Classical.choose_spec (hex d)⟩

theorem cover_block {M T : ℕ} (hM : Good M) (hTM : T < M)
    (states : ∃ σ : ℕ → State, ∀ r, Rep M r →
      Edge (tag M T r) (σ r) (σ (succ M r))) :
    ∃ f : ℤ → ℤ, ∀ z : ℕ, z < 27*M →
      ∃ d : ℤ, (T : ℤ) < d ∧ d ≤ 9*(M : ℤ) + T ∧ OnAP (f d) d z := by
  obtain ⟨σ, hedges⟩ := states
  have hex (r : ℕ) : ∃ L, Rep M r → Check (tag M T r) (σ r) (σ (succ M r)) L := by
    by_cases hr : Rep M r
    · obtain ⟨L, hL⟩ := hedges r hr
      exact ⟨L, fun _ => hL⟩
    · exact ⟨[], fun h => False.elim (hr h)⟩
  let R (r : ℕ) := Classical.choose (hex r)
  have hc (r) (hr : Rep M r) : Check (tag M T r) (σ r) (σ (succ M r)) (R r) :=
    Classical.choose_spec (hex r) hr
  obtain ⟨f, hf⟩ := as_function (R := R) hM (fun r hr => (hc r hr).2.1)
  refine ⟨f, ?_⟩
  intro z hz
  have hit (r) (hr : Rep M r) (w) (hw : w ∈ R r)
      (hh : (z : ℤ) = X M r w ∨ (z : ℤ) = Y M r w ∨ (z : ℤ) = third M r w) :
      ∃ d : ℤ, (T : ℤ) < d ∧ d ≤ 9*(M : ℤ) + T ∧ OnAP (f d) d z := by
    obtain ⟨h₁, h₂⟩ := shifted_bounds hTM hr ((hc r hr).1 w hw)
    refine ⟨gap M r (delta w), h₁, h₂, ?_⟩
    rw [hf _ (first M r w) (.inr ⟨r, hr, w, hw, rfl, rfl⟩)]
    exact local_hit M r w z hh
  rcases partition hM hz with ⟨k, he⟩ | ⟨r, hr, b, k, he⟩
  · obtain ⟨j, hj⟩ := zero_hit M k
    have lo := Int.mul_le_mul_of_nonneg_right
      (show (1 : ℤ) ≤ j.val + 1 by omega) (Int.natCast_nonneg M)
    have hi := Int.mul_le_mul_of_nonneg_right
      (show (j.val : ℤ) + 1 ≤ 9 by omega) (Int.natCast_nonneg M)
    refine ⟨(j.val + 1 : ℤ) * M, by omega, by omega, ?_⟩
    rw [he, hf _ (sk j * M) (.inl ⟨j, rfl, rfl⟩)]
    exact hj
  · cases hb : sparse (σ r) b k with
    | false =>
      obtain ⟨w, hw, hh⟩ := dense_hit (hc r hr) b k hb
      apply hit r hr w hw
      rw [he]
      exact hh.elim Or.inl (fun hy => .inr (.inl hy))
    | true =>
      obtain ⟨u, hu, e⟩ := predecessor hM hr
      subst r
      obtain ⟨w, hw, hh⟩ := sparse_hit hM (hc u hu) b k hb
      exact hit u hu w hw (.inr (.inr (he.trans hh)))

theorem extend {M T : ℕ} (hM : Good M) (hT : 1 ≤ T) (hTM : T < M)
    (hsmall : ∃ s, IsLangfordTriplet (T-1) s)
    (states : ∃ σ : ℕ → State, ∀ r, Rep M r →
      Edge (tag M T r) (σ r) (σ (succ M r))) :
    ∃ s, IsLangfordTriplet (9*M+(T-1)) s := by
  obtain ⟨g, hg⟩ := (exact_cover_iff _).mp hsmall
  obtain ⟨f, hf⟩ := cover_block hM hTM states
  let a (j : Fin (9*M+(T-1))) : ℤ :=
    if hj : j.val < T-1 then (g ⟨j.val,hj⟩ : ℤ)
    else 3*((T:ℤ)-1) + f (j.val+2)
  apply cover_to_word (cover_of_coverage a ?_)
  intro i
  by_cases hi : i.val < 3*(T-1)
  · obtain ⟨j, h, _⟩ := hg.2 ⟨i.val,hi⟩
    let k : Fin (9*M+(T-1)) := ⟨j.val, by omega⟩
    have ea : a k = g j := by
      simp only [a, k, dif_pos j.isLt]
    refine ⟨k, ?_⟩
    rw [ea]
    unfold Hits at h
    unfold OnAP
    dsimp only at h
    dsimp only [k]
    omega
  · obtain ⟨d, hlo, hhi, h⟩ := hf (i.val - 3*(T-1)) (by omega)
    let j : Fin (9*M+(T-1)) := ⟨(d-2).toNat, by omega⟩
    have hj : T-1 ≤ j.val := by dsimp only [j]; omega
    have he : (j.val : ℤ) + 2 = d := by dsimp only [j]; omega
    refine ⟨j, ?_⟩
    simp only [a, dif_neg (Nat.not_lt.mpr hj), he, OnAP]
    unfold OnAP at h
    omega

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

def smallOrders : List ℕ := [
  458, 459, 460, 467, 468, 469, 476, 477, 478, 485,
  494, 495, 496, 503, 513, 514, 521, 522, 523, 530,
  531, 532, 539, 550, 557, 575, 576, 577, 584, 585,
  586, 593, 611, 629, 630, 631, 638, 639, 640, 647,
  665, 683, 684, 685, 692, 693, 694, 701, 719, 737,
  738, 739, 746, 747, 748, 755, 793, 800, 801, 802,
  809, 854, 855, 856, 863, 908, 909, 910, 917, 962,
  963, 964, 971, 1017, 1018, 1025, 1079, 1133, 1187, 1241]

abbrev SmallOrder (n : ℕ) := n ∈ smallOrders

private def modulus (n : ℕ) : ℕ :=
  if n % 54 < 18 then 6 * (n / 54) - 1 else 6 * (n / 54) + 1

private theorem modulus_bounds {n : ℕ} (hn : 452 ≤ n) :
    Good (modulus n) ∧ 9 ≤ n - 9 * modulus n ∧ n - 9 * modulus n ≤ 44 := by
  unfold Good modulus
  split <;> omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem small_table :
    ∀ i : Fin 1260, 452 ≤ i.val →
      (i.val % 9 = 0 ∨ i.val % 9 = 1 ∨ i.val % 9 = 8) →
      modulus i.val ≤ 3 * (i.val - 9 * modulus i.val + 1) → SmallOrder i.val := by
  decide +kernel

theorem select {n : ℕ} (hn : 452 ≤ n)
    (hc : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 8) :
    SmallOrder n ∨ ∃ M T : ℕ, Good M ∧ 9 ≤ T-1 ∧ T-1 ≤ 44 ∧
      ((T-1)%9=0 ∨ (T-1)%9=1 ∨ (T-1)%9=8) ∧ 3*T < M ∧ n = 9*M+(T-1) := by
  let M := modulus n
  let t := n - 9*M
  have hs : Good M ∧ 9 ≤ t ∧ t ≤ 44 := modulus_bounds hn
  by_cases hl : 3 * (t + 1) < M
  · right
    refine ⟨M, t + 1, hs.1, by omega, by omega, ?_, hl, by omega⟩
    have hmod : t % 9 = n % 9 := by omega
    omega
  · left
    have hn' : n < 1260 := by omega
    exact small_table ⟨n, hn'⟩ hn hc (show M ≤ 3 * (t + 1) by omega)

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

open Crossing

private def radix (n j : ℕ) := 3*n - 2*(j+2)

private def startAt (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j+1, a, k =>
      if k = j then a % radix n j else startAt n j (a / radix n j) k

private def positions (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, a =>
      let x := a % radix n j
      let d := j + 2
      positions n j (a / radix n j) ||| (2^x ||| (2^(x+d) ||| 2^(x+2*d)))

private theorem readPosition {n m a i : ℕ} (h : (positions n m a).testBit i = true) :
    ∃ j < m, i = startAt n m a j ∨ i = startAt n m a j + (j+2) ∨
             i = startAt n m a j + 2*(j+2) := by
  induction m generalizing a with
  | zero => simp [positions] at h
  | succ j ih =>
    simp only [positions, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨k, hk, hit⟩ := ih h
      refine ⟨k, by omega, ?_⟩
      rw [startAt, if_neg (show k ≠ j by omega)]
      exact hit
    · refine ⟨j, by omega, ?_⟩
      rw [startAt, if_pos rfl]
      omega

private abbrev Solved (n : ℕ) := ∃ s, IsLangfordTriplet n s

private theorem fromPositions (n a : ℕ) (h : positions n n a = 2^(3*n) - 1) :
    Solved n := by
  apply cover_to_word (cover_of_coverage (fun j => (startAt n n a j.val : ℤ)) ?_)
  intro i
  have hit : (positions n n a).testBit i.val = true := by
    rw [h, Nat.testBit_two_pow_sub_one]
    simp [i.isLt]
  obtain ⟨j, hj, hj'⟩ := readPosition hit
  refine ⟨⟨j, hj⟩, ?_⟩
  unfold OnAP
  dsimp only
  omega

private abbrev Solves (l : List ℕ) := ∀ i ∈ l, Solved i

private theorem add (n a : ℕ) (h : positions n n a = 2^(3*n) - 1) {l : List ℕ}
    (hl : Solves l) : Solves (n :: l) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | tail
  · exact fromPositions _ a h
  · exact hl i tail

private theorem emptyCases : ∀ i ∈ ([] : List ℕ), Solved i := by simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private def baseOrders : List ℕ := [9,10,17,18,19,26,27,28,35,36,37,44,45,46,53,54,55,62,63,64,71,72,73,80,81,82,89,90,91,98,99,100,107,108,109,116,117,118,125,126,127,134,135,136,143,144,145,152,153,154,161,162,163,170,171,172,179,180,181,188,189,190,197,198,199,206,207,208,215,216,217,224,225,226,233,234,235,242,243,244,251,252,253,260,261,262,269,270,271,278,279,280,287,288,289,296,297,298,305,306,307,314,315,316,323,324,325,332,333,334,341,342,343,350,351,352,359,360,361,368,369,370,377,378,379,386,387,388,395,396,397,404,405,406,413,414,415,422,423,424,431,432,433,440,441,442,449,450,451]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block9 {l : List ℕ} (h : Solves l) :
    Solves (9::10::17::18::19::26::27::28::35::36::37::44::l) :=
  add 9 0x4d666f417 (by decide +kernel) <|
  add 10 0x8de16e341 (by decide +kernel) <|
  add 17 0x13ee39c410023c67be3cd (by decide +kernel) <|
  add 18 0x266bc1343d1d63e469002b7 (by decide +kernel) <|
  add 19 0xe8cab59dad7127a0b23c0021 (by decide +kernel) <|
  add 26 0x11bff2483f735e97994bbe0986ab6a65f483 (by decide +kernel) <|
  add 27 0xec79d1db9e1d83986d3ffa29fe5a54d2a4249 (by decide +kernel) <|
  add 28 0x7eb8bc13658e71aef6df23c0039456bf8018158 (by decide +kernel) <|
  add 35 0x8485ba36fbc634b97e01be110bcd041d85768460bf7c3e0f97ef (by decide +kernel) <|
  add 36 0x6f6cdb0e6488dbfb719e272058c8c6584bc57d301d586724caaf4e (by decide +kernel) <|
  add 37 0x5032f5910477180156e855d064141745a3d840135da37af82cece41f (by decide +kernel) <|
  add 44 0x66faae3f3c27c8f543c14fcfc21e6f9a4cec806f6da39003609c1f7cf80d63156d0aeb (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block45 {l : List ℕ} (h : Solves l) :
    Solves (45::46::53::54::55::62::63::64::71::72::73::80::l) :=
  add 45 0x5d798a2807c63f0e9cdc9a53630160ad66cb17d4a7c5a0bdb0b2c53816b166e09f2bbfbf (by decide +kernel) <|
  add 46 0x54744a5c97dcc7c58244e4c2d6e633b458b7082a26166415516d9dea3698ad037d0613ed4a (by decide +kernel) <|
  add 53 0x126e24b25298b18dfe2a54dbfe813524c05c08265460b1619a7ef64c734b85113d36cd15ae51eed50f33709d (by decide +kernel) <|
  add 54 0x15cd680bae4e17c587d968684beff7fe02c8bdfb8f8f554f5e270901b4d2e0565782af9f85e35fa9c6009051fc (by decide +kernel) <|
  add 55 0x17ac9597ef14bd66f4c4e6806878270b751f93fb36387b65fe2caaa3130caa555a10975e0c717e4a8890cb711dbf (by decide +kernel) <|
  add 62 0xd97de11c6fde892771599cc1bc59b2c8aa0fe85c9325185b80e69d2750cb5c2756c6c129f93545f38c6f5120e2bcef680bfda06731 (by decide +kernel) <|
  add 63 0x1181c82a47d5c4982b003b7df9ac68825d7c829d752162cb5ce033207e55e88054cf85be9f6f674c2a45f673f4659bad7cd54db9a6f19 (by decide +kernel) <|
  add 64 0x163577c74412912d094e9cf43bde110b5dafaa97e698d5d39c76c98b36a451fc4d6801aa4b0a5595f0a8a8878df7821161f5d7a589f7e3c (by decide +kernel) <|
  add 71 0x5ae60e530c7ebdbcb440a7fea58ed1f2cd940fb7a33db0e058d715ba6b17e77691f7e4ebec6c3d461c925211bda1d616bcc377abb5e1aaac43c6a777f98b (by decide +kernel) <|
  add 72 0x10177b461f8d95aa0406ccc1e13c59c52c22a17a6b631e0cdeda2b945a4a69b8cbbae0ea3c71a28f93955cffa44d92c8eda37f1d1b3dae77531ff033f2bd134 (by decide +kernel) <|
  add 73 0x1759d743e45a7162b04a1b021fbc747ee35fabab332ae246c64566b1629f4b3fe976534ad2f404a8b66ef9b600c7139b3252bfd2436cf35db40d453beb1291cf1 (by decide +kernel) <|
  add 80 0x43550f8115da804c7478e136fdc7ed6391b5d1aaabcebe58b53eecc5238749adf3f0e83b6d1375d1fbac804c517253beb86e9e6a102828332c411d68e7220b0e2f4dc6a406c8b4d3b (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block81 {l : List ℕ} (h : Solves l) :
    Solves (81::82::89::90::91::98::99::100::107::108::109::116::l) :=
  add 81 0x6e1936dd6f80c1503c059c6dcad2626fa751591d64bed7a96b0d1f51aea7c058a0497a393d7cb159a734b0c206624de119cb4d783e2c8f50a9fb6bf5b7ab7dc5edc00bbeff100e611ed (by decide +kernel) <|
  add 82 0xb3e71bfc50411bf0a4e3157eeb9d0cc117478d6b10c81331115fb4910c3e22044e00d0e9e683327c83b1ff9fa6d7f194efc61836d5de80a503b25e01c0005373015bf60cad06b42d02c0e (by decide +kernel) <|
  add 89 0x11f16dc870644f9a761423c2e94ea6176e8f46267753c6cc2e023cffc6aa5e51a6d6227f5a3d3e3f10092eca779981b289d64ab99e6886c0b05b5e92404a429d01486322b12e5cd6f7b28a46cd036b1693785 (by decide +kernel) <|
  add 90 0x20f41b09a6ac5054d3b6c981c661224df8c35856849709af02609fb626e93e8d1a49de9ed6247d493e7aec274016dad7fce086cf9d535e40c418f8ffd89bf6e7deb4529b7e5fb7bc9cab672cfc92c4f14e5bde0 (by decide +kernel) <|
  add 91 0x3bdd94230f250648b8d9320d99e8d1700fcd5fa1b3ff0826660181d65569b282c8324d943e69900938f431e5e87fb04a086bd40b6b4a21baf05ff6134bf98bacc7454ad471322f99c167f12cc20cfd0e35f38d573 (by decide +kernel) <|
  add 98 0x2532236160f14353a13c0a90a9eaa8b69ccec8f527e89f1cafa58b290f19e95cff89ef108822868cb49507f76c92c85f0ff6eba5a7352da28aefb313d849bceced9fc1e103af1f90fbcdfd6c8d59472163862e71416ea4f98a8fb7725 (by decide +kernel) <|
  add 99 0x4a82faff8971ef2f569775587f7a3c3a0b31619f57ba2b0e06909ed8e6f353c69ecf95d8fea46efc860d0752b5d3a29993e0b16fa37437bb7f353c94d105aa03a993b44615c0d1b3b0358af80452cabc4933736a60bd2a6c7704bcc5a3f (by decide +kernel) <|
  add 100 0x94fab5a70f9d9b065ffdc88d0db29aaef4d80db28d30cde3bab05103a50eea84ab8947dc1d71f79080c8676fe0ad03838a6913925eb01980f3217e0a4a43ed893232adca577ab099af48c41308813f1b6297c6439fc7441277f7dbe3112c0 (by decide +kernel) <|
  add 107 0x7a5c4ba0277a0282e624148004ead6036c7a993bd40e57d99eed05a723a4aa169f413c4588d4e60d69e2d01cb7bf74cabaf4d6cc3f756dbd914fb5efebc56411f383f20996827ffbde861dac218ca75318fee813eb06527533db8e17223ad17fc2d0ac2b553f3 (by decide +kernel) <|
  add 108 0x10b0fb1f158d765779c9fb2035d1d03194d4f8c7e0d7424c56b6b5010cff8a2365da69bda487cb9ba9cdf0fd52d70400e60dbe540a5190c253f9451b08f450eea0d955769c3bdd16394e90516b08273b37361857999e9b6988f102ecbc1194c43575a5833128d544 (by decide +kernel) <|
  add 109 0x246bbd56bb805d548858f1e62940ec218083b4f8cb81701f89db6a4a952d6395e9af5b58006fe57653e971d6566ba4334578460ecb801d5541ae872f31c68daf4438b3929d9c874f368846dced43fe4bd12333835315b8fb9f53e320bf17f5a088ec8034ff8e01b50d (by decide +kernel) <|
  add 116 0x7917ebcebb645719aa4fe53dae0ad0b10d814639c687534b6545ae88fc16292f752b464468de0b072ddd1140a26c198742c75b8e0b8e9940c135311ad86d9967851e067dd41ae1bea61ba302299f712f5434f973a0e1e5c1a5b13db8bfabaa751ab41c582daea3990aa1ed59f8a7e0210 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block117 {l : List ℕ} (h : Solves l) :
    Solves (117::118::125::126::127::134::135::136::143::144::145::152::l) :=
  add 117 0x12a9a3703e774200f646c4f5e9f3cc5dd86dbbf1b9f882e88eb33c031204f634335274440ccb645a26797ac4894cc16a4cc64265d6c6f433c3e05d12728f703c3106b414de7e7ce5f504f234e3d5aa7304cfc20f9e2b0c5efd995baffe093a9a60ef83108baf8eb0603a8ea2692fc1968045 (by decide +kernel) <|
  add 118 0xfa67dc0c21dc9c5a49893073afa9dfbbd50d00dc9a5e1883ba37256034bf5cafbf2ac20c24cdb82236af47f236d65ce97929019d090bb4ab77822163e011935f0469e88914058312c1944561108a1252d144c14f4d77fa4f0d4312d79448aae26fc00afa4e44d23c32fbc1ec30b9fd3dab9c13 (by decide +kernel) <|
  add 125 0x2220814515b174566d0796fbac7d086ba0c5c060db93e97dcbcbb7a22766cda6d806e11cd9196c6b3c7f3c6a630fa0a5da41191ccbc5481c51a855215d5673123d777111a5011e6e35f7456d1b135a92d1fc6c9ead7e2787278684edec3ff37e5f3135dea35c5b8f66dbf15f072b32acb1f69ebe327fe889e4bd781 (by decide +kernel) <|
  add 126 0x1cc1b7de5548fbda3d7cf3981233b36890f6c61143f7aa53b5a04c75fdfa867e13558ef331999e86cbd38e16c05b45f7c8f065c6de5e679a5bbccfdbf6cd443c819d2b48afbbc7edf14248e2e05f03a9438a5be49811bbfa1d3876a8154f1f40325bda368e3cdcd657e5a523917e9480a9d2470b11595b7e8f924d714 (by decide +kernel) <|
  add 127 0x51b23980b8c9e79367ba5e267f214e95b95bb9c071c9bc80668ac9d047d4357de3a61698161e710fe29939c57550f01b6bf7abd99c2a709fa17634c76faf2f17c7a62a4092e273f7104e7f6a057724cc72501b1a3dc08994791629e49405241bdf48b679961dfbd38ec6e4ccb467f61abd12a8b922d14184dad307dbd3 (by decide +kernel) <|
  add 134 0x1fbe79de098053d97273fbfbc7d85f4f19e43d220446e22d5e267f4c0dba1c8fa90dffec3c02e49fc54d69b04bc5e78024c601cd2b1bde6d803ab9919e058eb3df4c6bf3207be2d61286a5600d1a6edb5db9cd2ebc23f148b454e12d2205e536766abb70b05baadc84d173e4a3ae213e66655062149a6fd6c6b345214a3742897c23773a702 (by decide +kernel) <|
  add 135 0x673c7dac1e78848764249ba78acdc5b08f87664bd84b70557f9d6b93974c4f3bc44ac906c895104c9cfae3d1413e3d64166f931c426707514022b3b09af9a01f9f046f444b1c5f81c537b15628507d1f7c9268a0b58b655a8e5c2c584540550d39cbf86e9ba357d28d90da5624f4c1936f57ad957c0a90f9b0ccd97085ba0ff9b1948ec126131 (by decide +kernel) <|
  add 136 0x119baa4639e88e9e32c56f5b3a7ddc34f983876ef99a43432a9b3b0f2a6eb525c01c97f8bfd67312b04e6e770b77227f0c0ab472db25b9340124592779117607cd4a3098788259921e1c7f1efb9922784356483dcd94471aac23bda107a521c4e2eec70869ee3f09ea29b269016d0e2a1a2b063f5409cf18f31011c7a65ac6d3c253a2003f683cb4 (by decide +kernel) <|
  add 143 0x3acd1f48cff0d07e733ed50276d61d310dd56a1e1596f8cd2817637b2d82d2adc5a7b34555e45d06f3c96e43a68dd8ee49fa50193cf8647afd15a5f70a569daa5f4afb0613b92732751f66e2b5ffe05c54978fc4bef9ab124b7b0c774566894e553d33cd07d06f08b483dabb4832ab6ad461b40a4e35a96351805765cf993c78e8392e5d4d1b4485c3597759a7fe05b1 (by decide +kernel) <|
  add 144 0xc95212e46ade4d055e0e1cbda7a36081f337eda0f829ae1b765dc3c7d155c5c82336663d451bc20ac2194d965b226deb889b96b6f106e91165f5047048ba3a3428ad9c14e50da8a4060aaca5c861b637c2eac020a0c450b612a46d90dd61bc5e6f9a76f5e53d5de06672a7b45d916a0b4571511d930dcbf3d9e27f0b76fcf024f27fdb715247002ad7432301d66aae298db (by decide +kernel) <|
  add 145 0x40555b82791f4849e55a1613bfb359f8e0bc618119aa4a07988a91fd72283ba6128d0210d8b9a63a71f9700a4eb1ba8ec1e41893e34b3e88ce8bba3688f4f86f7822d681de85394858942b5c3748b16eb79f5302a8112107fae82b9ee2ebef572a4a15763c39332e93be11972b7e153c21fd8c3ea898d72cfb0356aa51014cf67786a56d3405fb582f2d3323101183970fb7d (by decide +kernel) <|
  add 152 0x294123850ae9cd53bc964fc73fcacde09e4bf158096f2e365012a7778b16b69c75cfe468482345220514648b7e4ecc31252cac0b8c39eb6a3206eaf5efc0def52c1a9a94258903b38db373f55b21cfaf3da0b9815c9c3d6d9f5a0920466eee32c4d96a44e794bb50625366c5deef7e5db52ea1e2a23bdf706383be86b5b1a7b18cdc8c9dd23c66331531f4dd5479ff2035a951f897523046adb7ecf (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block153 {l : List ℕ} (h : Solves l) :
    Solves (153::154::161::162::163::170::171::172::179::180::181::188::l) :=
  add 153 0x114775bfbd4f620726ea1e73e4ae1f824b0b6d15087ea57e2e65a61bc7ae55cd8d0a3142ac1762c917855e592d0b8815e340a5f14f434ccbd1bc3bab7eb2629160b75391fdf2f24065cff40b216d34589fdfa79ce0561f238f9de019a3b0f59bc3498a5af7e9a66e5b2b4e775a07b9196d49f5f2b69a375c46ed92425e38b9f8ac771785be37fb2cd215c31ba236e20898de3d4340c49ebd419574647 (by decide +kernel) <|
  add 154 0xc63a5c3ac1daaa7b05bf781c14227aea505acc1cbfd2a322a3e486d0b1dde3026853159f7282dc71a4d1cb84df9fe990209906582a02a41e48bc9c5097e6e0b305a1ac150a8ddce5974f3daec27a66e58f1d31c2d2a9e3eb1fa5766c4cba6400e7210a8edf37412522e5b264497282e044bc6edd0ba40fc53278cc50f36e15d566feda7ff80a3a49f1fe99cccb3a0fd561a50b168c7ad6397c50a55591 (by decide +kernel) <|
  add 161 0x13b4c89a427aef67b8c5d3154311181c80630527c10320fceeee9cdb47ce3dee52a8f1398dde028db9b90cba950c0698515654db07b5316fb2549787461a79cd2d6f395d228e70464a8cc4f41787ff9734b772776ab34e177ed4999bb376154128e05275459bc8f680765c8b89fc406d529c61628985b6030d316f32371fa9c7a9490770a1503e3f0093597ad83165ff68554f5349eedc5a4ae67783ee086bd70cf27b593ab37 (by decide +kernel) <|
  add 162 0x409fe817e782cecd400b5fdd6114ee02b3323f1220969fcd473630fcb5aa22d1770e62780cbe922912568c3c73a0705982f66f298b0073a56faef59e83837b41d38b4030173f5cd181c4d48c1ebeef168cd2fd3378a167af33e9b454eebaee215a912367352cd3f2519dbff897128d80f336f0a40780798f45786e6dbdb1a864f15655bb185f153a1abeb09213b287b7663098322183bba18c921b4240337aa650472d96caadac0 (by decide +kernel) <|
  add 163 0xd3d8337d467d3f2a65684e83843691a158e5a2e89bdda620691efb519a4b1168f560ab491f8cb047b95149c1fabd546673d6bdd5ac26dd44c429939e8d93a53a89e1a098309d7f49426507212e746406e75d94b0ed37bbbce9b58d405247a7e20835c5adc9b9a66ac59d626afd940ccc9286a0e4dc4dd9e211aa97f85a8bbfa6e87d613dfd82f5e84b2e340c649bf47047448e0629c036bfe7af6133e76337b2b9993b41497d0ff13 (by decide +kernel) <|
  add 170 0x105a3d79113033c95ada3f62b5a8a05099bb4e0530369690e10e11d1f4648062b987f14eec972bff9de3b2bc39938e12625f4d7445f0ac443842ca891f1cc400daf30b31b3cf4931a941f89d155a833256809405ac68b9ec9867968379eae85c4690a97e53f0779f07971d6a6a08fb04a180094932ab140c4fc2a1dd1f3c7e8ca38bb1d3da56d15c04f530240c9fd4d99e5c114fa3ec9218109a202791b0fe7ec45089ed263683bde0d4daf838a24aef91f (by decide +kernel) <|
  add 171 0xa9d2bbcc837d24cc3ac75d3eba795b1cfb294637997d0acedd1c80184fddd083fbd87df70de779c7e179377bf803714ecc6d33da804d61ce42f7ea2908fb82d7dc17fbcf06e351a226b354a7b1896a3fb800033ac71705398048ce798f9ea111ea5281a53cf6370578656062574d731893105be69e1a9333a449ef182693b030fe4b67a67b37911e01524455c0f05b04f4f3e4634ddc6b4535df0fd0c9964ae528e8520f58e18c3ff9d497d13d5a06d4b81b (by decide +kernel) <|
  add 172 0xc3fb4acb3c0f56ce908f61862123c58f5259170dbd5505f8fd6426fe88fcb8a44ea0d91b0990aaa3a2a33fc99880d7ae787c9344fbb7b021a66a9f5afeb801584a7266b34338b43e79d8e14cb1fecdccd9a9d44e26e67c262dfdb33a792471c25169dba747e45811dca0e0da695aaef3a4428a03dba4b98a1f74d71382603f30cba792339ef1b3ffed7cadac9f4a566c99e3eaec1dd4190aef8a994c705c2ebe3c5119a541aaf2c78f06f524372eed81e0001d3 (by decide +kernel) <|
  add 179 0x77a0a4fd513d2b9444f9980f0ee961d65428b6fbd5163b24c9010c3f18a08de112e596dc1082bdb4bb8db2f041f303bca80b9681b84cd85ef8353c0ed4571dd3231f8c6d1718179759f72da9fe78a94ef006f9bef7b849d85d50d6a5135fcfdbd0ffc60ba6310f3d704e778393d1833f2d416f6ce560c8c1eece85ed0b218027e64a2fc5b271d3e257b1357dd4693c61031df94d96f28eab7ae11a8624888498e120af20508508c01ccccc30db07766607a5bdd63d8a8bd078ad5755 (by decide +kernel) <|
  add 180 0x49395b1d771b8660b9d904165b5792d2cf61ba4b34a0deaa5ed94afd75900cae2b7ac4763caddbf36f939a0ca082e3f0ba172cce13cbcd65282f92301eae4cd271c1107f8bd33e59334b79d81275bc3ee93b6d80dac7d4eace66df99798523a6b3e57cee3137883c370d87783060df695d50169d3a2edc458f973a95620c19339beec66e2200ceffb40028e7ddd2f2c8026e14898fb56d22ee837efb6eae4c7e4e1c1581fc16a5fa6f4e059ff4944773e87519682d164aa8bcdd0a9bf9f (by decide +kernel) <|
  add 181 0x11c7f244dd7f4fac2a919215081389966b9afb266683fb7c584236978a8ec9545a2e06e7536ca5a9e78f3c574e893b472da954a1bab347e23c22ef221bf2640dd0b9bc1c6608ba76d9386b7a702ee879d9b08847c1799bf8605bc0118daf03d41aaba180b710e9ba7dff09259247b289ca9ed07e832cf8f00abeeec565dcf7444959d8942215b13c9b538fa208f775d90cb74d436d1d2a6c3596c41f26931509b01e8fcecca2aee08730ce2e371266a284445df46400680ef24fc9a0de7f (by decide +kernel) <|
  add 188 0x2a65ccfa1fa0b80ca70a2065287279ca84c63f91213c035ba933f748453ed35859d9b7003df3dd19eebe2b836faee587025bd9e00fe37426a92b44eb094ca3e4c28dccbd1dbed8635b3bb39f92fde4958ad66ea05fcd83bf4e98d31d707d6fabe565a720c16a35bae171745df764843c907cdaa0432fa8ef566f9bd6ace82adeb6f7b45c8daa7787eee11c4e5f67d0eebd9746f19863f1b81f24d85dbe573bd9148aa118cc7cd2ec517f02cd9125ebb20be10238db3f3431cd8343bdd796d4aad656d98eafbd059 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block189 {l : List ℕ} (h : Solves l) :
    Solves (189::190::197::198::199::206::207::208::215::216::217::224::l) :=
  add 189 0x1da83fb0d8c0330948830a8f4b75b84e3bfaaa24581eaa99bfbddc186f1cee24d17fa071e75b7efb8792198cc3b2b734982b50a3f9fe41ad161743653591d96160d93f798ecb36cc46d523f39e8bf452c1110f980533e868b8db240c20e1cce6f7b0f890ea04475f9df78e08eca6a6b2d8f20a975db57b09c4ef18521948183f380d8ce2454373b188cb32d2cf73a872eebf59571400d693bf202c257750c8db7abb4d2ef0c97068678c3dc4312679fac4156e47084818949a345e6abb0dcb11e274c980420592921 (by decide +kernel) <|
  add 190 0x29bbcf480da43ec85cda4f669f775107258dcd58bea12b30c74b3035dfc985d346e13bed473fac34bda4dd9be831e804824cef9eb4a3fc2ed934da8112714f904bb47dbfaf844dbe1bdb84aa9456763bbdb6f4c7a9d19e84210d309e6ea170ea11d71e2547eb28c9780e237b2cb972c45c5f7b3ac414b178834f892c35bb90cb25e2f3003bc0919b6bdc1d09541160fa372d18a2b6e327a0675e0473493ca82b12845f64e2c9f014e16b981d5cebbadeae87dac89eb5e82e7b8033813c7bf51211ebf72c53d0305d1e2 (by decide +kernel) <|
  add 197 0x93949c35337ebd60df1fec8e467f9e826b95144a6c1a443e03fa36e0a9f2b8c5ae85387fd2911f3469ea51756cc28dbf82aa4904315fc6c520b15adcdbb6a66c0890280ede489e39a7043af0151a6ff7715d8d6ded6fbfd8453e316ebeb92f6060308f019e6fa9e3f31f3a2a1b098818cb914e7328e9c1761e9a3fad334093513567254b4bd2671ad926b3b4463af6e6768ec127ef994257ed23307db1f673a7b67e0f1c4e193d64f670a357b61e2960fb62b3250ad4803b1490311e66aecd5714d7297c28ffa60725c647cd4024d3bc8e0d9 (by decide +kernel) <|
  add 198 0x38bf1e64219501557f8456574fe4219058a6564ce908c84875d4990570cdc48f09e3c4bf844c2e48f39ee4f1108724a9963b66b01e37f18222313e9591be88ba5318a2051798368dd0f17c9933d4b22a89aaed8236947541098c1a4c248d3adbebb29e83cf31cf83dd03fa960ee08659651159f6a225078a4057fc30b5225a39c2f0492bf7f46b22f2c9484eeec4818fa5b431f979147f8ddcf1c160f6d20a014c06cff96c1975597fcd6c7baf47d9daf1fab34bf0f9c2be7605d96202a32409bf473e77670ef06e77a024133a214c68f71a525 (by decide +kernel) <|
  add 199 0x10eba63bcf927d187408ad931cb26784145f1184fa267ec9d659ef9041f30693ace445ba400007d00cf1937bf0e2009b609fdf6f34d957e5f152e3e7e21eb9d6e43f310aa46a3fb7fc6fb61d09c768675f13cc1ac2a932e3236a44954c73a6602acbcea83112f1e9ce501e5b391ce4cfddf6de12063437cc3f550d5874385fb6e7ec910b66ae3d94a9b670b632873e618717818f7983680879467a74321b240d3d6d46ecd464a50251ad59794ab84b260467da71d53a18a462b2f9f66221febd0daae72a0830bd700ee3cb0bf2804853160ab935d (by decide +kernel) <|
  add 206 0x29e3c99e05eecbc06b1ced654d1bf2fbf554e6d7f05b57ea95d7b9982adb927feeb11e901939358b9c1056251039621e686b21ee79e710da55adbd79bd3290d2b5fdffbfd0baf8423750bdafb9a9ef79099d773e3835f8c441017345ec4a60387140a6956ad51259448c4467fc01aaca22d93937e946540d50d44708a22e541098e307b0ea0318964cb4e4e465055c71972ba2433a014d8df9bee232d4ef8d8e497b2b375de83646000c0a78265687e208f24a3817bf1c3cba4df2a9fd91b7ca9125540fe05863bc5dcb4ad8a47ddacfec1a9d85581659ff6322e0e67114 (by decide +kernel) <|
  add 207 0xbd62a6bf98f6469f3758eef81cb926925d1f8821fc1d6eb7741d7671183fb5a1c476553e97555b601019c8a05dc971ef6c2761c66416a7f4cf39cc4b58b188acd44414b08662735489928fb47242f44e6a9d9f55d1c6fa1286828ae4c9702d0c70103a152723fd74c9049e77acf20d3362d1f4f7ceb5c51e58b607158290fc8b8317acb67d070e8599db159f4304bb2c8232846c972b113fcf67b4b1b5454214085e719df5e5a1a16dbe2877113e8ad440f2578cccb34d570d7cd33493fe9a36691b18394268720cdcfcfedb50b59053fe0907f5434fc68feda9a4b3697c0d (by decide +kernel) <|
  add 208 0x829ec9b27a60340775cec7d84a6c9a726cd9d8107e9868886b28c74706c0206449cadaf3e1ed9a54189e3a087207cdc9a22e276dceb954c09c170de72e5031663f1eaa8d6d5e4ccfc9a0a749ede74806f2fbeab26f613393fa03d543a0cfd09c5c03690aeadb1c701da7dcaa4c6460ea7b1a27b9457806878854d697701e870ff016f7dfb2383a3f32f20971e1d8488d21e94db104c278390f41063491875b2bc9cbbeb7a2766c65ff9556ffc05d36d59597f5c02ea95048bfe87fc432d0d7c4145c95a179d7fe0b9b407282b4e35d2980b103306c7b890b168224cea1448c1c (by decide +kernel) <|
  add 215 0x1473fd19b8998a0d77fe414658f6d39a7b135e0bed0c2a9837674dd2bb48531dab38bb88180964d7160b0bc9fad2d6138203084f1224df894a9d3f1e43c548357630eb3d6203761e4030e9be6b427dd0b85d058f6f5a3d9088537e0243a119082745870b7fb6e9555f37729a1c642fd0bfef4abd2b0fc33959a63a5581ea58b8e6d8210d67eafbc34445e15f8980f527a9b43ccd99416fbecb247fb09111f1f616838a22b750eaa7018e5c69bc227b57bfd001e9bd6dacbd1d32723a45d1812811a424a5778ecb67ba7da1c68e0729d2931cac5417218149263dd993b0be9eaf722e4d35eae7dc71431 (by decide +kernel) <|
  add 216 0x62f4aaade65e6e378e528f0779054d04f88985db75e52fdedf1b6c57ea19f990cf3c3459d8b12795a1cf801da634c41276705ba3ad23d3c0dd1bf837a39fa63c74bac2aa0eb658db0156a128bf4853cab3aa63d39cbc4b2a467df5d7f1d22eed6dfbb9d2ed2439e83aa3ce88b67da547903220c8eb8d8603ebf2dd27269ae78a81e3dd203825f8a966f68f6fa3483763c05972c205160d4463e07ef4e06fa89e23de7c2941845b4c2deb20d3116bd0b4c57b9d20ef2b701988584a0ec75e5691c7e565d7d1b5051ce8fe8113dabac1a59f591c67676b5ba5ae3e0eeb89219eef9ca3c45052713f4bae59 (by decide +kernel) <|
  add 217 0x7cf67201edf1eb9eb8d85f94deae53fe6ba845ca6e9a74899a57d011892a346d6f057845daf19046f14b6885d9b31dfec2770e5b9c69095188b43c45562556ca009cc38dd1b23ffef18a7a0c530d71c41392d12614416e216d66b6f13a682b5ac6365680f4058809321b30a3e04bbdca6b16e19d765b87708bf47bf9f4491e3602088c5fa40a6f45c1b0cca70151fa31be09d9b2e9d54ffcd6a29e866742871e3e1499dce5432651b7c9e6de6f0fbf35d40f391a25814618c5b95f6f34d314efa7c51b1adaf30307fc4a8e02c8e0daf4ecee1ec92f4242f156fd8912f74b81c801ae3560ad3f032675c2dd (by decide +kernel) <|
  add 224 0x4aac42c2a73e3193305652d5c01e1834798fb22309be8999024a8ffc76ea4e053797b502333e1937e2f42d56cd273d0ba48d15ac8c8790c49fd76fa54da582c34d0796b16261fd78d56702ab66047f185f704e94ed3c2796b4849e45a753d93fd6ae6f571a51db29d43c6edda7be429a3ed9ade7b160c78635f5acac04f458a6ca5543978a20b162e79e288fa34f7d2c6f035cd905cd65b40211da2183ed7a57b16d2c13b07d468f1f3fa1be324930b2772e9e9c7866ab7a138869cc2d1f67201945306ccdb69518d8196a389951a6dac13a8b3b623e066f2cb6a895080b03301338a86db0d53a39a001eeb0aed276978e9be0041 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block225 {l : List ℕ} (h : Solves l) :
    Solves (225::226::233::234::235::242::243::244::251::252::253::260::l) :=
  add 225 0xcb0097457b87c5a0219ac3280536c493cbc3c1e8281324b00f202b70a08b0cace8afff343ccff8c4b3fe95f9ac805eb63000ae87601a549afda09fee16498b0266ea193bf3a55c4cab3807c06e484ac67a782d578c6fca9ecea8005b3960b07caa0ce739e57cdbe4e2e472dc5473b02611306cdf609c1c4e37c056e369f7872e210ade1caff4a34cde197a7156fd49efb298bf915b1eb912e056cd21d2d59d437c2efece7377fc99e15213e6bc5c8ec1999b658f874d4d7f8336fa7a3eac4c168a2a870f252064aef3961155d872d209c2d77639c21bb166ae43fb136058d5ce46c0d81cfb74275062db276c687e4a00a95ab8c5bcb (by decide +kernel) <|
  add 226 0x1179ea33d07c783a076a13802208b620ff57afab2f2ad473492414a4d683b7d8f394d1571f4c4f74a909a3b54a595f17c140e3d88bbc2ba1fdf111c0e846c569915338575e860c162cb932ad8c1c5abaf6df8d0348ec778e7915b7c81b55ba2a6acc4a4ec2041fdaec211d8f269fd0ff594be1b8a4df716422d2e450fa5dd319f173c5c23ea14a270c6777469907bb5cdcb94dc655223d0f0b1103b1274d7d9845667eea7466a25039c01bec3a033f89a683cc768d2545fa9936e5ee1419145ee0e17810d0c78bace53366dda5376e7a9743df51eab3e5002170e799518583a25986a13b37a048bee19ecfb2e65d49349cd5c9b91c010f7 (by decide +kernel) <|
  add 233 0xe66befac4635d0292620ca69e9be4d998a9cca1a5bce4240171fb07b916325aab12b099be8f2f7356926940a7a01a904803e957cd96d0bed22659432d5b2332610391c01340e106251a2af88fec075d5b393153c8291b9c61ff66ece2cf39e0a01a059ba007450362ecb538c1a9fe0392df15308bf767b33daeaed595e8efe5e708a9d59d9eaa53aef32341ab106071e5d8d52517926fb8d6859ea5f50cc3e5c2ac9feca4b485195d4ecfec2f3fe11b5af552693e3607947241a634f711fe1c03b386f347e58c7a8a80280e717cdaf0abb5ebcdcec85f09b1d250379cea453547bf8a81727ec5c9a432fc9016efc8291cb5d2553b3fc78cc34cff56d437e80d (by decide +kernel) <|
  add 234 0x3281498cb7497bc191754a429a1ac15db50fa89c867f48fd7c5e6d0bc374bb431ee709ef3fb50efe7f21ff7da7c9174bcd59130f4851a93cdf2ec9e2b4404d11cb2b8d2a94f8f834a2ee8b0ae115a575b6fe1a0fa585a851bf8eb685172a263d049a5225efbfc5e72e18d04836030ca67f0e74c8b2cb1b7d6d5544099907b93b56366f6d787e799137400969f1c0efe9f4b66b3fe453dfb3583bf695f8b7b5602d097c62aa6c12edea6e02a10d5e87ce02135be686469bd9a40ec585b5c33467976ed212689bb9b7be3aff7a5ebe0ba71ba02deda1896a29d6b987530f781cbab5895c54faa2e16003eb6bbd645da70d43cc36dff6a6ff7f00ce0183ce9b337876 (by decide +kernel) <|
  add 235 0x3648c479c65dd0bd283cf22025502980444023783c93d0a7614eee8a9df3e718eb93f3e7fce4159c9cd7b58c3e156e321b7c49b7a2603a21d09fe63cd313418b974dc578318fb8058ef1ab59bedd1c7b978f10a2cecf2f6440225bdd70f59a9da003cd5c7672042fcae8e510ea1a4abb1cb8a410d818bbf0629c11c9c6f4f0c6d032cee1e616512175d093bcdd1648400db680b000fb78a07bdeb479057a936afe5950d1b542fb0221fdf71af89938ce775e66f3a2233cf71e68ba599238d2ac50bb1a77db31ac98dc2ed85e2ce88ac93437f5cc143ddf2a20c760396f68ec7c1d3c9f032a29943e5c3853d3bd94d5f97b2bdca91cce0c4c0aadf7b5a3063ed30a51b (by decide +kernel) <|
  add 242 0x11184a19e3fa07e9126c47c70869ac0068a12ba8790479907f9922ebaf560c0b12c80f96b4e7aba302802baff57e339b8476e07f523eadb0a5dd49928d640d05fbaa0bbb1e55e1d8d07515237588eb089e6e5b9f650f5c06a8634c60c49b95cac97bdafeb80ee8a5a1661e48110b6e279579fc6dfe8d3745c847c098ced757e99807d812adad10adfc3f9169651be1a0c92922bd178b900a30396fa5eb13cdc42949a99514131315fc7596bcf3d138637fa70fcd4dfa8e923431b7e3a5c792b81ecf8e55a2536c8e4db71fd546e1c5dfe579c7cba5a02e1cadcea34d51698994710a540534f5934e3206b282fb9a29b6acb506dfe5bd232c8e0c3a8241afb7e9b1da5c052ce195eaed0f90cc (by decide +kernel) <|
  add 243 0xce3f27d65b2f61881ac0dfedbbf4d8e5d8d2092947d099bdf4c111fe2e48fe3f9c96d6c2360450baff8e2a8c3891c4c414e4005768fcb7f30a2272e211d0214dfb8e3f17eaeefe68b5a4d98b4085d3ab43d27bcff6908e44bcbce23c39af36b81d4ad5a874846f3d036247b6a1858192cf211c5d51c64396a9bac48b37ed3b39793d7f1326b79320d5b4e8b41cc878a118a6e8d4eeec720168488da74819173c67fc3e381c3e3053f2e69804d6ce501141f3d36a80fa78868675452bb7d198a320d6f746879ccfd151da6be7a0a73ae7ab22e5eab820b2ab0a9b130a07a71b56174d515a6fcce30822072f5a3e449f913f7b8c8cbed66bae11872ecb745fabc47f585c6585c554b288cbd76f3 (by decide +kernel) <|
  add 244 0x19da215d5bdc5c023f7fdd4285ab9c4f4dc52f921e29da8190397556631d5318feedc30828a86e5c9ebd128614d276ccc225bd16d1eb0968cf8788d534d310d4d64d6c5e0c3cde0a4e5e835138d85951cf5ffd2949c8e670b348304a020744c9534d9a984d83a33ae5883f44b248615b91cebc9a2cc3ff11673816b4f100cbee3fe9ba8ffd7f5dafbbe6e4cf68a41a0e232032c253af8ca185084b4745bea5f93de8492a19e9a5e1e2fcf3eb8501953f3a0f687a1511e48f90024cb4f085b7aab004b416b57a4cf4bd41cac7b5ac1d32ab30da6cc6bbe916d94e9bb25e5f750740834bdd1d0248a8148dba8737fc1cc3bf72fbe2008abcbc17763fec29c3dd8888bc7b1d862a9d80dbd6cb6523186 (by decide +kernel) <|
  add 251 0x200cf6d72d1c7974af8b343fd770b06ddfbe607d704ac4611e24ea38de99307b8165a8a6bf74b8beaa73cd6a90830435265c4bbb62411fcd481e81fd2edc86a98408cd24784e9c2edfebff5c7d0f6facb8b537f09290446b5bed5755c9eb10bbce07ea21a0f4986f00f8c72fedca72daffba4f0cc3c16be5afd9901b853c204d9a0afcf7cc9c3801914483fccde2a5cd82e1d3d9d93b92b3046bae630a1bf757b879964e6a6186cd334781fb9db48d6fe5531fcb87dc1cfe41b7b8f4a8b5795ea8e36479af07102b4f68c6566bfee8d278f8851960006ff529071c564e0dd5b10c1442d823810343144156ac5cab2e0750b9796dd865be60a0664fff5104b84dd0126dca61663329a161575e12006478eed677f505eba11 (by decide +kernel) <|
  add 252 0x97ce4cf1e27af91260ef8add76c72e444485301106944b9755711d9584623eb34e7dffb2775ba2d995bf21b4773a6522a469643918edf1bf612add5135e467ee7bb3ccc36714ebe03426785eb2e0ddec0551efe4aee09828d107ff532b7763a5cd0d64a8574ff8200847540f3abb1e8f9fbaf83d44c0c2c60fad73535d3a60249f9a8b5d4e4fcecd0f6c36a29fe0cfa4534873d721d6b87dd41f279fbfe42eb52b6f7974e439191e51df7e31417948813c3f5899ee878d2e557072701024c192a624e67688562ccfe65725d3dccab7d03d58081d86306e4f3b3bee29ea181abc123c8475055db6a46fd373aeaa43f9e62d73b8643a149bcc74415ef4d5da407225e990cbb0052b32c348681e2723113c591fd0f93f9fa2080 (by decide +kernel) <|
  add 253 0x33feb68ca59078fb6166e810666c7c05c6df773982c6d0c899fe1f12633615514930728757ada9f8bf9209dbc0c297b330dd262a352233cc08968dcbddcaa1d0d7008248d6cf1bd946f27faa395877c44dc963a55c286b069ed1216ff8156454e888f1c4f2ce5b045b31617663623eb61d88fb01fda56992486f0e57d62898e2c5ebb4196925a2a674d84b7ed3b30634057ae71726fca11f899a5020f6eab7329bb2e9e7c060f9c4442fc56f6875752d5be2d674baeac3a56c8c73a1345c80a71acafc28d8cb6d9b726d2261cb080244f6ed99345c22d3900a5b1ee2dc8acd29c280d1213c2e34da6e13555c46550044c00aad3e8c5a23d161f045317f863dfe752758f32c7f33578af83bdeebfe859079208d4ca5f675a5702b (by decide +kernel) <|
  add 260 0x528b2681c0698075246bda58ee97d25e2a0f4afd22a5cc4c3cf14e8dc365a16dc287aa20328958c3f8327dc15c2689b0906890a8da6b61bfc721e82cbec8cba145728832223a7109798e42c400551f83b5c241fb49de8159bbaa0c6294d751dd762a6c33a8dc49ed735cf16209338aa74d2501498a919174daf6b92405c28d391b21d167d6ca03e16dc4e0cbae37db5b1b1e4e9b0f5eb4b012f35116824e9a3d297714a68c48016dfc3a633c4d2a2d7197a7f005bf639891af478eeb0125838541ba81ae88c268fff498df1732ccbaac46104ce545f07484127e756d00c3a1e75cde502af83750d40be1a3d69a13d2ee0d09048de0042265235516bc8a95527eeeb3de3b7b65f15b0eede60e344cfb684cb2681d5f97372f768f8229422c6adb10cadc (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block261 {l : List ℕ} (h : Solves l) :
    Solves (261::262::269::270::271::278::279::280::287::288::289::296::l) :=
  add 261 0x549ba8ccbc7d6dbe56d5e5c6f322ce397d6090ad04b1fff5e2999de2ccf2e38cc26c52fe5ffcda349a5998cc6ea7d3d43a55889c563955ac40e7eca76dd78b4d06ff4248428a42537f78c4d86b464cb9808fb7523f228dbbf5f69218d1ec33891d6002afefc8243b5078de1ace12f7ef0fde7a1cae52487d1277ea8d7d3faabf04e19ef30b04209534b5b6ae8b40fd0aaced146ea181c95503249f93ae2c867cacc6deddcdde593b9ce8454e2944f872f16bd60b35941271abd0190bf0ad7a16ae8d4433ec3da8af2c6fa4776898c4a3a5c5f6115b3805db30ba184595113f0f899435d2622709042b8ce9d0f2c19d1e22044cd35e6b5324992853a9f08dada77905820cad7019edd6d3b6ca81f776f6322641447cc1ffe246d63f0a70392f5b53cba27b (by decide +kernel) <|
  add 262 0x1009bb202925260dacaf6a774385a3f243c5e0bdce931d52404d768caa04b9be5366ca1d1368a38f2ed792c79ffb8c5111e83d7c7cebf5afddb57c793271d0f5c9c2a85c2fb6c4ebd8875b4d740417160aaf99dc30254b9368a95fa904f525594a56f7369b36826ab661efe8bc6710ab4e9ba9284a799145ae8e756c3141376c4c80d2d62d78a13dfd410499b89053927dfdad7e6b21919d782ef98c80a53ecf2281442a10cfc8afdf7518643271b000b491328980170418497481a6016f7fbacafba444c82cc7aeec9c2e31c68d920272adac92a03923037e90b31d414a870b48ebd4c8a9142bb942e054e766baf2c0a2e6c4e009a448be52d2a8f0b7ce23abd4ca2d944094b84e2afe1cc6b3072b11bb3716425ecd3941e21076da84e593c647e1eb68643 (by decide +kernel) <|
  add 269 0x65d1eee00e8004111468f552eee19ad86015c712dc14deb7d02df17a978231b291e3ce832785f68316baa54eb2ae6e6c920de8fd2c96b250cc9b3c7f6b00786a85887ec32f925cc8a60fc9255cb852ed836d238bef8c226f8e1ace6320a7c198f9fed7b5deca3ce5aa6a9761d3d268c62810856dac3dbeadc40e79dd94c0d838c94e7e3d5ae65efcbf59ce2c27f8c39cdeee86fe4a36385ce4f2953e5935042d37212ee60078f6b92a3a5300c11d298adc0cb8efd68a8199993eb3a8ca7dab20a73cac51e8a8a3d7782aee60f3f18487fd14ace014aefb3044c08a6a2fd80fb9a68fb874c648005f02e52fa57fb357e4a81a835d9952ea47c275c4b7d17505053985b036ac345cb08d643e79e8413f01e11358b240ab8fe0d4fee05fd521168c3ac925f1a96442150aa6b641805b1 (by decide +kernel) <|
  add 270 0x6368065a9e5a85d27fce96d32395a69053015a60015b498fb186dd4671a2fdaaebc2cdc8af70cd154d1a78387b0f1a6c72a32ab3f0350b61b4cedc0e662dd31b483ecf916a245f10d2012ed841a39d3ffe7fa76df13a20ea364058202392ed2f1f286e7b25dae13691ed4477f0168240bb3ccbd08e9d0fb01f015ac0d4e4d37ad165d7f531ae0ab359ea948a7bb278d802a33e8309ca24666446827de0d58b5b349985f387e06055e3e26dbc506d17e462ef7dc23f4a9ef594ea7c562903706718bfc5ad3da71d4a2979985cd147fd9484060fad83a4504dc9f26c46f2a3a3bcd5b068a9993cc2ebf9b65ed8d21fa3e61bcfb4146d0df995833a5cea35ea04c263e164df751f583e27779403e2fd60777515670e6a252560faf27bad1a6a1a16cfef313b720e6f742abf648c1a238daa (by decide +kernel) <|
  add 271 0xaeac3de29e44e083544da578799ec8419366a22e5acd7f4364a9fb6e8d024a48a720159edb8e093e1690e55be81559654f97556d7825ad302bab0155b4f4a42ad7de4bde4b6bc1bfac5cfa283ac100acea1ee3c28a3d35fdeae96c2c68e55575e31f9bec9bb993f8c972ead9bc0e6f908331cef868333e256150fc033d6c67515556218e5f07020669f97aa9b2751b4a3d7aa1a0146908a7a517ea13058ee6e2f88230450421d84e331b63f5ce86ef93823502e2377546177b8da85b7eb93a9fe1fe33d7f8702399b3f49bd97220ba1a8db3df26f7c13a206501fcb90d857ea55b3d4cfc86de17ea5580708503203f1db6ddf8b49374838440e6ea8ed1c1f2eb7d0d0c9a04ed8f908579fa4088b4c3c0a95d0b3366657ae3c66bb74dd49760e9c213e2dc1d62acfca80f23d51558e174f (by decide +kernel) <|
  add 278 0x1e90dc23e13324fca11b77d3ead7b07ade1c91b3a78239fe1c5fa7ae2a04444d932e0c67d06dc869d615b5ea55165c153e405599c6cf2cb6139d0b4d837b99b83bd164f02b0850654c91c2a11d6bb81062c6eb226107a2d4dd5d59024f0e02b64771f772610c413ee8634aec4fcd5ba1c59ac8bdbfa041be4f0340b7620cfb90e51af28379dcb5df67fab2cbf5fe3a7b00e799a0a4953a8a6a434e78f962d897a0a5d94eaf47c0d3baa2b59b99f8cb37bb1832a3d01c0a31894b1e14a00a5ea6441d6f929411907b3beb96168d77c74d0f7dd793e6ac57e8ee98ecccfa1d2482378f83d02cf893508365fea25eb1e190f768c666690b078ec723f6f1e215fcbf3f4dce8e608a0a2ac85ebe7f12749122f0fba51a4ea1cadcaeadc8292d1b5cbf88066a97e393161de35355d34a386ae34414df93d9c38566ff63 (by decide +kernel) <|
  add 279 0x1ece8101762bf102c4485929ecdc7d0c1c03796d4b001d976e09bd0494977f0dd8d55789f7dc76339dbdffd097a7ddcad8f1153c78bc006b871df15f9ac9519f4583ae4736e479f0dcfb56b64bf45ee61498967c47be8b95d77ffa969342fec38fa1f026dbb1792e50a9b13022146f296b30d7a879aea2c5cdb6fa5c8969422960f9a366250289ee365aefd85b2212e3e7b327dab04719464f529c68d6cfff3427cdba7a239a3408443886af622265d6eed6e92f4c41b9ea3f5e8546174f26e7946bbcb89cfaad68e1854838fdcf45453a599cf11694163c79b70cd9f53128013b28bd78dc766fe224c895f48a1d01e30e2cdbcc197d6a1a46fa20ee08182aac2aa1f5829655c327388d5e130af03cf0680c4ebf7d7a1a4c88ff3f5a4dafc3e3819ace54d13f3b34a07f3cd0f050495e8192f306bf9de9af4fc6e725 (by decide +kernel) <|
  add 280 0x14fbd3b220d49cd59e01ed0e677dc7837320e3726635380a6db5160d62dc4990ca664a6982546d571da2af8a3b3320f264da4d1bacfc872b535ee1aff9e65a9577eff5ba601bd96e916d98208d68f80d9e7c690faea5fa08934af6f5622a9640cc7d35ba627f94d31049d3cd13ebecee7ec1ff74f3bdeabbd17c0bab8677fb542407d6617ab8681975a11494fd28ca48552609a006e061408739ccf3f3bf7a3765ba90b063facea5c5262486ad6f2b29d1a13dd525cdf99911e7a4b822c42380b08658b8fe6ea2aaa6c65ed7f297045822d78182b0e12343438163abb245f2332e9122bddf63d7cda87245949195def4557967a3e71251a5cf3c2fc5a724596cc1cf35bb913a388b6140c16157a336ad094bca61c93307f7a0bcde726a4c107cec1c43c2c386b2fe02155486e27286ddd07dc4cc7bd367806b4a041990 (by decide +kernel) <|
  add 287 0x22d7397ba634a4651b2c56da46612fa4e67d8e306862d0ae4f2c60ff0aee2ee11c33d32b6609d5f6dcef7cee65486d21de6456231b04cf88b8e2b155d2e3b728d4c1ccb093816dae8b5f4b980ee2517ebd1f2e25755ccd1293447f11e137432ee6b7e80eadc2f62dfa4ced406f4fc6eab9940afc955962b4122931282f6391df57bda1836b4e6c1bc0ba92c777c77427176bd46beb94eff8b2783031e466a29c4a168159208f7c08ae4715657f2fc0ba9f69632f5a61faedfd9a4e9c159c21708ca742094c8fada0449d59b588ae4bfb59e7263ac850d6bd846a881c1e441f9a64db6a1fcc64e297aad3ff6a8796ac553a30da0028ebff26926d02c46bdd8d900ca030cf65abb46184c6e67147f8a86f6f8fe08b00661788e470c697281f4da18e1db9088c9b52c34dbde98886bdf167f26f0845b4adb968c1e513cb3dec2a64de12bf1bd7e1d (by decide +kernel) <|
  add 288 0x225072b98e64d7ff2f65d7622f7afe717b78a9b5012c60843a6ebb7420beeaa6da2d261519205b75ae28186fae7d826dbd9bc908d4e795ccb29d6c3ac35fce100a7f31b24380920c077fe10e48c8d0ee2df63236dceac2e1df16a5d0f4f777bfb170428c2278b16f38b09cc934fbb6b66995caadf3f90f7e5eada12072ca195603c5827b05e2aaa55afb2dee4eddc7d10ee1d0ce0ab74c7f0044f312b7179921cc114a49ae0a1a0aa574f90378119b40aa568e40e241c9d8362768f339c78a1e64b00e5fe1436f3ab20f2c882bba0585783e0783b92490f7538e26903242877216f336cb1b84f9ca871b9c032775070438ba2d7d32b57ec5883829e24a49f0a2b40053ef09bb00823fc0f7242f1fb6aa8d7597adf161e9e288126c8e9b5b0f959614eb2d3c883502e3e6deb73b1d3db5a7e1b1c251f6b0c79ea97381d9953de6490e34330e9323c (by decide +kernel) <|
  add 289 0xb6bb70033a737a65c0f4c2a3ac746fe1a79b35aaad86a0f4a9c106c64f5e8015e60972218b870e0ae4341eb4403a46bd76ce227ec1e8ff71c8667e5165071069724aebfc43f03ad031a502c640cc58dd2ce595b80de53c437a8d2b70a676bd87c554cb5d56e092de6557e229ad03118aec5144cb4f72c41a3e6c2cb763825819144aae5f1bcfc5e952764eb31a901ddd86bcc7447a9e4df5a3695634ad4b16665261f50229da47d4c5383f48678f6e619d30a1c0bfbc00c5d2bf31d30ade56da121324677bce50a55b021c36885f353b835310de1bb268ac80ed285e08d94b6116532b58d7b6b7e642cb6a3d0b5a3f85bd788b5df885d155d1e9baa1cf32cdc2608b90dc9da962d5da515b8a424dbd5ed331d38d91ef4167e54316f3ca24beb24af528512a9ac28f7c3895015fc20cb33b0b05e141507ab221c187aefbbf9f27a5b1abfbd64be1ec5 (by decide +kernel) <|
  add 296 0x24681f44817089b2a37928faf7a07d2844bf26a78a5e347807971720d6bd6d6d5c2e177a95a43510e564779012d8c5532e5cad975467db1b60fefb81a5678cc934b71b2baf124cb5ba265bc8030f97669a7e9e4a0702239daf342c9310bb2adf081b6f43496db260f0b08cda518436488a484841d0ea58c40b2ed32e75de9e3c8410140543adf793db134090dfff2e7f3a5d1a943914d9288c8232643936a103c86a9d16c366e5d00ce4800c2837cfa463f9bc53036d7355ce3adb8937cdcaf923a978b84f35b93a6b770235dea737dc6ed23c43144def90a0d1d7f946c4ce8f992235404319e0a323f593c709ff58df8ad8fd905d2e6ab4d0533c0cb7824d5fb4a476d59c207a642a693b0d7b4178b1eccd99cf8e888d51a5233e51946f3af3e7e09f45090f6122c231ff835e7a2ee7dcdd57484b406366d48eed12d7ad235f3d4c47bf285573c5e917adda0ee8ff30ea37 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block297 {l : List ℕ} (h : Solves l) :
    Solves (297::298::305::306::307::314::315::316::323::324::325::332::l) :=
  add 297 0x9e813660739d298592d922669bc4ef5cf6d4b99bc747bc79403df0f6d9cd0669d34dde729ae6cca44d1df9b336f3c98ade5ae7523a06eddd6e3b752fe2a6f6b24b1205c6900dd7eebec1aa2f9e35a29fd22c2c6061a347c9c258b954384efbfce6fcc1f4721be655d82162f6db4d294372da1fc500df7d02aa7978b7fe2b1e1c7d2e9d3ea88941fa2fa2a49b81225f6e7b88bcdde2f27c517814be50004a1f7a61ea65ae33465c725b7ce39bd2b168ec25d8e9276fd9c8417370f8e6ccb9c13edf4d9386f83f8ffa3a941931b3b7c629504319424fe34fa9a33f8fc6ca6d46d3a84f00a90723c1a31fb152ad88997f640f1f5ac526637fbe95382905231348ae6d8f256a30e3ef29ad0f9ae363247025b7dc1019f55441c77bb6c1d8dfaafd06718a231ccd3e48da7192a7892f358bfab71d92ae0b2ac8b9986400d9f6333ebf7b8f22ac03aac16883b52ccfbe80315b238c2b (by decide +kernel) <|
  add 298 0x29b3ddd42b5328be5dfaffdeee9bb41167bead4ad1f4b4c1c9bc42311e06a7cac4931863a08b5d2cbeec2cbfa63eaf3322c5130389a6634ed9823c6f65c9b66a9c8e97b149d90384cfce344bfa3bd5cd81084e170b21a61b2ae5fbd25f5441d5e3ed9aca75627c52afb82bc579e74d83a4f80b587dd17905a29f2f06cad3aa4ab22a2f672b105c47e00ff92e2b46441346605db5112fd5bdd0d74002053e012c5eab0b313e31b8dee995c1312c8dd8cd6dc844622d274b1d050acb8a614132e4ef27f270de0d2a54e6020f65da77870772dcd384e7334abca3b462f0b35e12472695c90cdb0398cf7d8961ad96b74639b2aa137dc65a0fc914df1755031edcc40af8429124b984410cae25f39b7d9f1b7f618c704ac79ad68c749310ac1c9c09af06ce74da55306f9998e1e2fb1bdf4bce2f7350a5f3a84f302eec97464e3814e36accd545404e43744df59cb4f3e808f4de3db75a (by decide +kernel) <|
  add 305 0xcd6abf02c168cf049f61b1db9b2a45267fa56d6c9ee34cc724d9bc7f0f338ef45eab2828e51c9442ab7733a658f5e5b380934b6a95d6d6482dd2044b9b14ddcb5941dfdecdf4020da0f36e857566b65deba0aa0755223c58c3fca9b49f09f8dcff6e0defc3fec1d17b80b3b78bce9ed21989f1b5090d81e8b1f3a57c4ba37cfa053a584304b76c61ddacafc002453b0625c21d931635504cd51d412859dd0747d9b70a354b4192c3d0ad61410736458b752d1dd4e4240b2b25d94c6fe41c0eb06763c54218692a0de70b5beded5bb859d9528b723b16cbbeed4d79c215766c36b00742db312093e39c314c1c777dc894d5b479051f0df894c52a9d104bf51a342d21d04b539d16b8fd4f36e133247c97d2c78ea4051a5349927ff3868058ad1f5151d67e568a04e9a370e37a482aef281c263ce4953095014859fa22c92360cdd336a97f774eb62da3ca4f1eccab518c19ace34e1953c921052b862ec85b (by decide +kernel) <|
  add 306 0x6517eda1b31e6df4aed95623a6aaf74e4fd1ae47438bfddc6906d237c3ff71f527eba2b4a7f21d96759cc4e2f9736bf3eb1fcadde106901860cd2c5f10d67631216cc6ac712e5e3af4c34814029a3ab509201680a46211fa50dab392b93f17f19fa3fa53d4948096eeba4fac13134c9e13e902c8c4e97718a96da8216c0bc4488848300ddd391e8e79df6cdc8d3d829b624a57f5bdaa91619207da4cb78664386431f242799d4b8d094bcf00935b8cbe515356b1b2db3b7b8fbf55a5422eadd5a3793c253647975402996653dac2edf6214543c86740201848e38a507fd507654138fc2570aa977f84792b0cf1d0c5fc860099e3983a4e2543ab59342421c36811181a6a48c79afc06bedab033c31e45bd84dcedb2e1342f07099fc3f4ce6535f0fb07bf6270b59bca93db93c617a1b4b83ea89176ca7554ebaf1c8e9e83f06e139ec485ebf64644361837ddf99b5ee66674053de5fbe820e1c84f45e4a235 (by decide +kernel) <|
  add 307 0x1f069ef95b419cd1fe47c4fa0986bc6ba7c0e2a9a850e0c6aefb38bbd4273b4e7c9fe9f2578b104796c6ef62c78f65d7d5c1a57c806bcf8490581342ec46c0c29d7f0010ed3545046b9fcc21eecfe7832a0e14f524806450d13dbaa5ac3bfddbc5643fd3e78493486a8b8faae1a78e43ed6eb7f5d16a17b03315239839426c07300dbf9c980368d1a93db39e174c721ace92794c9d6e44a21500bd27f3014f2867821ba6a0a5af8d17215e3236f6dc5ae9725d9b5c47de7947e1f6681b77e68360085fb1fc03f0b1c35116037ae732f245cbbbf1c42169865bb57656f361600892677ea8f49709b9fc28fcd9cb148ca9a7053a8b9c72d9bf931aac62a16c59746d6614d8d59c53f7c28ca8438c0d3ee44f8e26f2183ecd24cb969f87ecfa6f83652978f9327fb6a8d0b43bea3d20cd21654ad1094dffc398a4aa6895356d375b1e78b1869cbe0fbcb8b9b43f09e67b21b1955ec5b6b0d5d4e08f8c48bed2ded62b (by decide +kernel) <|
  add 314 0x413228e7aec65d4a97f9c8fb123aaa107e0ae8614f2f98f95db471e0b8c8fb1d1fa697651e4fc9d0d47a454f37f1a35664848b28c2dce120d27d1cf746838865ec57f116a8595a8a9e48ce2fe4b3b70916ac4027d9e3562895a66f82fcb77fca9750f55f7534e8de8769fe877f70a2894352f8f64a5591a07486412bb6ce36ede337c11d35730b72310f48adf446c7b9f8835528c39dd799a6d1755808abca18acff55e4e0c0f7859ac1195b1b9f61ae58d516b4328dfefac1bac9c5574e0035e323bfa0d76b7852bb5269ac4b4cb83fae33e92d7d970d6ae18eb5af61701b3b140929736c15e6449ff9a8f5f2819807ccfca6fc2496a6e401eea486d08d7b817ef1a7321cf0a219e666a260f6c0b4f76b5de5cf10f4b545ba20f6a7238f0391734d405f8d7a374cabc8b9437e62b8b5bcb45424735907263f6ff8fe16b2e5650ab4e98d187a36df655b02833ee1a4642fe62ded3c4e600c0d3d2350e2e417b41639c2f99cfec011359f (by decide +kernel) <|
  add 315 0x1c6062431137c49dcf6af4b272394bbac4b685310eea89224587df47895002ac70021927bba3565d4e553dc4ca813280a36979bf4021d1ebc974f5d8f3e344262cd0080ed60cd00cecbf05888b06870099e9261245f74436b89c3625a2faa5a27251e3bb1085db1c70ed666bfe9ce3a37eaa7f29c8acc31d785bf5cad9467b9e44c695e7592b15e7bab1c9f6dc2b59924f8d66934e7280febc4574c8411b8a338263019b076b488e1e2d56f184b774bd975a6399d7df10e727a5a333075ba14bb08cab423333031f91d9ae582c631ec547d6729b4e6a98510986018e279ba5f1547f10371adbd9fec5fc082a97a08ecb1ef49e9508e09bcc7b810aa73334031fbe4eed2f9b5c226bf37f58c412693806976bc60d99685050e958968c298a4af4c7f8a6566e22eb9d1bd4d5a9e4d4c03ac23598e1e5c4cff29bcf4b56167931907d26536a4f7e438268133a6a8ad929c1e99cdb03a6eee9526e606673d4e7d6a984ce2b4f323bca754193fb (by decide +kernel) <|
  add 316 0x25c3d873bcfd45f7769f881884ea5241c5e94b2e5207ea207335467980c6f5cc7316c5ce36d84d52f0d28ab90970d96d1f76798af955929d8861ef378385d3c97b58f0d3d066b438ac544a0362ac542664b711bfe16dce2e2e460132ba27ef9362e2408ce9523ce3bfede3fdeb31aa9705eb38fce67bb054fab8ab5a14fa31bf811120fc429b9ea38ded75d9e7d8cdabf706ada4dfd926819ba618115c6716d279da634af1d8f5249bfd1a185ea79fbe6f6b9e88b8afa86a79e13ddeb031002c591a949e4fccfe93567d17a6a272042f868f63c50463dae6eb3819855cb008cfdcc5290270995a2d2a682a404f7c09cc2b1273026349eba43c47f49d8e077f3419b8a25605d418094f777a968528fc4f54b8a6ddf20088991641c7d2708ba2f387cffcc96db1a71bff9e83345f0bdef7f6b5784ea473cc4af005d0dc69d2f8e60d76719fcfa630dfe4f5880b649f3be7fa3e500e5ab13726c83bc19509be7894356856831b143e2fe586a5cc6 (by decide +kernel) <|
  add 323 0x8beb58c367b7fe24264541c1d344e06343ced7738866797ac0889842593adb5c7b41a394b3ab96a9a5e04ca68e999fe45a3688fdbac73e956fecd0c62b08e9ecf44817f0b141ad69023a229b5979a7ab26fbfdce81160fd9ec95169c968695121366129fc71c93a2495c07d18d64fa586180b6e8960155a03c09b3aa32c40dd24d8e80c11232f7f2a40ad1e813f595612361a491dea1909543e6d9fd83803849740e0b7c356e34302938de1342e862de2cb9bda9308139a20d581ef79981734c66488e49b53c48b199db230f5a72067ba7c3d690fe626610f1705a207a2c1a507aabe6d85314016e1f59b7634dc224d15cc0760c5212943464a1eb6eacfdad141e60af1dd6f0e740622e03a6264a6917f57a899fb878802f4ad979b4e1126180cdc85c9c09c4d472995d18e82779c1bfa4fcae3eea28131372a99e030d500b5b3f41ca91df996660da0636560891bb316218377d9c6a98afa5a17c69693b7f2123deae75e010c1bfa0ce0f160609b615b296de0d303 (by decide +kernel) <|
  add 324 0x1178b4157b88ae39fc79e29abecea5c7cd0f016e7948bbf3ef82d5aa3503ade4ce1960d538e2b3c0fdbc8697fa5ee6e50e903076eb3a1fbbb33cfd1a3688bbfbc6c202a5e44a7d0e7e4dc16a75d758818c6c9ab3c82870fdbde29d0da34b6bed811e4cef1341173ef68da9805bd9739864ff7cc5a9eb38a9d5a101d822387d5355a6659bc4e7d2b477c55336ed6b71d7570d9a1097a7ff195859607fbab540037d18d4b09cf6059d3cca832d82362426f19d8d477333cd9cab12931af088ecf08370c796125df23f363860b28a768ae735b9174d42cca6460af32c3a2b7a84aac499d315d50d3b5113a0bf6e825e7ce86c08f42b9b324748f95aa43aeb8f73c0245a99920607449bfac43c0b7288f2610cf79aeaf736dba02072df737f0fd1291f6eab935b5c365ea3f352b13c44325d7eba05c4a8134cf2083e46f5fb26659ccac2909c3823f9eba3281c5ab3e44783b1ba61987591a4c91686ee2957a295368a84a4fdea034accaadd5ea525657954210a59f1dccd201 (by decide +kernel) <|
  add 325 0x110c77d322e24910f48756afa535f3bdb37d2758551bebb337cf46589d746ffeae6e33b62b2b5b9c1a43d73084d8b658a93d7e66205f408d8672beefb5a804ac3d531ba7dcf1cec04362cec3ff4c1eee8656d914603986c019559de67f105409f3ff685807e1d256e75f690a3bac2eddce27868ba0162ddd35a0a987220c6bcc5396d96e7a44c792e4101279630bc4a09b18afa10b2be9148fe8a67a32055a1a70a0a2371303ca921cfb29f957546229f9b5f18b56a24642377f02959ea9987682f84014e85a6f5a6fb0fe6eab068e803860c27f233dfb7fba65902551e4d06f3d1d5e56f6bea1c64d25d6f938b430dc636419c10ce9641237a70e778c5b67b52cf5857ec2c4ae2be7ae72a1b9559c0dfada47e751c983b817eb3ae31e445d00e401f4fb6d83cea2960e5f9982145cfa332656ff5bc2a50544ea9f6531a6364f9191b0463043f5ed6692174b8e0cf06de1b2a19196612dbb019904bc2f9bc24eba0bb0d570aa6ca6c132832bf06482abc0085c937a8bc2b25 (by decide +kernel) <|
  add 332 0xa5f6e080fd34059553861dbe8572aa7edfa4576f9c08c8de69177d83a662fc5c057aec4e31147dc62febfacd826b8f7b24ccb93c4d1ffe3bfb819f7c35ad8317cb7562f80336be3abf7407bb20df01036bef5e49209114316fe99eb46e412f9d9ad3f30ac36e6bf95ab5b0b92237d278d0ed2253f16727cab019e3e14592b085db1820c269d4c0e7b282ba8698e8eda3efb87e62ede621a97668236d46deb547bd4b59cf3e1f90e310719d45717d3f18b3e96e16759244cc602a3560fce7ee196d42aa8f0fc26bd6f7e35fe5ee7a4676275c01237a6c22ce60f32c3e3a281d866387f959dbb62fe474cdcba7866bcbfa21632d04544d3c43ff7be282aacc1810752dbee4cbe6424b85ffba2409ec2a07caa5fedb903d14e73270a14ad7c15d6010e0ce7495e263f4792a74ea70e27cd544092354211a70f7c257bce5aa5bbc7a51bd79794baa3fc22a44d248b2e31b9a5e55d0488a747d59cad0bac594cf3099812db2e6c556856ab1a67da15b2aee202b478bc52300a78ff6c14ce8ffd23fa75c0 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block333 {l : List ℕ} (h : Solves l) :
    Solves (333::334::341::342::343::350::351::352::359::360::361::368::l) :=
  add 333 0xa7f58e510c92fd6e9eb906bc9f0388d08fcdc032c4e42b588a6aef814aef879467c76e6472a17faef45033df5ecfe91f9076ebba597740ff48cd31663ca0f8b09a2a99d5a9e43f889ba9db74b1cda6b0a4789097d4b31e0cf4b021a5f1cfff3d86ad8e6434b44603b72b829bc447552dedc6368cf36510794813e6d90565eebca40471a8ce9723070aba785ef6cc14b0439c4dadffd364c625bc3a3aafb3480086b75b142d1dfa43ec40836abba3fa2283dabdcd95a1fcf99ecacd10d7c2d11764fc6585126be57ad1ab0401f080d013592f55b675ec54b6cf0585afcc88ac4936cd58911de1f645c5c19f891302a4d3231999faae0f060ff7be5e0d50e666a445a4039960be9401c1177bad00bb1be976bd7586819a5d2033499c19647b14e0ef3f8889b51457c8c91bf0975c712b4fa0319102116b5ca2bc42fcabc0f31826e782f8a86a1d3d1f10835614939d90aa41d3f4aa86c0a8fd6d0ee69f9f2733657c0e62eb4fb6dece659da4c40b6dc44bef3b88ca439ae7bc0ff10babd7c02fd15be54b (by decide +kernel) <|
  add 334 0x2061b9f60de4776b676ab6775b6784c8967e61952c65d145b0569d78a79ebc101e164706b956109bca08e405ce956d55db6f036f39152de66f0f7e9577b909e159f7d29185daebc6226cbdc95edc32d8645f73bf0a97e374071adc32961a02c72673fa0c0e7beba169e5b4a7249c56f3b808e93cd967745cc97bb45b585be9191a7a1352c67c25e6f80069e6ea8b72efa45a6234350032fc87c0f5c12669b0c9fe06f2561a6945bdf9f12966d5d1c734d675abdeff15dce4d7dbd9c49b8457d413b8b9bceda801f68c8e27b31d042d8400b53e9dfdac7567e7c32fb274f76a776cd357e7356bd231f7432a493737d7bee0de8c8d6be860464cdc79c886e98715fff32a4b0ddfabdfcec43d28800eea90b4a1189822f816189e5ebcee60b4b70861d28f68e24f6257b92f81d11f79f092564724074df2d059b25c12c939cbce90dd8bddee281542659f029b3d05288ebda5a6a928f018895379e200b4f92a033a0a5b7c189b5581dc0f329b4e3a242c69a233b2ff7ed54912fdb8eb7c89bb089c37748ce80 (by decide +kernel) <|
  add 341 0x34f7da386b070845fa410a822e712afc487617cc58f56531aee57ebcaec0140b8d58184db44bed0d475a66d5cf95878919633ed9726b1e9bfc91c54fc33c75f48ae534704d5beebd53536bb48777d943c786e8f51bff91dbfa8328d412ef7e9da45f5c6507d77b7f3bf7e9770a3343f396f54b9b268d8d1926781e53d9f82a49c5298b7b324b16cbf17fd501ed1e1c7401be13def5a352678eede80f5d4b3076367b654cc2fbedee25a46763793aaafa4b8aee462cb363053972d99831eeaa3f74caaa373bb005234eeca3fa26dd74df934b04522f8a11b9030fc17fc5d142227f037042d1c2bbcea73af20686b2d1b276aacda0b31623bc49cd097f0f22d0a3f4f795969ee991a8ac89a7850d221113433480fdc5a7f13f6fb8b7cbd60684b1df0591da3ab658e2103321cc1c894fd8cd936f24d5c562a757ce4606667404b9518300ef0bf09a9c9cca8d433f75f13b3206d328f8fd16040a0a6815ac0e5ab455778d185481c6d751070d33df19d4ad2afe92f46da11e7cbbb13d7e20380be740c147cf1dc20be718fd79971d99 (by decide +kernel) <|
  add 342 0x36f31f2a151226b5d1ee83c61ad936e9787564610d80a2fbbd20771c127e7ca55b438a3c3c465e62c8a60b40082df87977b764603a8c41317ba598acf860f5ccde350cda1bb7cafc8e61970df3da2574f7d1b96de2792fb4ec6dca08f2ae077e0ae41930d09371033193b5944cfab6c96d292b121f6d22d9ff47d36bc7f0efb99c1be549ac7b4c43374aa3908425d374a816e770fa771b8a81bdfe348665a97015148b40655567a89e6ca8571e2d0974b6ea9b1bf9b33eefa3973d99752f69c4c0ecea631402a53458ae013a781975f62a990edf503bd04687d9f1cb91b6312f8400c25357ab35ff72f5d3f4fd1eddf0ffdcd988771923a191cf436ab7d1888dd03c823c9b2a4eafe505ab32fdfd5491fab7924cc098964e3c5a543e9b4ea58df6feaceab87c3bb54cfdc21922d0b3bc899edf59590aef7b5894cb7a2970af8f3d26b6a87f562a51d11cf32e7eb6c1984a017468056ca3e73c9a1e8243bda0cf5d8cab506cb12bfcf37549a9c7149bcf2b02b355f325d987da364ce819ceeb588ae1fcd608ee21e69cb0a29be85d854 (by decide +kernel) <|
  add 343 0x40791ad1b93cf1ebfdcfa6d4049ed0346c2bcc32e98ed663ee7878571830c66a4b7804e5bcf0b7d7f79937caca25d75b6c15eecce80022bef164e980a805ec5361cb019a944cd17d3ca4157df2d753af9b8660252bff12f303b698b99fa15a5550b3ffffa5a49fb94ee2a4f4f7177e3922ffb5ad3bf120b7e0cb0e995d3811fc6dbc737b9684a4a9fa39b138746d3674171817ec03c0fffbd4334967ac64293087db702e2c56d482667b85a63406e321a7b56f41b139504a1a0e4c7e2dfbd1c678c471a7f3f7803c7dbd53714f995b0301551374db42067185f0927bca380d4dc9693a6e7cb9f279bf091e549ad1a536af3bbd3638ed6f0bc0b3802d65c1e41bacf65fc1bbbaa9203926445c22be4df9d9e16a5b259860a4842932dfbf0976b61477810db6ecda2ff51b21fc74a194c3f8ccea7a2731eeb812866b71d3f036bd324c6c500f1f7ae4f7c43ec967998993bedb23d1a065e20e25adcbab1f145a63c97de472d8045e4a1854048321b18dc5643daa4584360e8706a490dbadd9da4da30f7f05fefbe601128fa8e1c38787af (by decide +kernel) <|
  add 350 0xaa8f445f7120ca6026eb00dd00711a366baa29f9a613f10293dce9a0e92145cc5e6e9346a7e191692fde69dd783c3dbf0163ee1b0ce0fde89cb58e12fe2c56cb35fab2101beed3c819acb99f045e421cfd75d0530b911e834f50cb6ef606021088b952767b3eea376bdcffed76cf6217f30e5cef57684019d0f903ee0a877bec3722340fc5fe7e511ee3ecd921cbba3f607300710eefe406399201d6e0b043df594877fd636c4b4e95cfaf56e47f408f4d11d08332190dc0c9fd05ac8402f155eec472eb786488f0de1c2e2d3fda9a5e6cbe9dceda5686fa4dfab6902e03b87691784844934768f23a3f005b4c5a86d540aa0ab92ed20f7d018599b455724725f7eb49b7cc03e0be59a4438d9942ff61fac59f8b9d56fbb5ae2494062f0e7ba1d172055514ecbdb621853311c2d241082d51ad299368affd7377c1a18000aa12d7b09d74142290cc1f1c330e52c354a26d8c0575f25e21b125388e86cd265903cb20a84bfd5738f7ba717adbf223a3afacb490ff378ca9575b48b46e7aa41e5c43ec0397bbfa45782901c92ca3c1d16c7f852a1d801b61286c07 (by decide +kernel) <|
  add 351 0xa9995f7afb8f163ec64e5d442406470ae2c6f67309335a6c7de4d6e7340a1fca1ae4d77e2f89eaeff0b3c0632869f22ced064e03e0af0057daad2044fa3e2545f04a1eccb77cffa5e959af9353a544f7c62dba9315e50e2397bda34953665edd2690e25dd2c86da60d988d6a4bef4bc3b2607d2683ca5efc425c4254c7110f9232270f39d3fed064e83e4adb9cc1a353d8545b2534457932c91bda76039db614f953516efc3e825466a6838f23aff734674aacc43f37b2d7254e6d557c2b8a6ef72588f80fa72d0253b746c3a955f54d12c38a42fcd42e9a7e94dac9d2536358930d0c5c48dfd6090cc124fdfce0fd829d58be91828e6b6f397850ebf0894bd865fa1d86b991f27e5b66df763e6141335b1eb4f1550b1b7f2b4a3bd57844f7ba85f81afee40350095fcb2c7ee2a14272c280d79fc44f1bc5940b8829a8df67a548c9e75a32c9ae9a2e09e80391843ded7ada744fc244e20a5198879231065a93bc5607aec92742d51e149e3b296fe4984015874ba8fa127723529f486baa60b9635633cd8f54f932518f5ada6ac14f9e3c63fd397e4612925d0277 (by decide +kernel) <|
  add 352 0x3cfd71005b8c15112bf1db56801ff957a6ec48b34549814878d35c5df877b9602529af7d115b95fda2152495747bcf68d8b87e51d7281c4b685b1f8587d96b9b61d1cff53ae0fae385ad836ecbeb05518413c39fca72ee1257a9bdf88b8c2cfb85b0fe55e45c52934f780282727671fcbacf74922c315cb821aece035e6e3c846d848b68ea59a4f3a28e8f50d2dc1d31c0b9c2b5a2104c4e2264b00bd1a66887997ea7dfd5fc074b2a710bef4c05cb6839179fa8e7407d9d5bf7bfb7283538abb051048fc5bcacb1aa06c3e9cbca41dd787858d70bb337dc2a72cf12ffaeaec2a8dbdc5a9f1d09b1c13cb1adabe0aa291c9808a1c45fe43391c2bd13c29710026efe67160673825e2a43ee95468a9679461e313845c5f8f0b4fb8b480a781084b14165616997af31074f50ffcb55a046339bbdbafcf0f44725791ab641935ebe358e401b94ae23b938d5804c5c076c0fa0424c7276a9734b3ac35c581768b5c0e4ffb240b4d320c885ee6d43fd6330366ea01381283ed90abff860a2a041c1dc2b0ee949cb741900f8082cea35fbe237264103459cf21791b25b31353a (by decide +kernel) <|
  add 359 0x14ebeb2d3c4499a73710202f56598407bf3b9f2530578aaedb4cb00e591a6155aa127872c9b26ec803b11aa027f120c0e51910c3cbf8c7e3d98209ee7c414ec0c1a1d01488776bfdaa80d75c64afd92e4e87a55c802f93cdb1e2c284ae84882dcd50225db777a94977921bfb15fb3a7101380cf20005b212cd577a0f4eb2ccafb9176ac7abd9094be969a4c77ada32efac93f259b900b30278cca575a932d4d34395104a53e384b500ef76faea967df00fee7e08223734c6197b9bc7a202c21696ce80ef5e616d54d08d14fc9971ce1ee7966ae781a215ded3f8308a81fe73ecba7fcee4f27de995d376e8e5ed900ba3a061c04f658bc73933db9aaa07b6a8c379ca4bd7abd307f0003242b7ee91ad99cf86c2f7e4e9dc177c8a951fecfc851d7b75a2329ecc0f6b3202585a46c6bb2876d7173d94deeef17bcc9c346e7c9af77253172ca8a7b13fa7c2abdaa1a57c665a63084eea347cd9a2f6c02611438602d75fe17a3b10603c7e3597851b84914e734f13e6b80563b6356350aa0a972500d1a0bd1ebb545653f465ad76b794b3ed583541b316a55bf8549982699269d3aff6296b51d174f (by decide +kernel) <|
  add 360 0x9ec4d346950f6a9afbd319a65571c95d098545b910dab7d8a6bd6713803617f983ab27a2ef1accc680244940cfdeae187cb226f086b6fa47ae7a753b4cb2b41efbf506cbbaaffffab89d314548d3ad2e66e0549aab2723585d0b3c48d9a4f1a1b857f52651cd177287879efc14f51716ed6c252424ee72b19d671a1c58481c00b39bc20d018c4b172ae9757e2065e38829766638a4a9a6665df39b4a13ee053a9580cc91cb2e0f07f452be370b1f908502772d41710593f24611f99d0303bb11f62d6f3a5487dd841626344db1cc1f5d65d5b085058d583d5e2ffa3165330b63d2a1b771e0960a082035781de0432c56c1725ed8556054fcb4d2b44c30c87fec7b25471c0be801ddbd98f5a870e9fd917393cac33ae69de1075ef5d08e2699a5267dcbcada81378cd42f7fdf6f1fcf814cc3dbc7e3180abdd0b92927741f97c95e9f05e4863c9c0d8410d099f07dd278afbcf1283344350c6e3db6cd6ff7dae15165b8b4cce09e2fb6d53019bd4275671a362e601331d5236fdbf692bca75c38a6620581c50fe1ce491e938edaf9fb075714a97e4b8410904aa993ef56b118706c0221a0418d0fc (by decide +kernel) <|
  add 361 0x4867d69c483dd685e10e345798bd3c33e15f5f62f55ef9094012f95fd73067fb33368baef2da9502a6276cb5132835a3f165e52a4c504882256787bd10755f5f583c365fa310d30446823e94433f3342bc52033afcc472e30b27354ae96f9fc5652654b7400ed5e13ce489aa43c98fc0d9a8c4d9d8b0dfeb569e508ded907f4d4303481247b557cebf272e24400bb2973e12acce2f5a36b7947b26f1583427573fd843ee2f493480d33f0293bf60303456dddb1d62e54a2137039dd185c2bbaf49d3f8e735c7b5609156abff1a9da7ee0dc70072710657d5e0a8fe9408d152e5a6633f80ded00afe16154c70fef4b1b046283188c6764153f3ff85ae3497efd10d0bebfda2c9ce6a8a49f60253f7680ed01edd2808f6fdd3ca80f9114194f5536243bfb236d4ae2f6de599037118675b94728f44d794b055586d44518b9fbfb54111dfb3297c6ace129780043abf5c5fbdc89ddc15de7b953be5f1df4dbddcf248009b8381cb276e146d99c90d75e8a82f30947244dead7058c9a90b3f071d5711d404932630ded56d2e57acc4b656754b171f34ce4f9f4edbcca1243feed9926bb778e8f3f87f4ce5 (by decide +kernel) <|
  add 368 0x4d5f5759634be947444a738fd243ac97ecd9dd7bb631a69d7e916ac1c2211298b4b893852269a5c425c893a7ff9b72e66dd935193da1f092e685317dabc44dffbe52dfcad63b809f592f1cc5381b99486d0906dab255e1b85de7a14eeb0d0cafd4a450a23f6bc89e59937789ef4f5f6130f5eab82d0d2686f6ee42c4fc30fbbb2877f32f30a84ec4a72cd04279b286f6feb50f311fb363b5bd8bb9a67201e70acc84b99547971c3ed707f2af931215a303157e64dcad8eddd7b678f7b7b8b9d55d0ad359f98ce31c45d0db72fcce1dfa4c4d2c1f71e0b392ed9ca29f7622442d9c562c675f55d9d6c0908a586e41317400239a3f3c69fbab801b9690bf73deb44e99f1adb7d3b2562426fdd964c331a0f68a06c398892dd655d53c29647e07c38f956c1ba510b4065e0480f9bcf193e41edcdcf6553d88edbe930d6876fb85dd6096276fa813dac6c77c6f9907629794d116a158cc1242512b6c127d54a705ab2c1b650e4ae0e093523e5af387ab2c9d898ae3c8d3ab4a0b8e3a7b58977e8c192af0cac66799da059218e9e18314841a4faf2cfbbe52c9a67405a1dc058a1f1e4a9ea761e7260d5443f6d00cce2263ce359fc2 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block369 {l : List ℕ} (h : Solves l) :
    Solves (369::370::377::378::379::386::387::388::395::396::397::404::l) :=
  add 369 0x242b9541e5b0e38ba0744f29862e13d25d4537026a5f02c6c15cefb41f58fea2ad50dbdae35cf873927f6dcb1da5ae81fa4f0f0ed778a6b25f5d7822acfd0a8d2266c7f45119de6cd80318943ebcd0816557303d734039d8727f0cc4cc44de293d668662e689a64bdb2809279851a530f3793dcaf64a531bbf535e3d66a8be29f232433743cec47e4cde40eaf68e2809b25111d24329fb7a7caf8e582d3b296f44caad6a02f781c9801b8e66a1717c848e97872dda34c4065d8151267867ecb4c075c4f120a14d798c226fe94fd8e88b50a4acb5455d25fa49a589530e33d29c1c6da3088b5332b1c19776fe80d3f157bfa62c7b561ef51035f259bb7db99ebbe6a6e5d32d29224c683162d28e8df7c48404936f685bedf393e89fd2d4859a87ba6d0a2266a8603d9b875fc8ef173c1415c42e01f111adb4141a8f48a5cf921ef5a83eb309d2a898c8863e48613785d2ceeb483e428383591aeab0e59e4ab2df05272499143d66c9c980d16a1c7e13e55e8f5a61cf340c4b1fb0c77fd335855d851555ae36fc279540177d3a73f386fcfd9f551c05212ecca86396b520d665f597bb0447a5644493933873117c0edfb062184a573 (by decide +kernel) <|
  add 370 0x10e8a4807de454a3278605559c4728cb062a38a5df57bf79ffda45f315c7448bad0af23feea7bc50954ca651d8c4d5a27a7a0270a664c2cdbb31e0f1823fcc41eb9d0400b33bd0b96a05c4ca3fa9d3ba23cd68bd7c203d1eb73e6e43be856a7e9bbcfb70f951bbe00eea68399490e3686a57e62c032a142f4cff5f542568d70b25192844108dab155e7a95442f7fe7daf6d9f3242e2802f326790e8ea2b4d720d729295f5c8ae2916f782e8f0f3b4c35fef314e279e36785ad21af6b6dfd15d2badd87968d66f9553cec17cf911303a7941701bf19963201a7182e69df5af60eb00b5fdce094602eeb346e529161a496ed2db690cbd08d564e12bd8659042fce0861da2dbe94436c9e34792159962bd369a3c380705ae8027b9d5a524883c73bb959895ed7148285286af4b7cb7ef6b07c05f6de3011780c2ddf538dd0f18ea14a71ca68a4deba1d60f0015c9ad37a64c1cd98cb1415450bbc291f0624befee1b066fc5d3144ed2aa0f22c80ffbf4ccab16d18b13c96b622be09c473f385f580b86e3126260a3a3b26499bf21c4950fb97608d750334021d8aa935f6c973335e51a2aeabc22ca2b3f82baa7a78d0111f8f5fcd80d10e (by decide +kernel) <|
  add 377 0x1735c793cfb857edd87e87d1a5ba6c817b03baa985779ffeed3faa4e28169d81b61b746eafeb6e1a66d4ca8bfaa86e6a768357f932fceb28fe17cc1db10a0e0ab9ba525218bbe524988231e72ee0e0c5a98746328f9b84ed0826df6dbd02adb63981f8e75c75832c67f29c927243872db34ea84f602af2baf649d4812a2d4ae6b270f97a6242726400ffc8efdf24c1fbe85812e0589ed90d2bead0c9e8ffcede7e161a0d16360414c8ab391860259321191f3190625bf81c6b3e0f64d01e89ec316b11af61a77412a5689d80bd04d3c895f147cb191b2283300018275dfedbf58df51c9d834c1b38001d360cc37e64bbd3eb5f584077738dd3824e294d686e913d909b6bb957896cada874d6e6c7e23988ae22e15b66ab61b121e5980da522167a8ce9da079e68c622cea2ed6cdb4f6860322dba919798d09fb165bdb70bc5a4ca0233a4a862e489ed740afb08aec958046f8a21457aa9b97474b818622c08d24cd5168e58e143f13a6d779c4d191fe34613c40315a7db630a814c3c49af80f016034878f0ebb9fb6408303010646f328e9476fd7353ec8036ace2f2a0d242b7233a9e154ce2e6ed6f9303cecbb190e5484d93cd7647d06f8fe85ca5725d9bf (by decide +kernel) <|
  add 378 0xb1d8900ffbf7bb8aa53eb0939a82d272c173d25ae6e9ee41b61ccc7df8190e185793233dabb0c1e9e586fd8ccace7f072cfa423ea34c0941e6dd33c1a39f6fa53b800cf62a4f48f58f502a2f27cb04541f1b82e25aa5291441fc2fc2ade1b4e024ff9257a251b6a7279d1edd2ed7e3dc370f886aecde7181235177d0a63f2defb5a19f85d8a0f0cb2f960a8d5eab1fa32b1f43f0fd6429b963ed739fc00f04e24fe8ce1f4953a72ddc162c19f77c0b01b19a8a6ade24bc4857ccdcaf484814d5eab039a27f84d995205ae245548da7649fea8d59b30164a5c7229b0ea9ac5b6e18d98e77396b9296aac1bfe548f20ab77da6eef0a04ac7ba77f9a4060dbfa98089851287fb522b236dc6e70eebc23b0b4a7901865fdaa490ab84fee1637b519d9011dc436a727d7fc93c3d55670f39af17987a306ca57aa5978989ce694e796992125029e87afbcd55b51ced8e4085e1d97553abfe841ae8bd207bc44f2897e09abd6c625ce172e896a575f3b5ce0363528f722bfa8fa4e211e7242c6c8e3813097fd6eecb6c087be48ceef144aea716018ff9ec4259e1840929a06a3fc3a1bdc46bb1bf5e2a549bd872d4818b2ff062b56ac9e50ddaa4babeec28563918f71c0 (by decide +kernel) <|
  add 379 0x552b5e82072ee4abe35974511bf6b7cf3f436cffa86e47037d4e32eeb7b5b91354d86ebc8b70b25ef43e260e50c434906064a25923dd7159faadd832492460002c1b5addecd946ee107a93dea960cdaebf9c999523d8d136d4befcf34428d63081ac5485e87ee582043c1524dbc94ee0fb931490e24a94fbe485628c89683d530d8cfff2e06aeb91c53b88145c74782e97044c3219c5245640b2cb6399485bf0a61684d43d98997a2327f8203ade5a3732da6eed069aab1686fba013db6e38d733a8356f26f3b17ca6fe5e578eee8b54d1de56243ea6537ee63e39a1f5b3cb1bd671515e61d9f9716bcd3a9eb094c3fa321e9ea9ff9deba3ed8181ca154a4e2bdf9c649daff78890614374f4b66fc8221aacf9e5f125e1a069272777aba73a71a96727836bc85586656f57aa210158521b55bd87e131d9fe18363a550eb552deeae2cdaa5847cccd08547fee6e1e22d25d8356c4a382aaa7ec40f63db585f14b616939aeaca5ca749c29becf60921416c485d92695418db8278596034b8de876bcabbe3898c252fd79b837ae6ef6550b00bfffdb5b98d1f70d35c0ffc138dbe558086f27d09cc72e5f3d899eb146c80e0e3b2c4194da0bba0879e347f9c43345f7ed (by decide +kernel) <|
  add 386 0x8a98b9dc6b9b7271be6527203b9a64cc6b10d2d8034890d5c28f425290c02c5e1c89952d7e332c79cb011e34e7a2efd7b78d23746f99335bb98c7a3ffaed4ace71caa54a7e539dc7fb3874dc5d51053c872bc080409f808b03379c9afe05d139e559811654c6305666b68af9c587d7602ee52bff4a5da8cc542c6ab10dd6a278c9e7e9054b9a6974fc41b42368c1232e8fc8b4126f448a9193b953e2e999ff5c2428878401aa3208d79ec097e62647063f2f6e0dcf95872f850364c4c38cf5e66c58f687631c04f2ffd87056baf9ee3dd339d6a56ecf623a394f7772fb5ff989dfcc38ec8969d055a3237a960946d4e627b99cb04d772ce3486a1ebccfb5c3aa5edcbd3ee83eb369e8c8c5880040308b7c12cffbe9d8d654ec8f9c70759d484fcc31eba3885feb123b84adfc65d45e891964af5dcb0b74a9671262ad0512680caccaf98e8cb2228894a8024967fbfdb5b33e999d3d75c5e171de8d1a2da6bd01c7e27a4c1c3316eb5707efdbc4254faffcc4a99a2ad8817513a469a2adf47bd5ad792612bffefe2c9d42616a10a732deb13436c16e494e0b510c396f79811b4f3edbef3d0c6161a9427e5fe8c32a7dde2f24f150e2faa36f4ffe3ef656b8a7256f5fc2f7aa8f97b7d53b0b3 (by decide +kernel) <|
  add 387 0x43f4de18690ae43198ad05b0e10fe12fe1a0d4fb1ab822bb0b95fc6eb8b0d5e0f466efd23e7dce9a1aaadeabc04a4e3872c1b803b7189ff10a1ac8367f53c5791be2659b0fad300bb2699bbce288bf1de303d78ab374f6435c220c5ffcaa55390e6f95d260276c54657eb019382fb40e290a61cbeab33affecfa463b2d8d037614df25a096d2d9c9d33e940805a3bdd363829a766acfe7008b584d70b76df5d9c08d59aed55c6b9d84aa8d246c4deebb5e9284aab90962670a41cc3865df4a429117c4433b12ffa4aef944ec8ebbb95bcabd3d869ed5fabe5c8a63d31e5cc8bfe3e0da3222540dc7b2aadbf54cb58041f25b343f32dde0ce3163e535ca8508ad501b96d172fcd63002e055a82e5af2dde916172d4fd493b7436346f5ed716c24a3baa12e847667956771c412bc2fac3ffe51ae23e935945d257c95190d52ed8cb8d26a51c4eea2c401cacfdaba074bd59bd94f9aa31795d7d543fdd9a98b9f468c4c52da2015c2b28c8f164f2b7c121c0ae996a7736793474fab99020a3bccf08375901d355c71e8cfa3b4afd97f8a79d19bc576c83df9822331d4d5e5451a8895b88f1b6c5653a78eca619f6b5cd221818db2139a2c4881af549e55c856206c910b7cecfdee4d8093d72b6ab1 (by decide +kernel) <|
  add 388 0x2151e2c6c06a84a392ddd92fbf47be8fe00f9a3d05d7cf3fe94932a1ab8688ccbc0091c99b57036da99e3c7d2726fb51e717319d5e44271a8131280bbcd9f1b52a631058f228b9534fdd5fd8e9ae1ae95dfa28575906f1fa506c870cc11a9eb5d06dee421197a38c7be08b3233c45beeb6ff25be08701d0f9cd161a0bfabcb3eb33d874bce61c33193cbcf254e76a534049f06c2b48515e65ae25122082a4e314b146195172ca1f2c54ccaab13589498f1b115212a2b8ac771c3348a94b7d45dddae2c3ace23e2e5e3d9a2ffbfa270203518245f45177491a8a0a959d18bf274f7fe421e3c2631b1553a30947b5e4bc5c945260e700fdf1c8f000726fb0de1305d69ec8b0c0344ab4059345c07d4c23204893ef5dad8f4468be6f2ff25a3642617a3a03d65b1e603293af6b8c24d0f5c9ff2fbb9e9e61521a3031e97910cd0f674992ef9cb3c8da65929aab3d41a4c40b2cc70ab9efaf937134e116c6c89168f57b68ecf4ca8c0174a3d7e89ec68b2439303c6967eccdeb13ff545443b307daea5caac0e54681b77391dfc16dc604e8e014259ba3205231c2c1c69aaab85a8cc7e68b30d21b75ad9cb28cd8a6cc4344f28d247da90c45b8a993f3a486029cc932a3b749916cd041859bebd3d04280 (by decide +kernel) <|
  add 395 0x3f0a924538ad12ea15d65ac14898a24ec11cca1f92a1b4435e74ae7a6c2fc5aba3f2586957bcf2209528d400b66439cc382a8d7495744b8f2e636013aebf9f2180dd56b1c6407a7f397b37e4a9443d761889155cf90bf8e54c3b932e6373760ced6f3f1fcefbe7cbc93511f8339464473d1438e6f2ce3211a48541f20d53938ed28764242f107fa38e4cb2b34922bfcedfc710a31c3b933baa4463ea8c694109645116d9f396c767e3838c88ef460a3b095c26292497dfcca87ebcbbb2404fc167a352b3cdce5a0f5c22f4f54ed0131d2c79d2147e3f644498a608771f313cb58dd62b4018a5040e28fe831d4b371564a84d61183793ddd17a24f668ebc7597d343edac4334f5e927db8a673c4c35153886bbeef470f9ba79d8ad823b0be3b153d12872dceca8fbeb5f9b9d09cc21e85d07281223afe653d28ee44cfe4053dbe83b6fac9f9e96534494d4aa5d1f2b0d96512ff00b875da5e65bc48cf289a1a436c2d0ebe1ac02e842c79638699283a0907c0b2cde885caf6afceb4af48655fb41066093856489e5d153fc00eba0b4a8dd64c400e1d57f0f9f362454f4f87a96dafff67df616a3200ca9f298948d9f0b9c58f4381971adeba1fc7da5c0490c51a82ff7526e12d730170b92e95a4eb41719eeea5c3bed88093 (by decide +kernel) <|
  add 396 0x1fa188409ba6c764bb8ae6afefffbc63137de37aadedcf02855c20b6852ba0167e3c8a8ea176eb4fb593b015312b97a4a388ced6466d2e3413238151cc8866d6e3d0f240bc6b6a283cd9bd4b76296ab569bb0a04712e0853ee95265fb073e6b633b3508d0cbc0ad5517682706fc2fdbf954a986f0ff1bfa4d2cfa4d9f1577893753d29ba8c6a50d0ad9a8f0f078d3585a17a85c462368a5909946b867ce2fb7b69db70bccef41012264d9d1eb2f46e8e39ef07d499a8d5884999dcd628e48d01e4d48a459a81e6b78adeb6a214c3ce9492d883b8e0fcc4e14fd76fc70b48a9809ff5657037ff44ccff4d3f7f4a571c74dba368461d1104de8f2a7cc3e54cfa0f412414f9cbca434db31fb2e18b3a4240dfdfcc3efabf4cd4f8733fc2ae463b9fc581c618e1a4c3f74cc7085b22fc48b215fa2b55caf096577fd16202dd730998802990f37cf8964affa21e855e1f6680a0136a62fb0d4ec6b750b1cf3698d7c1450ce4066a1bfc409579edae5af346cd844b8fc54f7463130f880802b9f27cef19f339b76e5ef802aabf25ae74eb37372237a3aeea25c26eb16db9f60d919d0fb0f94dbafb1eb44689dc065a456443bc6c426943dc93c5619601217e180625322bff71663fe21d7461a2172d7dd1549a01bb092659bcd800ce4 (by decide +kernel) <|
  add 397 0xfdec421a423106aef3a7c326c886409cd5b95b9f26fff97753e230972c30082af28a86c852bf996d72275dc7b24ccb9e4c1bef2affd4b265a8955b61180adcfdf5952f0571aafcd5fad4ee07a1bb696ce2e1013e6b250d3965b4c4a9f3598ac654b276b5f7fa6abe02a40af97c179af8cb428381a0397dfb16c45d47dd20e00248502914844d62f09dbf01296ecd5348ab7d158b1d95bf2413615410666786ad2e50877ab0f44bf943d1905cc5ce841b350236837fbba0e1dbbffb4fea791c2732ce297d47d45198cdbacb9f9eeab793755f933d07a9f84cd2f93bafb3799c1007ea9dc5a2af4de3452a99567f563054153aff90c04a1806038946242b73864b2f8e95f8a36653866fee72d776801caee026e7a5f09545184db6aac8d3cf273f12824296eaf04b2dde06a8caaebaa162d4a2d2eb39b480ec09b2ed7605737d86881d24ae042daf603753eddadca7ee6848f43648680cab3913ba300ea6df7990b96be1aa1e634ab8f9290c7869115d4b0d0bcfe9dbda6baa25490188815675d6e81df649b108d6444a03af784345b813763aae60a432af981dbdfc63ec31bf18a0f9186eb87c14a171298fc70d3e00532f219e5182177a5e06692475156acda1b76179fc50b342e92858037a930a25841c94297bbb9ff148c8987 (by decide +kernel) <|
  add 404 0x454d919ed97ab8140da0990094920ad53b92b93324a7d32029a7fa971135fe93885b14516b2beda86de3764110568b28a74709b9ac419eb2a1ac54d7ad61698394cb3b9d94180c83a598f7b71748176b56a3da6d6e0a42ba322a284f2ae3495d92fa79b6256b599460dcd82cc24af8567a52cafc9fd55072faefddb1dc872ff1ea23c1f1934eb2eaf4dae7ed941573b982890b2f270f45d76dc18b6fc5527c3d59fffff9ea5eb3b534e72a3c795fd5912ab0415252c1b575e9958d67614f48f8a6dfff0aa123cf1ca79263a30c0c2e4ae801499a27c9b284d8f08005785f3d018a05ab74dcfc4ca807ab184c29cbc096a318b1011db8fa97f0d55c8456b5161d8b53e72e5f45e7a4f567e7c39acef9ac243b60ea045e3000bd0881caf2a75123f4d65f1fa0b053388961cc41260b2467e7b36ee7554efd034d6dce78198a6134d520fee094d7ef657110df39b73b0439f96067f7ec94c3c10d3b33d05ce06731e47ccbeca71ff86cd88aa40fa7c5c4b80b9b345bb23fb866162220c1656560f72056d22cb728e5f0f3b008d7a384204811683f11d78911fd39ffb0021fc1816c06999e2135a67bb1b85926c0b48d9f29ba3dfa01225e420b23ab01d4056c1665006b468de0e651cf7bc693b6c9809d0c8093d49613055fb65fb183dd4b8af37b893c45f6 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block405 {l : List ℕ} (h : Solves l) :
    Solves (405::406::413::414::415::422::423::424::431::432::433::440::l) :=
  add 405 0x243592ba66d67a485660d2352c29c9d8969d4cd697bd2de698339751045ddc9e15edc8be938428ee4220d8c324b5d5e5ab189e26d52135f2ab730068f389ecea7018531e3c887e3da7f03735d6def173a515d3b45c6ad0c09fc91cf774763efb43623ebc2c8ce524f956eaf87678f853ee668a4ea39a822e87f9fbf77ebd9a2f667270eb4c0bfe4ea1cecd468513f864b5fbbeaa5a1e7885eb6620921ec032a12d95efd48cd12feeb17b5fb1560e23935b04c061c6036942addd531c219bfdcfe975f64aa6e383e82b649cb4cfced0dbf2074a78a1de05d85e0cd090ac54c9d227ff48662ed80541492b52368e46e7be7617afdb4e007d25c2609467738f891f4f1cf2c9ab7f9d13a6c81eb8c3a1255297e21b0293c6a8373176e77872f5d974c7bd1f3e0feb26226ee99df3081397fd6e1e25d3489b9fe4bdbb98388e7034d6028aed9a68050cec0d5a372e5b6a067f75e586848893a92a72e0ae5bbe04c324186a1e0ce9441feb4476434ff6e505dc1946c555c98e1f8971d9220a42d92c4179edcbf6c63fbc8aef908fcafb4a9d55e74d2bb5adf7beeb8374cfa0edb71e26c0cbf375871d576091499bc33ee437c018ef2e8badf10aae5c1cf3a21c73644c08b254efa1c882269cfa53b30e5ff6bd5fc559542359bc0006d3b2e68da78008ba3334d08b9 (by decide +kernel) <|
  add 406 0x1294a7b6e2c607a50ce3aa5bccf4b583be5353fa7a8f31385a3246592b1831a1cb74f21776289dc6ef75e375f9efd7b67738a77188243017a64bc8908f2925b9735a5c7c2b233258febad555d4bcf451616e521c58ac63f75669b264a8327bfd8ca808b17ed0bbc8b26503f5f9c41fdb2dfd31eb8536cbd315a1613cff53bbbc7fa7a6a9aa214baa8e67481e971ef62f45a5667966585c7567d1c7b9e2c4a46c1edbac786239cea374eeb662e592d4d1cbb99a77bf2ccca3a73a1d2c33564952b71e698614da2f1a96db8dab293c7c2f908102a47208b5a7d09a9512a16bad268e69550cda3e7472ac3ae4a2c8237852dc8010e19d24ca2c3656b750ba06d87eeceb067b08c8bcbe6dba4203c0ed8219e2a7731b34d1dce3adedc64fd55ee1e1eaa6ccbe585b189bbeace35e7ebb408a384d830d7c6c744c3575fd278fb27832c29182ef6c6ade8f0c3fbb35615c53955c619567e4e78320c28fdc2d8a0ce5cf034f278e67a114665f97a48778a4e1f80c0f5a22936dd663881bdd13e98c145a338ced8198ac4f93ee7d9ad3e64f0566903552518e159b1535f4794c0bd91f7b005aab882a6b725458a8d54bae92f6a96f25a354a12ec114e013ec407035804b5871dc85f0a3a64237e815a3b4c2adff8685c702857835d0f9d49b4ad415e9fb97bc8f9499263a (by decide +kernel) <|
  add 413 0x167f00bb3ddc034e417536ec37906f4e93b5827786724c7f9db0948991fe98e38c750e926deb41c7cc04d53f9bdc9850da46d1d2b7d704d691745b03ab30545fac7f18b6c1365b679d0638fa1544d17471a32ddd37adf23c112248c557cf51d885e54fa8f718b893e4e3a911ad0906c9cfd57259d70730592f0b7816d43f45ec2da8e275059b031965553afcb312d7ff253ace3b3dfa1141f1c6902ca31451becf549a3dca00197e26ff3342f77b7bf06f1d865d4df5fd9bf96b06e34db7b218c7f596a525fd6e594879859d32fdf079629c1a8b2a51225af1d7006fd49658cf6e8724bc07bac94ff195fe23cafea3ba44e426d70bb087d649b3504e6201ad2a36a45fc500d856215f2eda70adc8ca6d5bd4e13d6159244751f9a72de47a3b106540a6ad1d0bffec0b89cde6a8cf36e2ff0d1c1da6052bdefd979979ea9d3356e4af60bd1662f58bd075b18b635e293f2a7c87ca29e211b71a6ed04378c3202a22247b11fedbcf57eec7ef7bf7d841a8898ad914ab412c612a56c6918996bf768a99443be2263f6497ea1d69ab26e3d17996339a859772be5d08eaf52fd02b246aa7da94bfd5bdc7e6efae9559a90a44b500c7b1449cf824901598cd75f1b15eb298c1510dc179d0a1d1d149a306434aa13ff013b0c74b4cf8e65359e994c30e5e28df01f2142f0657344196ae832e0ecd (by decide +kernel) <|
  add 414 0xbcdc3d4d331a4d9283eb4c849db19f7380cf5aac65be7e82f48867a52408a6386bc331209b6c5b95b49bbfabe59a4be0c203f759d9ef86cdc1807859c5ede55d6f0c143cefdc651375a72b3d45a96a3ebebc06d7b78f64f1a89425d88d2f177a11f20c601cd5aafe257392c8794b5390e9d8d9022d4570d4b937d2251254bf9dbfb9f80f1143aec6edcdaae6701b1bf15e950dec3686ce8b0477522628e0c1723d1ac3eaff3fa796c51f9033bf1a8ad8d703f633ebbd0317ccd64ecefa907ac6e2d25a19f61bb3f783da54ed8c4a13a58fad11f466e0330470cba7e51449ea42e87c06082f3fa2847b43380b560f9db80a2f0c5cdb18c4131a90e0805db6b3236da011ef1a4a6e70fbbe32c8ad3f3a5b0f7bd577e2f6cc19ed8007c5abad1587661c1281cb0c2bf07f261bb833cb42015c51ab889c5667b3a2f2639aa2839853840db8f7b45cc2dee1604a93382ef9175aedbb2adf3d5c26528cc0ff09f2098a3250c79023419a8c126fd93bbac6bbcbf41c6645d4be3a10ea4dcf7664fc9b2330ff2146432af28e4c85b88c80046c069fe4698f61031b4011cbde1f7a1d84060fa0c035bb759cd9cb6a16eeb7c59ed616df5393ce95804a8d4cb8cc7623edc4e410db3630d91253b4187228245f6e8d9c2a28f2bb2741a961b8fdaf0cc3efe89fc6eb21795864cfbcefef04fc67b90f0234 (by decide +kernel) <|
  add 415 0x6311b82f96b9debb580b6406dabb493c7d170749a74def4162c231180a122c3249ff07a6ddd7c3bf18de09027024d38e1374779ceeb15e7d664aa684cf3ccf1805d7b76df8aca853027755b8adc79030813e3bb4c355a09acc719f2d122c8f56b6b3f883f4945262a2433c3646b06f6468a190c42f93cd7920272f03c63fea44c7dd503235731cfffb2f240de68da21a4cf357c1141e28136125d2329043bbe78b1ff51ce32127664ebaea3f4bec25df3abcb5e1e1c95f51060f562ba1523d90333995dd4543e4149947f96e89bbbb23d37aa7b06d9599f8f389f5314d8aac4794b7ba06f133be1dbd916a0fc9726119cfdba4aa92995e17e5e99c0eb8cee03e62b922d59aba9c64a018b4fd3ec596ef4f8eff2c20c5427ac12d37e7acb2ba9e55efd5f91fb723c7beef58d337eaf9500632f644b451a09024fb7e39d533e4993556f6d7117e882142dcbce99b3eaab66eb3f1fa9654608892a7422086ab6eb3f258d3c2e31768191f02baeee1918888218a7438077f123783a5c0a4ec310adc2e53cb4d1f8f7bb452473017107c688c60f28f8401de06a5b242c242f686fd2584554827ef65f059ec3c751b15bcdd214723c814d0f6596fe338073f28a3bdb399ae9d2587ebb9dd07685633a863009fcf3b6cc4a811b839fbc313c60b03ce94525ec06a697769f2cdace4a79e7f64da5a3c39f (by decide +kernel) <|
  add 422 0x14aafaf65c4cee08b0fbc451591e0060ccda6bd249a5770d009bf2368d69358fff4a073d5e98e09524e4f961de5cdf42c48d62f2dd239487f14fc7ea50939fe9627a2e6a60c55ecd5ca3febbe51982dcdc6d985b9e13002d82e5d9784e2c50108399b6b1ad2f342667183c10a4fd508f23f513e6d3390aa92733798213c2f56c496b7ecad5e2564bb7c9c9f8b21dfd37fe024e979003e67aeccb983b6944971d14317f0a77d1e810fa37d15a6e78cda02fdb2800d57b793caa8d94506bb5721b6a41db0151c448b1fa4deae9c22ea1340f2c2a2c628f16bbe27dabba55f012c01b944e631b16a6f054fff33075fbdb6b20361df368c13d7621ad9d33855b422fe8ddfe5c2fca684df84134524e2a84281d0a83309e0327f5e456a5468edf69312e930414a5e4461ffe4b65a93bc5268a8781495001f1fbc0584818e30015b1d66ed543014b0c2b29d28ac1f7b9ac728b242fc5f70369689b4d4e8eb859493337d3eafae5e9a024000cba801ed3d0ce76e75b1a0f955d4e3329e4c3b56d38c4924be3c8dbaf549e51e4326c994f1592be070095a967357be303a78b287ee79d38fc5fdb81915e0edd57381b83ad2c3e989290cf92fe295a8cfb09d45ef592e792e0b7ce6193302b04a56a6b6e7add55ce5bc6c8eade2d404e3e3122e055439e47c1b2f5b5f39e2d4ef72d36857a6c71fa540ea5e1f2cf994b8f4ca894bbe (by decide +kernel) <|
  add 423 0xb13f53bd4a3626187292f88d981fc940d827824173dff7a54b050d11d56d79f647eaeaa542b4b39aa8bde53befbc180382e8b515eb34f62714a3f714005909c8d3219146e3afdd21037edcf41710fd28114057f3e36f697e2e842cbd4cb0ba437eabe7d1d9700d2170953025691c5f220d41de048babc18d7d3144417e9c9df49ef36b74f440cb2c13bde31bf2c59eb22a2d11ba13a9ecb4ece8dbad7c077c0858c29941b8b62998cba11d9be1bfb459fdc86c4578d7df547dfb16c37f45f2421715d34445c1ecd5c2773a960f1e87e2c6d2cb8a4d88b8f3292ddc044b28b6902d8d0cf2a382aed3f148808af4291883bb142ad0ea61758447ca9abd17768fe26bc82fc01a69c9e50df903c6638fc06c4eb4960b858a6c913b13c46ec8db553213de74d3f354e283b194267a466370b81f02e7e59975678057a8de1d1b5ae6510ff5f41e24b25c9c78fea51b7f8424015a6e9d12c11db0c565905a57735605bf816c898e627eb8c4dbce25cb2afa65dc93ae96110f5b2e65aae87c99b52f804d663b8ad141a136873fb8ba6a0edbcc9737682014f5e85f7bae7bc58158d79c67806a8b12507638a212facb9ccdc37241e558a485d3f723843b3f36c9bdbf137edf038fe2511d2cbd6a64675798c6ba41a58ff5a402922479a27473eb78d2e7b625554d2c9ee555694a07035935fb32e79a83d67eeeefcc1f7a6e1829498f7 (by decide +kernel) <|
  add 424 0x5f004da2cc65f3436d9358747723a81c10e289ab54be8070e49b35991a24ea826c1b4a8baec1db16ccc7b6ee69e4894dce20724b28eb18e08ea38061a7caf1c55276d781e20ee43c9113924bf5aa4c04c30cf7dc6029c8ce976c118e3a2865b7b7e7783e62d6c1a765e998ba3e58f1c286afd3d84209fec934627c2de05e47c0d55e84671aa2a556ccfe066041482a53d24cdad256ae05d9b88c78fe4e6938be320ccf0ea8a7dcddf9051523339da4e5234a457d2fe815ab9137aa4c8df3841f49c0e82d6a4c07e02faeea7042b50776cb132437e06b76522d779c42eaf86339ae917eb1d8afc2e087012a088612d61013116c74ed831d777f7658b1e0c48b280b03ee61bb8582d67889eb260bb69389d97477088f896c4a4261a202329cc71bb5147c7760d8ea4a206c3de5cc509adafe20666f90ab7b333d8604119c5dcb372196f0df6c764e14bed949f516c4cc483f63089d5396c4538b315a9e2dcd6558406ab6da15080e309b06ea44982597a8c24f33cfb802a4d69ad800567e318fd975bcd941c397954837306110718771b0dbba2849e54d0160ee8307ab75ec168aee011b5c0a370d6dfe7ef215d6ec5d8af5853b0bf9c7887a20a0794789de4d202e5a6a9850e321aeeb860045740d6affe507b0c1dde4de7794bbbdec16958b4a7c4ed50a05d61aa02c17e6c8bc17af7b1e2e6ffbc9c1f6b0e4b477102ca9c434 (by decide +kernel) <|
  add 431 0x152013388ca3a1bff6a3cbe10f5ca3bd33ffce1e1d394de511af81e2b6b4396c1d628957e271a6e101f52f834a4419539dae02b93b567b0f70c77d7a40a18927f41e2e73d8877e66b9a87450460586cb44dac020701c99178ceaa3ebe9c8df7b21b1dec937e2649d26e477cf727ec86a9aa3f42529d4f7ad419ab931542e749fc5d963949cd9337cbeec4ac88464c2834b0e277d86c6ceef6ea0ec5d212376f6668ba5d2acd03fe8451ff3f316935116c32e0ddc28acc21dc39c6a724d24aa1a461ca58b32e026016c1bd544e6c61ed6a977846a8a0d2166a084a36f8f1e46a28a79d22490606dff007708df5a601264a3be32b9a132936d46fd7cdc0d6347e45baea4875859bcae5189832da2e5474fd519dd09b79fda958f97220ab88c745956620c98801a4b760a2fec6351377a599bf164059f9e4667badd651fd468819941bd78322dd460d241ed953876e56bac4fddb2afc413c7c55d671d500778c2603fa9d98a72f9f71cb79398fcdd3d77ad475c9d9103faf1b5ec050ce71f83bd5ec227c9e084dbe6980745d4b1d04a4efac0599e3dd6d25b8ac4d97a0f0133438fef0be1ce7a33171e05bcb66bd33170e5f881f891fa83fdb1a7def95df2d7e9e843a0c3c0db03f06013b275cd458439933c3281a2c7aa632b074b79046f2e9427e7308b389c3d720648742cc858f51164c965e2ab5b622ba065f890bb3d4fde92260d56baf5f9c3e7ca57 (by decide +kernel) <|
  add 432 0xb906e85542c27bc645f005166d801b3fc406b4f22d66e7be7405cd00583027e4bb614120a24776e2a7191752cbefe7f8e3bbee1c3c71c0ab670fe04494b9e43d144847b5aa728884a249cb9f172643189b784f1a3c0fd22d66ba95ccd0239a3489e5513a4907af980503649fc541624c04cf346e20f494db4cc2c4c8c56c3cfaef70634143a54dc1cc6a61bfac3df40413f43d320b3edc343e5f3a2b24708d3302ba79fe666ee807c5a7260f7597741f606807c5456fac6ba76199ef3ecd6486ff58c54e72a264053b61b01e7158fa0e5aa12f49a39d62bfd15e66dabc9aa55a94dd67d01cefb29057227be95839f17625e8249155816e9aab7378046d301bdd69f74e3203982093e51fe964d5114214befc7332b1fef50a8c9eb27de500ffb53b72febcfdede9d2eabd0f171ad515c5157146894ff3da697d68a5f8684d4bedc087ac35e35814946f022eecb5605066193c477d4c298e9fd00343bf50fa960549ecd090ab48a8b12cb26d8a1adfa942ce70e0f0f614ec5087ac8d815ea2b4d08f4895b8f5f1addfee8d44e120089e2968f65ee6e26981c081f8fb52fc45e0438d5ad11c54a8f36e5a46b73bf65fee313dced771d19d78c65e00c6dff257875c47df799c8cf2b9e671d328d1fc1a5cb9d5c00b4ac701bb267a454550cae56da23cc2d5c0fbea72212df6c7c2baf255a529a81f9b1ca20bd52dc730d1c661fa0b6881ed79d44d2a7b8e3920 (by decide +kernel) <|
  add 433 0x65488e2ce1d0aea7ca5658cba5c725bb1c4a2ce166f78f4a5556c2c9ce40131c30f4df205b78470a627ea887e3d63affe9673814bdff58478b3f34cbf91a6719f7d38caf04ac0f8a962d65e67e895ac0a046b5f51bb1b61a8a88a00148ed732fa1c213beeb6173cbb3a02f8148292521aff9191f92853660dc77d2dd1c1ced7afb38cc1edda54f203846d227e9d0a0b207fbf2cd6af54b1b206b16b848669db3a8c0ef68f99b60ca9b7a18c225a226f8100eb89684a44b29ae2f971fa6a1a4d54711ef576ccb3065903fa25c90638b2eaeae68792d26e6f28ba1119295ca7a87be4aab31bfe6903c7406a178562aeffc5af38c13c3845672524689c37b5bd021985e2aad9f9c9dae61cf4ede89d29d3a8105b87ce2566c4f9dab5b03378192c599bf00b8fdb0f43d3045767a25d7e8584231f9f9565032b768fbfdf393a62b9067504477df8a4ec7cbbfb3009d32fe9d8c234f21d4f8ecaa3edc171b2c55d33eb662b7900999cd207ca52f816d88485eceae0e6970541889eaa8982eee47b4f1dbb207829457c0a87a26aec8e911df6eb377ef659510dacf545167aae90d8f960da37467b5238be2b24955c1cd3b148c27da22db727c376c735b5a503206279540a1319caccd1370c5fab1d1b62ee70b6fce435f31577535ee5defe534e7ed214f0484c01d7943cd6dba0916a5ae82637d63d9abf81c1f2abe9378c9d46ae8a9113a2749d0ab7f9ca3c16881b (by decide +kernel) <|
  add 440 0x173c8c138ceaf7681501fbd4e1a32c14035b1243229ac1ba13ba71c91aa7a875dcc56ea98ca555caf804a4fab5df0dc6570b0013e58b7133198aa566254255ce7e17c498ad4a71267bc4d89558fc0be5450627d084185f5587a2de7457a5e853608a2975e42d724c2f388bb1143ea55fde7d905128bd8b0224fc90b6b5efa552e5ade3827248e089a6c7b4f472bbc49b7859db3616e2d825785e134e2af586cacdb13bd4796674fe7b40fc102ecceab863f9b308fa90cae6aecb601170cedba807c2c2dbe9c51d34e772933332dc2b9838a5f457d9e9d6f0b5c423dc5308a6d74d80cd87b3510fa4ba1b412f2546d48f85255034664a68db1b252fcbdc525f563f817c46c961d7b7335e27b1e614a7b49bf5ae2ac7b56512ae271f9cef78252456b144a0428e82a808836132345f74c607733fb839c42b19efd8a4e556bca7fd2a92f275e1d44262a57984dcd2cbc8372af1b4aa760b17cfc486b44f42c71ddd2dab9262b1251d3e98ebe61b1b75b4825bd8a16e7aa231a6f670164d4b4054b56cfbfc44f1489f8c6ea36ec86956f7fe85434dde863d88702cf98809b9f8d5a4b34bb62a655e4728f274d04c73165ea4ea88f0843f0c63b2cd9e2d2b8b3169253cdd89168429fcdda3f1a0466de775e99723b2fa2c5ee9390428f72bfb9a42a58c8d116799ade905a149783598a004aba4f51aac37171a3881e34f016412b66310710b65fde462b3d40938cfb91d6982e2b6fd11b0042 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block441 {l : List ℕ} (h : Solves l) :
    Solves (441::442::449::450::451::l) :=
  add 441 0xcfd16c6ae26888bd7b2e8285be63e9d20db7ac37b5638936ece2bb7aa9294a27cd2a3aa8995160e9055a1200e562909b3a45ed925f1557b7da8fd46eb9a2e72d7809d58948e924ab54e8f539e3ac44866ddd04fc7adcf5819f890222412cbb93f793b447c43366725fe334c061ff2cff91b00d47fed9db9a5799b9a7ce6a67cd2e9073e323ef3bc4a87baf33816b3c292a94d3541ec99c06efb34987ea22e9d6946fe428cf031b1b315f2849918d232e22ee61957b6cee876927b3e13d573963af7b44a60b6985f5f769fd0f844e5f42185f7b9dd051bf6c531e10dda645cbe6023ad1db55d010083538909435dab8114c3e5b453b3f7d985fec9795f126913e22e7ad4dfbd60509b2264966edee64e0e01a9366d0595c90feab8fb754a64734c35f2c90a1ba7891137a0520732bf1ee83cbd0ffbb0c46418e5b708c2055183f9f51542550f484fed9bda5152497bf5fd584a85dc7a5afd6e9d9c545a15a32bfc310d90e0f68f22366c24c39a2e2b76a1be8bdf24939c5e5ffe73bb76ef4fe2fbd1511b5d25916a8686a04e3a0aa4b09f3e4409b12d47063d0492bce8a106e0b0a8162a436932f8fe2cc116f80cf403e624a50e1d4ff20ea0e276f56ba8fa291e2e4f46df0193ecc8f351c891a50ffab93906f186bcf72555132dd27b50d44703a9a4fe7914536c408a524f5115815e0cb4ec1f9d2b0b583598cf3e2760593da449aa879e6c7d15c2b5b296ee374707b239da7b581af6d9 (by decide +kernel) <|
  add 442 0x7421c4fa7ec6627f93947bbbeb09cfb6a9a5a386bf421225f60c1d638bcc484187cfec4c2fb3a424e4a185f89d57d69ff23e898b2e18a3a4a98d9e46c6186955e09b791a4e002bea307868d15842e44c40f48201511c37b6ccdb257f13564f779a947eafc838a3e9e07872a618ae98e7535f37a4e81c84e864cd0afc5d31c47475fae6e00573c30c5b1c749be2c3bf8c132d98b22abe791590ae4152e4fbdb4e6208c2b40d8f00a399b35ad13dec86d0530054f783477d8230a395ab95f9868415dfbc7037316be7f73fcf309bf761d3c91dd06f7af1cb9244bfbc365498437740b313cf16830d7c301dbb52135619089b2851d85b24bd1a3b8baa1b1033f9f68dc968bcfcac47532e5cd774ed3bf16ac602b8259988109ad793edb01613be69a1865f26f76b2fac2cd17eaf07d29c6eaac9b522cde80823df4447dcdcbbba2230fc1c4a12359837913cf9b162bb8e9087697861f1e3ffd9ea4f8af8096720665c3809d0502d173eb5ce569c2ddef29849352d959bdbf415a6cadf5effe19e35282385704a94cf9e043fc41dad30e49e70bab507f320e45a29f009e85e6ef69192a33e7129cc70c0aa4ecb851ef0ac9dcc53f8647c1038ee27c99eff2f38b648bb95262fd9fef30c95f0af83e1fb0d48a0c9902a28597be9c6e09db7488cbdde605d4fa270a11b68c51284bc4156985babe50df61427a0ecf910811efe245b3e166953137ca6685434cb3f46b0511b484d5f504b42837a4126 (by decide +kernel) <|
  add 449 0x263d818a924cdc37410be7de6502df1afd86e3a4261c7784d128c1aaa194743ccc8516c500ee9c11c71800dc67a1684da72edebff246de5d0abc4469f4d9b448951b61fa36be1f4ff680884646cf48986d0484e0aa213588585334b22f4c4cb6a8f8af81302412a2b23ac096055a978681a6e632da795ce9f939150977aeeb6537d78f5dbbae5e3e901dd7155e38fc739cab4dfdb3d354cf982d39b509006aa6d33fdd37bccff2858e0d5f348285a5c443f346884e096bebe90f25f650484bc0cec0a659b3dab61b3671c653578f4d62437fd2db036fb9bc7fb82c8da6d1ab6781f178c21d8c34b1b9b67a7b5bc065700562921c09032f7e8022d34e3840f47a9810a4655dd82b21806f97024c0551242c214c9d74834d4f36e72898216b1e7e74da3d62b20bad8a8946bd19df21990ee28a74a9c3b20cc90e3f321aaebaec278cb97ac17018afed2503d8b827b8f230f616e2ae86544d84f4b7c4510457298f6ed6853a81f95fd04ba97fa2acb12488559d7c18bf837bb050386254647ce95b1ab3f5c494970b561b14cd87715e3e818de43c0c252d2776656b8f887962fc5396446806157f622c7a5acafdbcb904a9450283786a9a640a77cb51b2f727b86810255ebf4196e753165a8ea9203a0891318d8b85edf8501b1553cc62203b1d63755d5344605afbfe6964f31bf0370380330a73fdbaf758094d70bd35cf56b506b47bdae36ea4250685c4ba1d89227324c5d9fdb9fce5ec7021c5cc4e3d11ce5ebbe00b (by decide +kernel) <|
  add 450 0x15ce69d2e0ff5cbc79d8da0a4f7bf256b1f0989036acf8156c71efd27d75f2d3419c1ee4beebcd6e32aacd5a964db5c35481250cef9d2cb15a09fec74e7c5142dcce0c885901075fdddf60bfd57041a54629f79449f5ee91c74900f1a9b3fa6ba3782c866e9bc229d1641e57dc8613f47cf527933c40a5ebcfb15954dc39a44d64bcb5e1b91fc53ba68277aa7bbe9e4056edd38278de7614f166539c3dc2a0b8c87ff3322aa1f5bd7e911c6161b857854b9f96294ec7da8fc1f1b2b7ea756fd3a330a025e78113972de595d4e3c6385570f5b889c6a26a0153ad7b3ee7eff7d9a75c5fc0bfae7051927a3cca99c46f39d7d19ff0998d4d3f92af737844442aa76be41513ae3907e21d99e73caf8a9f3e8d6c0d4d6d6cadc3448dae16a265f5b3cfb2e006a66dd99d412315f0eb4cf5013b6fd32b4f59be3a089e3e7b2dadb6fb89695dde489209c5761db9cf1fa680d2a4f0fb975a0387908a43aa3fc936df5478a3c6bb359e55e10463790fff69ecae03e5a611e2f71ac4cb8a192b891d8854fdf64d1c43ebcaefea0fe2f1fbb8d4adc028046b096bc024b73e7a4c6f505fa3166483177260c3d038d5db3d584038169ee138bef09806b8b4cbaf8fbe3171d8ce9fa7b8fb75b21b489095f47e946cfda4e88f13d5b835fcf65f746d088cea35c8d30891cde065126e60d1015df79938f460a588ac410c916d258ec84e06d6d419980d638cff70ade725f434cb879f40fae36395a7421e8ce954c95c4376f2623a97c93c0 (by decide +kernel) <|
  add 451 0xc6f465c781ccb4b058ff2292dbbab799c61bd0a3b4a892d9adceda90f9402ef505b6006df7ea030d2311d8ea4f50c00e28bffa2ac3d14dcd074a80d10f99d546a374b37213d1ebd724d57067758a4f7e341f029b3d932991d2c35f3b96af147873a96d7c673de3495f56992af0a7ea4cfcb3c4c22aacab497f562a04ed67a90ad9659df920292bd0c5cb6c8b5845a2b4f9d65e4798d47b073d4b8b643d677e121342b6d8401d9189429e21b58e2e9f39c5da5e73b9f7d7d18b298526286a9209ff41f8b51ba5c7276611b751532cb0dfbca1a1c30c73a6ac516bc0948537f30a422445ecaa1fedb18fc7d783406c533edda47b5590fd3136f821cb471d40f6f8af42926f38af493779b07d3c3d53e48c23094ae299d6d9c10916d459735c2d35afc81cc4137903d13888018af1f609adcba5139e12faf0bdfe0850af4e250c6e2a19c36d229a5dd786e129d206805a472b90ce5ca777e65103224b9a1c4260ad91753369950dd69a3cb77b4e8ea4755ddeda4959f659a306666a2543f759263c65ab3cf4c84c31b24611fdf2485d2ff89690cca0a43ca162a7945e753d52aa3c2ae648a7febbd3af73c811471d5c1be7b7882471a60dcf539203c6592c3d50436f50ee2bc2e4e1990b1bc87602e7b72f40fbcec50a088e0f960529ac4f6a29ebc539e3975bb460e06d9009bffc6ac9045f643c397786f23d601d6d8536a234831fb08042cea8a46c525d0ef4a114af0c9db7fd82fb0a7051009ce09d929737c54c77ccbcec9 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem allBase : ∀ n ∈ baseOrders, Solved n :=
  block9 <|
  block45 <|
  block81 <|
  block117 <|
  block153 <|
  block189 <|
  block225 <|
  block261 <|
  block297 <|
  block333 <|
  block369 <|
  block405 <|
  block441 <|
  emptyCases

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem through451 (n : ℕ) (hn : 9 ≤ n) (hu : n ≤ 451)
    (hc : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 8) : ∃ s, IsLangfordTriplet n s := by
  have listed : ∀ i : Fin 452, 9 ≤ i.val →
      (i.val % 9 = 0 ∨ i.val % 9 = 1 ∨ i.val % 9 = 8) → i.val ∈ baseOrders := by
    decide +kernel
  exact allBase n (listed ⟨n, by omega⟩ hn hc)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block458 {l : List ℕ} (h : Solves l) :
    Solves (458::459::460::467::468::469::476::477::478::485::494::495::l) :=
  add 458 0x65b51c2d22cebcffaee30c9d8eda1c25a9bec0f48b3dc2bdd892ae8414b28bfd9a19d1f370b69eeae7f81d47b32c6725fd2fc9f23a42dd838042f586246d33524f7313bba05e8c1916b0a298a2ba6e59a0fc9f28eec9f3a6c87bbc6b9cc2f72c24356d0179bd38c579a115b709ddffb8bd6afc9e0f508651c774bb423be073a0a51bdad74b662e87144a59bb9c79b73db9a0703f9f4c1e82316be105563d1140d3bd2e03fa725202596a596cf6067c7760a26f557f36fb2545802c8ef51003d762b3aa4e2fd8f148d5c67017a0b414af1b0519058e2e24388f2d81914c9e193d961a7889afa30ba1bcd9730aba6e1127c4d556306eb8e52a661fc8424749aa539b991b9fa11b91c821da601348669491d09f6be16d72e81a8cbded06462787d092de1e48ad3e66305ebbe827398847f6a1b06102807b169c1c8c5537f53e8836225412608c7b1961ab12a347e27a00f32926f62df674cf0cc260324ce198ab69045d9a16ea6a41d38253104f60fed09303ae92ac532d4652fd9c2134bc0f85e5928bb42b2a9da279ac2e6d0ef3b4bd4f763a263453713dce0659b94fd0cd617cb4e97d0a16a9827212a8a4ea82efbecfdba1460ce2d706e1e083da3554f3c862106d4e879aafe44ed63a425013cda028cbcd24832f87f9bc8566b2c8326fd5d6358995f48c8e551ff1f3254184e2a0f5df36c7cdc660986b0c59b5a5ae1d3e3d41196462100b1cb35ee1a828af95acfd03a928c483b98bf12346a54691513c20f2c4e9e67964d47e88c08d7983bd4 (by decide +kernel) <|
  add 459 0x1536d943afd7ac1037d9f8c4719afd5e3cc57962dffc8c64decbba501e143796f66cd2b9977a750f4687977737384f41e69aabb7f0fb0787e35e9663b6f28c419bf8d331de8afeb76368ec38ee5674d93bdfcc159bf70556de8409eb73a9944496ad0ffa602dbfb86a663cbb98a657c4f9a4e0e54e903cb9330a00452ef12f9da2292308c8086b1d764632bb413a69eadb13f71b10724d62108f20fb9d275765c855517e0a90adda920b5aa232f358c72358637ffb473309fc4382b8a48fedf278c635bb21aa37368a3f68ec14b0a13d3f997a00605849d4fefe0c3bd5483a26a5fa73c3de193bfa4c8d0f8ea1dbe053085a126231891960b0602f213b1c0c8973414172d34023dcbd95748f4b2374bd8c149b8c299d14f7b74054693eae070732b2240e76273bfe8a676b8be0fba71d3521d58879ce9275455171cca38108a3ba34dbc9e27d905b7fdd7c2ae6ca3fb7ec62ac5668c31bfe229ec2864b0278dd0429c9ec31ff9bfd4e84ba1e097ecb13030c4adf085410493f3c644b974c0c7fcb2220907b1e86973eddc7bb5989c72d9c88e4e899a5155840aa03ff3e587b2a63e2c9b952ccd78693ae002f9ca5d43ed2f25ec3d3c73964ad9875346b17b4751ac0b24d257535bc686b697aaf69287fb62a3ccbea3586b36d5493275774a633a4e5fcc48e5af6a072669fb176d140dcb5df95428eea8a631c724ed955fb2d6b555bf20066100ca089c9f8bcffeb21b44192b1566fc808b6e9a03141042f610facf7bdbe4ac7e3218b877c2b7c9f10e5f (by decide +kernel) <|
  add 460 0xd24c3548ad7accfc85e2393eb7c69a9a92b6a7c5012f104d2c8c1abc7c009159e194ecb751cc7549f70fda8f1b168588392bfd4ae57c766c42dc1a22725a23456ee0493b7e93b0857d456cd67f05cf1d03fa51ca4b5db4b6407cfbaf3132f314b9e789c74f3fbe1b2b2fef74712470adedf13841550a4a3483e9d57c7e8dcaeb8a998675c4bcda88b3cf4ff45d425f40e0ab0c20c8139a866ea67ef90ddb14d3b67a8ff1ee610e3e8f2e92b169fc163961c53f8b10c0107c49fc80565f07f719921d096a41767e705b127799f4b9fcab734a6561f59eb77c66a9fc67a8d6ad88b92db9e1f67e218f3a702f192305daa092299d17f6deb8eee265059edcfcf9a332162ce1c501bbbc5dbd41c178bf8c18678d6600cb1edc33da86b21fff16b0b870ec1d71ae505dd7e5c609cc9cf88003f6fb47b99e725969d9a8271ced4cfa45ca4188042c87b1e270dd58380a601cfaebaf1e513de4bea6925fd6b84d64dca9a11cfb0a6fd1747d6ff5f580bf03b54c4b86e2877b2d1470e0d309ed1354494715fb101a39de1a4303bb9d3de71c5ef18b79b4bf070ed3adc63e30ac28f09b6dc7030652a697b7f6bc1eb60dd0affc6d9351aecdb5b4017251508f81f6a4f620cfc85b1fc42ec2ba9776b473405e7dad62ddb6c9e6e8d584b20b04d18c1bbdefff6179ae3a6ab330f3dbcc6c19a75e80fc2befa0144ef6c91a5a6a0ee6414a7910e804866b84601be4d690d77be516df3ea4eb31a4b28a1f4cdd8e6fc35e9b1fad5888031081a5bc40d4050a68921ff4e01 (by decide +kernel) <|
  add 467 0x6a7781a78df761488c748865eb7afa594282c6caf1b27357002ddea2ddfe349599998dde4c45517dd2d2a281cb492c1ebedbdc577e3b168bcf450d94f28a44153235e63a9922a614eb76067bc9b0488a8f319baeacd76e495e79a7389f1617a425c06565fbebeb8e2882820c69169addcf3e41803445b07d4ccb5e14459424b2e34ec5300c618a445d1976d42f892ac4c448ceedb8833edda90b4c8a49a3b8ddd98a64003de7ca579fa6e4584e6ea7e82113b1b3a776d155fd3be057ae61d6b15940383ba7403cad8a4e3490419a02aae3bf3105d89d311ce229dacab60d982d3a7a349dda37e1be0285c0d4abc9baeca88f6e4ce01511c09515404ba88322da2f4a9ec403f05784a9f6f39cf9963040d218518df10da2ae19c57f1109dbaa26353e75d3710b0d5a82cdd5168494af4dbde8a19b12167d0483def82ee88d7201702831fdd8b2488b5e628aac8d0238227f2c63318f9656201d15578533a530108613fdeaf51d3474165996deaaa395cc1df5da93e53d05dc847d9e61b1e81ee5cfdd06b58616c2b344ceb4908dfe2f00cc7cb05183e0f85fd067a45a5e32d40eb388ed1218b82ff33e46ad47b8d1b49e20adde6b3e9ee90e49f21f35bc9373355a0e0eb7fb4a51bfd6ae88ca7142f77f178946deb0cf4d8c7a56036c8769b53f0f5a80c1c7f1ea096fac0434f2f9d4ab91b7de648a9514eee0939cd3c733df8eb7626c4112f0433bf41e2ebc3f840ef1e3f99b5e31a30429861f8bcd7ea6148a40cce1eec5cba73772667ef07b370771dd9478cf01d86977987157 (by decide +kernel) <|
  add 468 0x6db9a38639cbf815179441c6927c47c06d7b6f7e9fd0bae85a6e67fc6c9c9a223d9b8302bd2bc64b63853a3ed7bd3eb0993d59815ed36e578e59496060c7e0aed7e394e5426f3c195268d3b3a4ddf28ef39e010761f0de623aaf3e5daa09c853ab86d33ce88147e2321e85552c38cc8f135f21ca422ff5d2a8be219ac0e1329b4c3c815fdef46622baa29ea7903ca99cfccc9f60ff9f632bd71721a17ee29c0b75f2dfab54a295c2b4de27be431ca1dcb991f355bd0fd37c23f20475bb5bbf395f223e35d317ad61925044408ae064f100979f3ce6dbc035f85cfa9bdf3b117f80409b24d510de1c0c55849c8cc2d35dc1fb0301fd7f2f310e415d9356e12675682dcb138f9a6ffec0482b2ed240d3c73967791e57943ebfdcdaed14e967019c523073f6702143483768082c51717c01d86e545568a767a5b0e3defb72f1a403574529da57f0645634a4b0f009cd0c6db7450775f1b63fbe5533b46ac907343c16c7c2a115357ea99b7185aea85a025c49a62a370672e919ed6bf0e5bc29f5c32cf36f6d777ef6a46a9af468794d382d886cb069c3d0c68996066be5ba24dd79beff8453dd7a3142746a9fa2d028a2a0ec6fd713f3119a37f227a743c825deeadabc009a7c94f96ecfbff71b2d2c4ac6bcfdf273caad433b626be2c14e84d0f797d990be982028eb06e8f885b76dce8294707fdaf6f48fa4a82628d8535a987b00f6add54884894a141e4435b59374cdd710a0c3b3e91ab3ff836679bf40343c2e0dfe3f9b3774e03f8883f366d7ad15445987f3f48da32fe963ca020 (by decide +kernel) <|
  add 469 0x4112d0fa66a338f29473342231a87161aa5f3395c0511d37970f2f4baf9644152fec3cc654db801f05039eb9b41b107086a61e57e94143ffd4930607ac665f0bd3018658b45460e6f6fb020c6da478ea66067ec484d5891564f23b78ae9018ba62a9f7ca64d5edb2dc7088f938c09cabff27bb50e93ec86d1ae414f68056c4b51b3ddac824a96d70c17805071a3029bee0a93a06aff02317d68148658217f8372be3479a54889602a579eaf78a8c9a7e3f8db9ab4a0ff5f5ec2ff4f7197e14b57207173baece93a91e4223b326a5c81d00f0278f1c7fa6aceb958baf7378916bd28d81c49d6960b70c0f940cdc54adf9bffeeae3202568470492bc510d8b3e7351e7dbf788d742a02c36c61ba13b2916996a270ea4e3f451ee6c207741b99b42362eeac68c869b6282fea6f0fde7db44dd8e275e786331bdac29879c35087847b438fa8154fe8682b9a0adc287a253e0a0814b43bf9e71e9c91b42950d3c854f19454bd371599149e40dcb24e85785a9ef51142063256f5d881f1a0d0fbb9e047446fdee8ce813cd935cf5ca45ef0c3fb27d2c0a29a18fc61df5c66d23183154fb010042674d5c323774cf6b2c2f61589130370c5c07997f4d5b5985c1e341593d0b3989f7549997091a748821c640f64556cb54f72824e828ffc19840bface401fcc5628bcb716795e0ec2426276b3bcc262d2fdc57672a06da025fb453b62b09a3b6fb7feb7b42ad29fe4962e1d0991c85901d2ae5f67ca235aa51ac819bedfbde55cdaaa10173f194778b2167b8474481a34354d1653ed0b28e30b8d1 (by decide +kernel) <|
  add 476 0x38e8036d14ce2e2e2f805d836896cbb898bc5c840929fadefb58aaf2cbc810d903f7bff03db3d79d310dbcd9b995135742212fc61b198a3355d322e17501c610d7177c228bfc5d296a77a075871e2f6b08e21b0a0aaae41a2bc64f33b4791b757111364c1d22a2884347934395aac67d7f5cd2aecdd9074480c9d1c745c64963069d63feac345a755323591218f58b678aa76e73211aa9c281b7cd7f378687c7563d847e2b5239c931ceb64f5d89d17e946762879513d11df3c9ae879ff2dbf0306084c8bbc65a62b30bc481898440a9e92bd3294cb5d33d33d151c837aa050d3a6316255dbc3505b178da13c482e038d55285300fba42afabe5e7fb09ce93efd07c7b5f0392a38bb39534951f23c83fa537c0439c837c43ce86b21ef9339b1eafeee351d88ed11fd23d844236711d2906485f0d24ae14ee4a83a19c79c9d5f7856d9c132c08d7a1393fab23fe32bd49fac033ecd7d5cfcece876f7002d65ec727acbe9a199bc4cab1e5a9b528852811ed07abeae932a7b8f716da295003fa03a27dbe02c8e03ea4c821e2c82feb89f75e3d2007b163bb255a3c8c30b6377b60761760bcfa71c2afdd8869cd353721d50a8ab4903e2f1376f2f900b34ce913134dbf8d4eec4649500e772e319240a130d11d29d31f9af58e995904c4571aa963dd594230a2dbfd55b097fabbc2461a8a60d82cfa25d5ee0d045cfc1b60772e6e31d0f080436fa400a8c4a0d6f83f21f0da6e6cf73ffded8b520f9ef099d6a5c56cf198286c066616dc4ec2897116e77456cd2f7bf1ba59ebcc8eb0fa1b0373dd140fffe1b2774047 (by decide +kernel) <|
  add 477 0x29a6be654c2991e756d2175afff7dee7ee7d3ae177fa1b262ecdeef4bbb3ee2448598551e6c9a60b3c4d7e5c5a1bb362490457d0b3261224090204c49440c9d71e599fb9910b22ed3d0d36464616d4157220895b0849067ed7ef647af58c82f17a7527ae685b9cab0a9518b92844226302243015a24440bd16898a28a62c25c9f64df4daba616f6fb6596960027d41f2c183945703146849691c813d671186c7ce003e799b1c14acbbfc6f504a28750d000475289d6be11a33f3c2cddfd65ea1d76fa206ef6fa715d425dec44e986d47c0fd2166eacfa0091e9a671ce7b2bc717def9056d28d9679a4f64b003c7cd76aa21811d57db5ffd9c7aeca1dea888ab519e13223a420e5567242e6acd5ff9a707468a2ce9b83056e320f492450f4c419ce385de49c48dfee9c49c3b331fd924c1bdd7f7b532329ddd1594cce6e8f5002e709d9f1b0b4bdfa402709023b66bfa486e40062aebd18b9d25df90cdf2982705cec28a722a3516940f6f4a7d986299fac1a2bf91fb758ffc8d14ee212233fa7e55009f10cf00fd5e8d6fab982ddc8975f2d718c3c6d2cf6f0e3ae62e3239156e9df0fa8c7ddea34befabf0036515c101f7738129fe5a477c298baf77707b0eed0800f8a7b0607b1ca4638ca6c4ee1bf6b9b97b758aae28e8b1efb01ee484b7bb05d51ef74b300991311853762ed47cce8567390c57c16d2585067a77327f17630d2e42c1d0e0fc6f63ce1644b325a9b64ddfe3cbfd82a144a3bf0ae2b72e8a43ecf19d1b36823272f68a16f2d0f608bd9f068c766565eff1cf8622683044994f239289d91150c8955b (by decide +kernel) <|
  add 478 0x192d6b1a8ed982e8469da373df55760aaf587b389be3f0120f7c93e5a74b5a5812ee354912b735cb5b3af02fc70dc0fcd15018cb7394b4901f0a7a9e9bfa12663545e54f0127ccf1df17f95a734e9ef5124f32d3f145ff0cb91d5e603c489e2837030d9faca80a21893ec5fad7ad3394f075bc4fafb1e84405b10e39540462cc0bedb8ea4565ff311894eae29507a385ffd79b83aaa5b5d8d03a545adcf24c031551cf32132eb90076b810d9aa50c0444ddd753589314a84a0e4bd973002e9b97c1afac6dbf2d2fe4d9661a7d1f8a8ba074f0f94acb9e1c005d1e91e1a29a209a290d396514ee42f4eb32331afce254b5dfc66372685bbfe2bb08e9cc4e3230fcfaf697974e3e0b8eb5bcf3121a997dded84203d34e1e6c87e47aabaf4b59be269667b414c550c806782ff34db9d261f24836da99bc61ee905b07dd07842a40d04c50f64555459482d5a150605658464d8770d5207c137eccd2a3653e2f48ab586c32c09a03c1f5b45966bcbde1ac1c3620ecac2735d68425d9c82073f10adc3e36ce0d4eaaad9ee93da03a2b62194e03a747b8d9bc07507ef11697fd5ef9c0e4ff5bd1880e2fd1fec4e5aaa13a424035999ef59339dd24d258ded7d24d0d80941bb860c017c028d844a95dec0ba4c655dad014f1d280404c3a2c20b468dd698b0cd0bf05f2fa3c8fe430cc845ecdbba5f346ab64b26ff90b7b277177c7e1f254552382914bff682cf0caa8e1e78ff78cb5ccf70af50aa82c4c2cd4d5259f2936584eac3a00d04d5840da0d3eaa38e02e89e502ac6c54ca667afd514bcefe2d36e3ce5674006dc811d20c7 (by decide +kernel) <|
  add 485 0x506d2e0d751f1160819e0ea02d7f0e3078f56fe56148bebbc547bf193837a4289179d7f2d542bb1d078b221db042a0e20395b347b35c15957bdcde4aeaff1ef25dc13d4fdfeddbd0914dea3917cdf2d02e762d4a95389e02ca5b26df4a25870d7fc9a6430cb4cea36280ce03d56086427f9257f2e694c6ac0d451c26f771d8d1b9c545d8047722654565ea725b979ab37f7e41135389e670416d2e6dd96fe0cb4f88a550db71c0b2f061fa1a1f1e7c538eb48b5bd0e92b77c5a020a601d7edf4ab8c7b9a4de6dc2a4d62d41f54f05495e6a68ad0ef1477aae1ad82ae1b03bd6aa9a71442c72319a4857692c9057e97921a6dc8a724d3b1328fad39c8b28cff9284219a6f58909f1003ef750fae7681dbe4a727ad5b1df699ccb8363015dd15b7a0a07e84c656fd58d9cd1b0f087cf15cb6e66135843cd9af05b6acab3173a4f0d9aac085d298ade865e0f6e53c080d924c6d224ab7c2d2e91ef02e606c3788719ca5261a398f08f1a01d53ce80add45d987c2e8252f58835429102ea18d27c342fe0793c2a17a0ca57ed2959914ba564a1b0b941b08c42ec4506073fd8b427ca56a6f09506b775fff3fec89678c765e842f6042e743f9f531bd3a88fe958c9063e8190128375658c49e56743135529060982cf260e6d4be7b6b6c34835f1d3a858b37ab8323561c380f4aa0bf971aae0a63f0857a85814b81fcee2c75658ac1e49b10025d49b944d4f133b251b5bf76949e65f8ea5b72583defca673040409f2ca5b776681e2cd03b7588de4ecc81a39b55874c3fd8c22b85630fef74a219bd64189f3ffe8074fd040a65f81126ea5bc159141c03d (by decide +kernel) <|
  add 494 0x145e004004a45bd724df4853b6645d99bbf785ec363eb1e899307c15f22ad98ced4bd5a601db54f01451588a8730eb3b070ba124c4c376aa3fb9e8843769082b62abe6277bbdf9f361a56e15d47b56444bfd5da8ababac9bd8a65abc10fabffb3aa766723817f0735bdacf59b115900f55a33603183405e6237800b3beac3d52db7bb3446b1f6baa963150ab98114f0dc8fc93e9b1d2b1ba6170531d80419e3ff55ee07dbc1ec877ab1a8cf204f6ba1f3093e2b90281bfcbb35816d75febb643a30d2e14d5b3e7fc16569e49f3317d2418934468f2406944dfd318f719b9f495062dc4f976d3c3d72348b70dad2bf1207ca171bb3d1c5b38ee6b319edf27e756865ac5bf4cfa50303ade9559bc274e10d3c23003ca1a46b783de7f0825d0692dfa32a1a0f27145316b24f752fb4ecb219a361eda4c5d9c96ab84fd492a398934eb99b1e9407aa1a12bb9b0ccc818c9b230992f25da127514d8ea2a543144ea9cf5dad17b24c5369f1005abb2dc6f9e46179fb696a870c096f434554c74dbd5650f2b3ffac646530466cdc63f8ad9cca625dd63e6ad12a0e2541ba4bbf8ca813adbabae82588da988802681eb4ddc206c15709043254c859eb3c8ecc4104c2607dc7322c5ca8a0bcd37d96a9d9e306d401d93ed33cf86fc2316353e0d523e8dd414bac5128f64ff96e95c14de2e0018f9e464ffdab976f7df5161c7d777a4f2c47d53be108f4a8a2c4dc9c53789d9ced87cb7cbb587cfbdf51bd97f181ff0c79ce34f3f59d2518189858fd18d118e5e9757361926212f721983f4d866b9318aecab69db113807aba785f7e3f02f486f9e01b040963724c9145dbd40d65d1ab1c6068 (by decide +kernel) <|
  add 495 0x4951dc2508243096cad63c528b0fca94dbb942a5e80ce2137f43a01784088ddca3eadad96aa0bbc147b8c3fc9038aee85a3f3d718403ec88e476f55793fc039c350477ffd746c481b40cfc79c0f55e480f6b933a5ee65e996ae636770c3b178c1f945482246573aee602b142b2dd21d3e7d071d250b0ea75ef6228ef697646bc513b378c83b09affdbc38aabf209d66a0a4126b0ec20f2faee840509f86ee37079414309b68bde7296a431b341f9e08fa8243308e6536ed7cb26daa8fc9ae3f42173bba6026b5ef56fedd6d3e5c81cd5294cbd315b4d762b43a17b2bfe2a6331e75be6627dad6d676b0dbe541c745e1d0c2053ddf521f7291c562f8d1e7f015b8938075b6098c35da5f19d33b6d1421a1c238c6d0d79527457a685b8b47e522c80e0576d5b04fff727f1e6bbc3acda7675ed89ea65a6d39287d3cc6dc6117f2f91ae6c82fdd35c957f38d4fe68ec7b25ffaca684c6dd22f1e006e441f3d4a144cb76467dc3f43f2451295bfe7638b607930bea0e2307ce77ed0e7c15c5b3b4dfb5a0148c0075477780fbb0af9f5445d0086a41b32e7692585dce177678bd514b3ca719fcdb9f1e0c2d0de44aab62f64aac1dd0a6ab40e3e2f0522223fa423fc72f40f9c173aef2540f6d0cb6d6c9f65bf9bbb3428fa8c1513e82dbeb313ab6c5ccffe7021b45c26fb58a94941febb1d3e637d1bdad76ac92dd8c0cd6e6e2903f9d03d84fd02013e7ac272ddca5134d36ba08801cfcc8d5fd5f12dee5bdd228a2ce2175c98959f0ec889ecd5593428c90eb0dccc75813adbebbd7c1205530fbc2e2bf812fd427651a27b67043da8eca967cd7f1ed7b05982c6c8ed2d9cc9f26457382df (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block496 {l : List ℕ} (h : Solves l) :
    Solves (496::503::513::514::521::522::523::530::531::532::539::550::l) :=
  add 496 0x30fe4149371fa00cb2e768ac458d143618a2426a93bb0de7858917b83bfa9a176574a5be14b36f0a1360bf45ff6f2b44a5e66ea428b09441f8177b4a64fc64e2e754b30f338740095e8a39cf3ed7a6edfff6e2a7ef2b1ba9a8fbe0f8bfd71c16808a8ceec005fadb5d6146a679ce6e06d26696c82bb6da1cf5c810dd4a576063e0ef59762aedda12b6cf1af649a045050b77936cab92af4477536d1715ddb5c98ad6dab7ef8d607d1c2bbd0ea84cc22e3eccf9560ca9462254025d40eb63c565ae789d3a36ffcb97c7d9e780335d09dc81f6e1361a01943e2b82277a15e986eba07384cd8893e4e5a0ba6735bfc3eff76241310c84550c4ec029be78458cb6878afd28a969e021f2b2fe3e4aa1d5afcff503a826e271a67a169345cc6b11ceabd73c7b80baf6a3423fdade82ac6c208df893b1a3214e24fca5e26c33c001bbfb21e7d63a896e4937da4413191fce2d8404ceb8d52bb0f18f3700c310e256cb31d144e7efc86ade6a5d191b027180748586b68f6ee71e61f3db76eeff05232a1c497c823c492d13ba9b3d094ac7f85bd9209a000ae6813933bcd89d9b56c2e61d6678b44bbd4fd50911d5cbdfc4c160dffa674ec4ec9f22f35db51f0d84ec4f56fdfe2f311f708081becb9543598ebf723b0446046a2efbd5d4813ed3b99c84d6bf38deb4baedb7388a341df39fc38175a9dab7b0db4233c3610cf99e02d4dc64a2d128333a21bd1469594ebf5904c5813dd1413aa68c9e65684529a2e19c3b8649ec0c1ea7a846613c201e326ffbc21ff9b6f483a5b9193b9a5d4f41e3146a9234818ed57fcecbdca48b91ef058073b9ddb1808c91e8c0ed8dd1fc38bc2cea612bc0ccbeb (by decide +kernel) <|
  add 503 0x29e184faad50359fbc86a4e335213cdcc01327d410d7c3d6d24965fa23693b7866dc1c73f90004701ba0dc95f93229bc7322bc0dac09faac4324cdcfd8f5c9ad569b6ad4574eca6c2cae6a7a13957e3f41e5088aee5fe04cf9c712ec2f6fb75d3404d673991b78258e4e7b9a54d4d2a2d23059a316289e0a40007bd93cf660c54fdf52b8427526582fbb399668666f69e2676e983d67619eec3e887dbdbc299953b6357fb3118866a145466293d34dd680bb4fa9d4c3072242b6f716ad53673b595d272453b085abaf665640b40d578b68c67b7999c0f44ba6e5ecc6368648c267bdf8f7649212ab2c4499c8a717d4d48aea3089d817ed8154351ea8eb9e3ea57789885ae73cdb419685e37e32b4be6b38b92168828c19b2cfa90bd6d0ec10a510e05bd122d5330c76dd9cad6a910885b0e3be3c06d260488de6c5cd88a04b8d8801a8dc19340ed8bacc520caa38672042f68228cce9ecba87e344d010c101c5c96738b38429814f39b83f2030fe3849256765123c46acca20c8ae95a4566c457f2b9e0f2f4238c859debb0ba1520fd2c800b8f2cb96d6f7a4b07d8e062be7e40dfbb324b66bd0fdab032ce77fc73083b6c517d25d1c6f3d09cab51901b546cb5ae38dabc167bc60934477e57ddb7852cb39b25dfcd8c92b4e172aa236b26d99f93de8c86c4465b17b1340e1ad8047961ea126f34f10b39eaab8672557f3e8d15ab90c78569cf5d2f8338008fd4c93eb64e60d831c21422d972c9c7ec5839a469b62fc0e8de5e87e46d27a798867f062bcee3671439aba1f122e943c769ed0c2a3e469aec72e5d91fe5b5699f887a72a69798e144a24c79c5b28e8f7b2351b330ae8a5f9de464ef3b676067d1b97 (by decide +kernel) <|
  add 513 0x5c4cc179e81cc3e4ffa1a07eba9b76b6d3138ba284ef011124878b5a2e5d9aeb3c3ebd3409e387f7a99b578d111bebb374df12ab742540be0d8387f94ec8fb179277ed9d8f40b65e65526809ed7d25f73c1ae15b79adcac82d67a271a3080d9458d2861535c623f9223b03b4774f388610ee5a79de873f54f677fd00236fadd87068a23abec1d0df8191d7d6345f340d05bc6dede354cc394efeb26621c644eb2177f04276e2e9f06493efe28eb7da7b96455106d6d345733f6dd07a84ca726045b308eda998198f53afe23c016616e1ca4638eb0dcd10d5dee4260548e7a74514a6129a1bc1bc75346427c2e510d389b20b21df5834ba7cb216ce995092966551470cab532c7f3b45f483c77a4200225a8e472a9ed843f25e07aeaa0b5b3a26776e659e89deaf2e7b942bbe12c06944377302ef6f9a435f29f23be3fa5f3299c07a2ffe530a739d40c35d2b715e683faeb3427decd287df71cf1087d3d0f24ab562a264c529d47f09a66ca3ee3ed133dc02e87b2516817b9de8532223c75e54f64a7404329eacfbcff35cad39ade399b720abbb53d2f2b7ee75f7b9dca3137d9a5a088dbb83121f715863ab21266d0d6ab98671bf9033e5351e4a453935e463af7715b85a6c2d43335d14a455349bb12fc22de1f7947bbb526568aebff2f2e423bc7cf1c2a48ebc60b6c10ea31caca5174e4970446cbdfd73d1e75125118005b5c4515485a0e0ddb43fc45e19c1bca2c023eb4bcc59680c4b56ced1bddc680e90fd6e5c79007ebeaf721eddfdf8d9f23b377bb6a024e7addaf5f6a20add4e026d1eb0dfff10054dc8e5382b916cef8c321fb7f79a7bf34661875475b17b565c981377f08f271b4c9ed3276044bc3f1dd52493274c38986224c1969cd (by decide +kernel) <|
  add 514 0x3febc58c07053bdad434a440c4a849e9fe1f056df16233f78c25224c58450760b14d9eb7ba2991555e902b913fab321a362981399891f4e9f932e33fcda0b500b91913e9071f69408cb5d0fe5dccd9dad4d7e21a9b13bbdcca42d6aa40948f269474b5db16a43139e694567aa824b8f2707e00857104d7515ece7db71a21a9bb2cdbde1219fc331eda2f97e6700d10c191a554d76ba6ada50e735f6211d471db43099416b29c4e016315b52f4b23386ad822a68ef28e208524e881127614ab75bc264fbed3c0ca3da527f1f763fa74a3ac85c501baa3784360d33f09516eeb2573f7d1449270c7cec43d73412b2a318d2285d512e6be9aedc74fb58fe2ca30d0adcfc791be1218955c62dcaa7e7f00a0943e0ab55ea0727c650af049cf60ef99d47b44813febcff889ccaa21540a60bffab6b1f7fe31ca99cd18d7e14f08ce37a8f0cba30f45c95156f428dd078dcb4e50d28ecfd398582aada2632bafeb6f7467d1f9864ef763ebbf0c13a55e823f86eace463e3c52cd6ecfe5e443db06ee486f35b8f7de9f35e8a032165b509b41408d15d312c1c08f02bd762cd658aec6c9fb485dd0263736f69e1a3d01ce0cb7a84636e095691b95be9b6d5987ef1f5c6f85ddbdf8dd9ff869b09959612d6d5aa572c3b942ad2f820aba6735c18b6ec99a6abc4ee4bdbb8acd0f31c80486eb6cd6061d2da748e8f669b422b1eb422d3615422ad1ad1171f7a2718231605d0a3fd329678758a2148722c1878b0b7294ab0f673a6158326518cfd6009b73c281b442422887bafe8c42a8da2210395826e4d6a718cee16c86ffc9c1176c830db27462bc4579695d20ac621ed46a0e7ba0c45b03a792e774f636ede8213a9e8c2b611162095a49a5d479b916f26a79ffe7 (by decide +kernel) <|
  add 521 0x4603eb333f5bf77c73a5f77753a3634aaf3ed89a2b742cfa53c8644bc3349885182785bd85edf02639bc3794a8ed46c93aa5a8dc5efe596442e22afb6416c95ff81844d0b19c3e794bba83f28a6536fb10ce57bc3f8dd43f429a4d6505532dd5fe934275a5a6ef46ee2add56bc44a4504050eb68f08dbe94ab5975136884a18a3b8d4b0ba67b1e7c676fd8da533aab9aed043fc2d667ba5c252a97593afba61145f09ff21c493aba66cc81e1fe2efc25c36198ad84ed2faed873236e454f2642ab160cd24a222e92f868adb5abd7c6ad1f85d808bdcc368e0f38672db4f0f9e52c98f1e9256b974b6b09fe555c1179ef1088f2d678a0b7e83bd92e3d6f401c5c3a372123d8c7c71905b226e6fd27cfcd753193b99859a9695e5c2ea4a15f038fc6facfe27af86ad12ede97033ed72c40af4ef83e8ba5b527a53472b99e953a05aea94e72d19afde84b258a26958bab7dfa77b0638ae5f5eed996472474d27a3323e4c6b74364959b46dce23db807e864d53e41328f85577baeb9c9f6821a96dd5516390a4652e0fd1118baf945bd8a2d3d726f1719cca83751a7e39ab247c06c780bc13278ff417cfbe8b43b91804b2a895b669ac99ae4fcf8206ea4c8fd208bdfbaff8b0634df1b9d67f468e6b7a0c8a053482a88351f7036d9093d2d146df1a0571bdfe0eb4595aea9b27341d2520b1570a9eb2b46476a798f6b37f7dedcf150eaf8fab0fa68856d28a68f9cde320d17d3e8e3235b4181bf630e4929f404f8a364f0a40036e66582e84780fbabd64fe131f3ac9ed34ac033c3823487e9a7eb21a0bb5f28cb0ec8be8f9e60f8daf83f1b4107a1a632784e8c8f661bb8b031413533344cb42d891bc54f773e3d5d0b644a6083a5e3cd9a26bb2dce1c0937e77665d4d1580ee0f9f (by decide +kernel) <|
  add 522 0x508d292ca899f17c291a56f229d1eb3d94f41bee1d62801fedc5009ecc7eb50a2de163d844ebe8e9e821e790c7ada9ec9b3020f6fb775af1b369785c1f8ddade508ea40c8f276751fc59f6c6da607dea075019d70e22ffd75ea71671e3d520ef2ab77b340bfb44ef2bd9bd1fcea84e0b28181d07ced70f2d5b55b5516b8c3ce2f363d23805d4daffc08f216ce42ce9752cd3cd3002d7d42c1e1fbfc5644b41d1f67051320004dd337c243cb57919f64bed52cb82ae0819b47e62e48ce30f97452da41fbe4a915571d988762d2e65496965041cf7befc1afa6f759ac165d5d70ca1aa8f97d3642cbf463f12483276da55c28850b44715f3064f7d13bc797fa10e51c44419767391034f22c1a5578c406cdfea1821c874444da72fe99aecbdac8e40c9c4f083ffcdef7219aa560ad26fff6dfed6c5b765a28a8eb1b748cc4c88fe09e16879da953f3ab16abef630821538367ed203fd3a90f4fc9057ec2323536356fad82f241ed03acc86a081db0f288af8c4c7aace5cd8d06806e56aad7b8736bd765aa4b0b75cd22a97459538adba671e61fa1032f71e7d4509d047300ddef827161eb7ec8f9bce42b044e82255249d1435bee892d31fef9244b6087fe65104f02f36f4f171d7a45459ccb5b8227c6f2d1ee4cab82db94b17a7ac003129d882749e969f83fe060f2943081c6551f533a1e472aa18ef1ce26b05ac2a1c47c6f288d9ef6adb32b49846729f9ffb8a29c191d99fda3ad6b61bb027822fd62089e9316f3544dce245f014e1029d3d58d24a629acd0904c585a1da27cc402fa6d033b5f2d21187f00704c4ec46fd9ea53ccd4c6977a7a4e719cd2dd68ff37385363606be56ba8ff71c2e28f32a3c768ba5e22e8450dcd0e7fccc971e07053ec291a40bae1cee6e20e7530f (by decide +kernel) <|
  add 523 0x354a36fd2d1f622a23586618af8ef3548ec809246e5bab88c8aae6d74641562750603208f20c48c432cf2a1ceedf4d19f284ae6cef2d50e14065309109d3acea0f9ec50293c050bc14dc564c297d20c6a2fca46fb85ce31230c3d7577af2c54b85cbe1781e2327b129f8f1e7d5012adab863509c3e1d83baf7e01cfb06580fe28104363b5caba3dcfc64e3585f3aedf90b8525f8b344e4759b83578420bf8315cce7b8afe78e4a0a9875a490e11f15fb2db0ec5a75da250a682f04fad77fba3f236772ed0a29c03fc4aa0437ce8466eb2759769cb3d767ab7dce01cfb98cf17de3dab5951f7d00d2434234d6f9a4467971b9fc4d751b28e3ba3d152f81e0c622e258614dbb7e3251d0b09870f3fae44af8223f0cf1f2a9adf6242e9a7b6b61713c90fba2911383f8b459dc5b1432f3d77e2f4b05f389a2dc5023ce2fd3be7a9a197b9b520abd7d13fde44970bd47cd31807bea55129b138b6bdc44a21ff89ab22de13ac23a58926bff677ea09147558efa9685e4329fa3fe58b951b02ad46fbd85c39fa206af99754e2753d83542114cc3faf5f10c92e5d6d990e9dba9808a1a7cc8043b667ae3db446c53595da46e2ea282e7cf3bcfaacbb4d459249c18977585b637629b1fc1c4945a6e258755416637b6753cfd8ac47d8714fabfca53e43285e0c35c890bbd5779466cee365993c5497c75a27b75c1e5edda7718724960c0eab06ee044c8fe3c6e261f0b1b999b2a8d48ccf54735ad5f346274b09ac288c948f813dd58752564cab8a4fc7dc60848e8af2ff9771dfceac4c79bc10cd7097064ab72e476267111c7dbf232b2d7c971a04868f15ecbd9027691150a4c7deca2b0d81895a7cf3ed477bd427ccbb149285814bdd6d64693ceb03172b5ac730ddbb0d424480fd01203e458d (by decide +kernel) <|
  add 530 0x63931081818de6f65a6a7fb3a95636a268684d12b0709269a28e92d322fe21a6b95c3fdecb148092b2e16e37dd8149ac732c4c74e2338438b0b845071104944c12bcca17a2e7661f92e96e4eb4300cf69cfa41cfa4f356b8d9b0a60fcfe222be30781d2b41b65ee17c1db37860f80ca52a08d9f5bbca100bd1dfcf1e2c9b1a87ee4563dce333b29f884d48827e170dfbbf455df5dd8fd850af1cd9c78b411372df1a7b046f90cda886d696c5dff8d5f6cfcbc578021c7321f5861b420d3739c86d8e9db2d6a1399126cdb07ecbcbe601a90f6cdada1fa4d23cbb9d650fa505c75b2bf2fbe82a841e0631bf50571d1305c3b00a48ac37d357044f67d69af815a398b8b774e865eed113d7dca6faa94f6b47ca0bc7488cf0b8d005ba52fefee91f412a2cf94ac1c541bcfba45b28a1f603324f037b9ce0e41009147b73f735d10b78646ee06a955140686981a0876241b85fd3987d5f5392fd01efac05d1a76772154d526a9b703901dff84fc82fed92f4415e867c27993b3e5f3d1c83ccac5329b0d9e6523bf4c7c3b9ac843a03bc82b9c0546872587aa57cf72f6b0e43959383ad59961bd74e0f918802c6b7d545857223275f003aa1cccd3763585782ee2efe435834bd33bb49767057245384053e3d1e4d33a75f2eb550b8728285fc56ee901759427b13201c62d73640986e739f023ec8c074895c41ff80bcbe00c34eef804689085cbb999983924da5a1e1fb8dbc7ff19ccc2e83f5af326ddf8c0811867f7366eb73e2be5c8196353ace2b1b2a1e92eeb1827431b1e27297f8fb2a6d9ccf74d24b4528807241fe34e8363632172e1fb27c8879314b930f9573ff40c5334049ce925c6e29c07a11a706cf534939eb642a9c8a5beaf0032582cb06d5344ce3ec48c4e77a537a53592e53f28c21114a8f87712e8 (by decide +kernel) <|
  add 531 0x512a141a010609c782e8fcd6d5be6a9a9c85aa417fae9e1b57c144ac87b13666313a2e821bf1470014b5c79faff116bccf20e6a681d63c573fcf7cd58858bc77bc36196043a08645f5600bc9dfa735ec9f61b83cef764fecdacc77357f3a44d51db3f9c98c49520d1ae2c6fd44545eee1ccb6b2f82c538dbea7254d60ee63f4c3c08390642d829289a16c6bef35b5351676365dda2aa235cff7e128fcae41e7c3cceb2215282bed3fdc8ade9c0cb494cd20b49de752e26d6be9eacbd4ed21d79a113ed810b693f0bb0994fd1553f17288d34c36ee5d1c542035f64943231a748a784c9daac83e1cbba784aa7388dfc72748d39aa97ae95de5c21d832b4ec61967f755173427ff99ac78df494b8386ac3d714125bdd9a536ee4b51f242d4fddf25ca7839d5ffcca32d1bdf92ed154bd58b1d6ced5b9ef75e6e2ea0a69577dff6146b6c851bc2ba491cfb7ab78dbc9c1c66fc8fe21adca280c7ecbf2092938384741799fdac352c3b34a4a7b5fcfe09281104c3081ee204e0fb7f225d9a02e5de5fc052095d8de2631c626f9bd8e75bd9baf5f1ab8ee8522b18a440aa54fd23d1a03625d515f274cc4d7dbe2020a4c0c70ee92c47beeda97ad8b07c1c36dfae95b2b282556fe2f8f197ec4a61f5766f8a24cba344b761faff17e72d6e201e1ae1d12c05cd9cd957a55470536fea90ffc3ab685f928f48436a86d6d9cb9cf8c7ac6a8924d0fa25c4803a0297838d4df541499d10fa2b4f85c5b7feb80e8c58b0cef628d040152152336f4e75284fa1532a5fe29408457e1f39618c529f9f41eb50015bce8e853d269654d5f7c8208316c030ca0588295a4ebc2f69cce9a2071ebac737c1e37211f17e8b42009980e6e2649bd1c71b11e8c5a107ed007f1098e0e6832c65ce0c9645d3d16a22e30c29c35155bff479423a5 (by decide +kernel) <|
  add 532 0x369f53d629ded70fa3f02c229dfc68ee96eb270569e8725deb2a430ca975ed45662a976adbfadac097a934086114b0bc02e8e3fe1af67dd674edc33f6a2616767f3bfa36fd3f3856c4ed82fd70e84b3fa720ac9e2bfd0f78781b76667529ab5bf35d460fbb6bfe3445392432f78639cb20f3677739565853a87d4f6ace0459a489f0c11704b9ccc6191deab2f5b9c8361abb03a40186aa1999bf98d08d9c9363531f33663f10d0d71dc2ae1dd96cdcae3a81aef095f3ac1e8bb26663eb002cf3114fe68f380fb26a2fb71280544ba9a67f473693f0cfc5997e9836445af00e4f43c56deb4dd31682861a7ab18186eed56e5f59fbcf38c7963c767c2153d2e38251c079b7d106932d4113560d3cc88ffc51206280259116277afe0dc4c067feef860e888270d152090958cb1c7edaf79c9c3665ca7526324732b3d6fe8bd9443f8f098402f1dc9a324f845c497b0180a7f6a32acf0a283446db386a28e5dab7375b86ed0bcc24e5a5cfb40760da115ae6a73931abe5ee499bf1b0c9d768a560b813e334afc2b0d7af5cafbf0b9bbe4263eadbcdbc9bb47902237955572641bdc537b196b4fad4597c69254e021dbf58d66b272e54f8b91b458160bfee0ec793e46292aa0003c15fc7e72c13e2348204f063fbb5173bb36e63fe84d6113066b5897186e4608b569e80af5962a6dd8171867025619b99e4de252a2c27ad5f1aa6bcc40501765bbd672c75c4eb55eebb235046bbf4d0fbee08dd1519e212ab170150e815ea551e8245c7a7c56a1153a3a04e227ede9ca1004d70c47bf4e13344d5fd9f57d9c24061073b7d1ae250311136e227545e705f4e66565882fe309f96466db8c43b870843adcab3b737682987444758f9ac724a7524368e4e1acebcb91d545e284bbcfe14d7b68364bfadc82c267d542fd4901850ccb (by decide +kernel) <|
  add 539 0x16fe569da8c402cd4aca2b28d26ca911603fd905d3d9a7fd5cc62218d0d4cd17d2dc3ef837f29dfa5b32197dda6b92cd39c4f7adfa6745c8522a2ea4ee9cddc167dda93d6c370257a816612fb2cd37d78738d15d4e5fb50a80720e2055b1220e72710fc92eba0a99eeb37cadc4b016faa5e74555367e5e2432ac7e5f5214f6ce54d7377ec1353b88e820378f07c32ae111917074806eaa36a31d2a192e6e4b23b9a681e4c2033fd515c0a17024b6426682877a5a00deadb2fc456934449dd02f8c8fcde20cd6596d5e1d80e807ec4a932cfddabd63f18df722e7318e9f0165370a34deac419ba05572d3abec37a23f3b2fffb5a9c7e65350a91f33021b063d56d16435bced88131d142995074f3cb66890e48f5b4cf8fcff98c47be2cc6abb878c4acd0f34af08cc03585a0c5df405cc8719ebedff3a04416421237cd5d5637dfa8529c4d4e921eb5ba01bff314d915e40b7d561df0a294397a3e48a552f7d240e4eab821f0dfac77d79ba05a95feb1ff20f3bf832879faadeeda9dae1b0e52b88aa9dc6f9fc5f566479813d3679bb54b03dc4a4975befb4134f4dafb5511634767868abc36edfea7477f6ab6d0d77146a901e42d6fa55be35056c426fabcd8dbf9bd8ed0e869544dd5d9ba059c9685f2ab7e34fcbcb98ce69489722914cc25afaf53ed44391b4e79687c1a91f03b2b7cb8e77406247d9d38cd8bf9ad23e84f85c21d3ca146ce4b9dabb75c554d40be9e1fc37f565a48188e4587d41389a7cc983ba29dec40b3b776c655b8b8e83a062360f5a1cce2ef359d2f99bb7f3da302fcb3e04b9af6c3664c62a9124dc94d5d317e3e362965754a27d3c91d9f7bd5b592b5e81514f95bb609de85108b8f0c3c5021aac0079456acece02c550369aa4ca76b06d365728dad80a34da789c72b5dbfda6db5dcd9fb7f3a5f9231e03c51357b41b (by decide +kernel) <|
  add 550 0x2c496cc0c8b2dc02d1b3a6a49d97ee19ea3fd81a88a18fd0edc664d2c7f13ef2e461a4a43980cace082b4c1a48b2bc6fe014b909c01d9987dab211cb263de77fb7ce077e4b77feff19082afd9c8baa55d9c843ff41420702240aedab2e0ce1966983eb78f4d9c76a310bbaca6d08523d3ec488b00d1e42f69565fbfc3aa3967dbaec9e927472950fbb6e7610a29367e9c3f8faef7be37b9b1230f9c83b03ce9afd30faf9d6acc057ee485ce7e450e21077e39643a2045269b681bc5329d0ca7ecfff0dae5ed331ebcb44edc7b2ac06d8641f86e036ab9a6489a7fb557a92f58fb2d415c213573f88923aa425291ed8fddbfe59e727f4c2e56ec07e9d0a0c3cfffb6d722908eef248bb2894270756ecd8f6a1b1fdeddae2980a7d42002b3b03a89af8eba8a7f6be57b5daca70b890c80ab7a24af7825063426ce650225eda5c888b61a2a0a4bef2051d372ed836742fa3741d7743cc4a12d8c34916448e2120e351ece07c857f3d2f44856d8e97cdfaaa15d38bbbeefc7fa47f87e6ba82d6b6c32bc4f6c937ab71cc5a9a18279328e19a5c4c1da201d5309831ed2c21d6309035196bb432f521523a7e0cf7e0e2efc157f69b30078f18c45f565fdcfe2981e7ddc4336fcb6ccd5f03237a0dd68ff5cfbed02ce8757da82674642f36f01f1d9fe1602f6428629e213f40af9a29711b0933beb171fb6078596ed5f9832562231ebaaf22abafe46a1a7ca459766aea49567f14b2697d6bd656c3c0ad1c8fdb2084a7190e9e6ab30a51e8b00b04b51c788d0c619db46114080a51378d2bda873cd3e3b68c623bd298cb04932df96f002ba202515cc27493da9bb2d55b13e8fecc566c7d9ce6d5e2be6c661abd88f6cef59710c6ba8617b5153d59c17ccba52e50e6efd98fd45ab1237706dfba50837232c8699be0dcafc09caf1f96c10c75168d5108d330f4bb32bf15d4c0529faca1d7ce5d4b7 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block557 {l : List ℕ} (h : Solves l) :
    Solves (557::575::576::577::584::585::586::593::611::629::630::631::l) :=
  add 557 0x4db031c843ac7905045b36a050b28acd0b1c6678ca9a5838ae6a6795ee22d562878819885980e35c7270413712392991c144439100b302dacdd532bf4aeac234a79d2c9361edefaac659dea9deebc8d94d30c953bd6b182aaa0545258346c6f7d4ca1355c8ddee7e4bb8d09948afd7c006dc2b6e2ce70ed5add8ebd021c150e68e3cd410277bfb1e2e2078f4746ae3492c978349cc3a44dcf6c131372acb310466777254b74cd7c05a9a90c0bc0d9426d9ac8f8e58768a7d96eac16d302f8599b24213031d90eb529d962f50eb488627a319189f742202426cfa6aa86e95e106bb5bc01c926bdfc7225bdef085f9dc47ab124b0f64a8027b78289eef4acba7bff563ea925fb8fc393cd7f21dc1f78d5212cd63adafb162ecbb07f1dacf78d1b1871695250e28037f5e4ccc5f256d77228932c04b30d16d1d7f7f19113669b3e8dd398e45e2ca771131260cbf1c716ed9d4b7d7dfdfcaa3db65362c70ef14ad8e2fa50618f36487de1e9ecf1da66a64afc1be267a7982319d58931ac4df14d4221c3ea192273da74847a8a00c4d9ce0b7d01e50b1f87d705c092f1534f544db7ae36e5d4ba2b43983744769a5ea2fe52a9b6f012c44612ae2798aa4edf1bb6d49af692110a24cd8f25180a826451db7be449db79f62337a190d1f586fb4633030a7115880fb5d9142b3e3c64201fd434ec1d462ef09eaacc4111ea10ec33c8a5aebe961c019a77fc4142f1d88db74cad3bf35f627d03a7be68a9aee02dee634a4e85a31178beb0fe8d2e23d1934819204f72acb9f438bf06c845b96c4ecafb7b514713417ab1f026f43158a77afac45759c6d279724236c2232247973d9f1845f7c9587f69bb7d9e85d749131914d0ea16ed70500f94a020fe5716cb4d2d740065234d6f45c6188351195deb671773f87603dc96b14652745421ba850547d3764d743393fafd30a32a98da7ba028a03f5dc41c29fb7f1c8779ff1eb (by decide +kernel) <|
  add 575 0x3185f0839bceb5bdc2afeaf1867b894172cb929f4cf5b1f6f901974fdb04b6e2708e81536bf5ca55fa6a281ade765dd09e3a21c922f9f6e7321c9db912a98892ac2bbec68159c0ae85b91de6b9e0507f34b5f132c6468d314af1875bd7acb8e52e024ce0978841060d84e12ccce1904aee54cdd68f18872a10abc4273658a2fef150828ae57f0c82a251fd721883714146864c8fbfa3f8b8c1dad3eb96d27c347b1e6cb72c9ec6ab2be9061cd330b7b5affd9931ae0447d42d0dd961833cd2e003c752e48f95385b9b4211c4dab34ba890fa5cfc4e3519f345097fa73e7681389ef595a2eef5f25b18b715c67e6902c03a4f0c2de5d730ce97efc4916bab41d1e0f7b656bee646db9981fd818a56509a9a98fa2f59c94effe38933621aae6fa25c5d3cceb75fe102decfcb7d1969b626efe7a1c62d9417ccd630fbe0c24e08f7ab426c4e1911d0fe3b8875acee98fb177cb9824fb602da5d8a0ba44acc7c54b67a88df5a47a6032fbfab147c77333ea74bcc640b2b73c32eb099b3f95370544ec391c099d1d3afb7e3bad7199ee635c2af14033b9dfbf49141e5d7bdd1cb967d1a6f908c5419f723624969ad03350a389c499c1de1d272ef9788c23dacebd829c6a69ab3193ea6781a0f989768f6f50aa673171335bb39aedbb3bc34fc1d05e3c8addbafd8e3c8d3766d01896a12d0578146256222375e3a5869065a196ac1ee482f50925585096d0968aa59a0299b362d043c6cabfda79b18f5023eb1c963bcca72067ba4741a2a2c5bab0d7f03f49a6bc6f0de6e9f017804ed351859446588be477ba3e220c20af3c7339b68457b94747bf5cd184406b6185ae4cdd588eb5fd05dde7aefd7f85efe91a2c68170ed604af434e54468d0a1cc09d89472551fe004b80e2bbb3f7528a83cba5f64dc410179faf5b3c4f2d766f7e277f1f04f449227ea1429300963c71a35fee26df6eb2470aa398a71181192d5a4029215439f3f0a9f08df673f0f5659e3788c924ce9052c6b3301f1 (by decide +kernel) <|
  add 576 0x3ee992eb5313e97a901ef55815d9622875fa79c18221fddca88c1f2b6c193dfae94febac439ae4993935ccc3f93c14c9d8c89d879ddcc87af3959b8ccce92e3d1132aa8f7cd82ed9cd007742d496b80235654a4e0083bfdce81dcd6635cc56290778da3f7fe87c1880e454990791fbf8d96f3cd8a19b28d1597b6823a14badd5abd12c8ccb13d70379b0d8d05bd23ff4616d1b226f782c54564417a201576724604f159c6111fa62cff5a5c2aac79b4677dba8d00f718b640144ec59926ca13ba4987474deb747c19b2c2b3f8d93c5f84b8cc2053bc40241eadfec4496ab25be9208f3dba3b276cb8151453edf75d57704f601a01ff430af88a973130ba6071af5db0ba8b561572090fecde742fe42d36c801d66dd74a0d2c7b9ab1a187874a41353adc36da6e86896e98399a295543841c90139d7621d132e0ce74db0cd040219acd737163e47fa3dae64de35ca4b92a846ffd70b4c25262d5a1afe4c8d96743248d45bdef1ec9ae1dec105de39a2dca044aeb4fdb754deafb096299264c32c08cbf3d79d7c66c21204ef0bc75d3fb682c0d2ba250c7123599db68573a3c92fc6ea5a74808ea85bbcfb561124df9357b93a1f71af07a67fd6b3824ecb6443e5397f8db9736462d9a601b8d3350aec2cf613bc8b167df278ef7082c1f7dd05817f4cb046650c3600be389d3d53984e44a80a99445025a516c536fb765a97d89a4d770d030c9d3b9aec2d7928383c0f78131b58d764401880316f0e1e3c703d25a457a8dbd72cc7c3e4dffa9774ff369578a5e274ccfd350d1a4735059efdf48d9bd809f7caa13e5f915dcc149dae0f4bbbfdb3615c40df37db78ce5b21ff538d4bca7507ea2c51b442d576bd92c93d23ffb78e99e87f766d35712f2d628d056aae8540503cc80eb090b40b37532889828da60800eccc9f516c1865180237beb1a5557194b86af6de457f22a7bafee10aaa4d91da17d7328b01521858e1208ec78d5654361b4cdcba2790101975e9287453bc65f3137fe (by decide +kernel) <|
  add 577 0x2dee2bebad1dd75ddd6aba90a1ce15c829c017a87c4cb7e36a563f411ab16b628ad59243fad3536097d13c52ba08d89f83ce1d17c01f7790eb2487f2034753b5fb985a1faefe62e031d8ac030def80283e6876346c2d58bc4bc61b37d5d3aa831c853dc7738892be87268f5da54d98aa3cacd2b621d34c8b598c8489f8ca44199a61dab47f21bdade77984a41c3a9a4246e4c2d341c5111ce371b40ae18ba75d93c5c3a0b737deac179b5cfb43a8c2b42e717ff827383fe89343365a2312f668cc21d8a9ee508f1d2dfc691d45a5887baaf94b4b0f9014381732da43fa7b1408c9d52e08a37b3c83e0101b86b739aa342f3069cdd1b166bd59e01533779fa19cc35fd1a96d55a8ad48dd6461e5bcc4491d838742f5fd1cafbd0db72f03c12c850c14f44d36b49d6c719874bc0815881cff346ff4488eb24419ba2264a933225f24a672de0bcd43db8f8c284e99997a58b9f863da63b0abebd742fb986b2b40b2775c9cf771ae08da52c6f604a3f78d2bd9e72155e4bad60923417bff1b54b08236ee402b57bac1af77f2c80764d8b1767cf5cbdf2da2dac6aebb3ba5a20e09e926fa673a040aadace7c830e2f06872252c4c959145d4f5109f41fa5e0454272c252523dda7020f2a7d13b5f7c826039049043981f5d5ebb455b3720ba69ec4e0d11643b55de0052bb57c050abac6daf33abefeea505a474da2c32de9464f15fb9b0eb2a2623712fc443202c75e5b4ebc7afcfe70125a8eef129a1905662dee38425f791906525cbd301c3fe9db88ace2376c71f2041b4304d5c6c13ff06f607dc6662255638079b5bd2f5de7ce010ca5697af664d65dc3b06fb8bb199bb675cd6ced1fc6db63022714425f5bc53629b01b23bb1fe095ccbb6de4e1609f27addaaa5b67931cc478dee47039e622a45cdbb968c80332130c9be06ea1177510b408e3ce1bd10246a0f5b4f230feadfd75706584cc232ea297945fa2dfea81130bbd88ef12ce7657f5375331069730e587ba49e9303dcd4f5a13 (by decide +kernel) <|
  add 584 0xaa3cea97d42dba41f491511c62c6550834f2ae6d80c011621d748787f59eb46e76a5368a4ea0c1dadf1c2b406fc7af0e1473c1f10d0ecbcc918c8e546f5ff10b05d453bfcd03c937c70401e9b10e223525bbd19b38fa866e40a2bbc1b4a25e08afa91300c9626c53c491cd8e1c27da27e42849d1e2380df77f7631d2cc84e0f09e769ec3d5cf283d0c3be837ad43fe8884a16118526f3316988b7937504427bc0f1965091bdc7b3dc0cbcd65432103c4685a4625958d817c2025a8ea544270d887b47d131a3d2318325887fbb0a6a47b5e59c617d601087cd368170a6f5d7dc983086a8b801e96988d9e455646246b20897fffc4fee4497745a4e6f863802ef9b8e3c7ce49f820b1cf70c4fcd89bb3739651a133045b891a1a8a9b612bf47faddd5106cf63561d9d381e59dbe1e9291d7f9afc0f8334dfa4973634b46be80c2f77f53f719c350d3e7f24d067e3413f53e606c9bc750e1452efe6d030f56cf56b0a0e7b4899d274dd60cec88e3806b7a5d18747c6d229d71094ca7009556d99e35e29158db85668ab3a35a4365e29b15c96db44300ccbee60d9c090773d9121f4320f9677df017b95ff857e1fb6e439b7a45f6b9d54e6cffafca37d6b3fa50ff4d892004939d76ac9adcfe33d0e7dd436fff6caccbab662fca3165ee91cd718ffed98ffb875e6b474ffbc2cafc193a1cca56445674f302e3257200c37587d761bf6e6ac6454e87c27da348fbf4cce729f2676c60f5c42e78f84b86aa4a4bdc52b27078c99c3cbed1d6cad42d4477bc15d22f1367eed75c599715f7f42f93bde7f61e412f0b32cfcf22eb94f6926f63f0815e5dc6d50300a1a19a7ab8cee19cc80aeaab56d0d017e9e3b07357f4493ee18ee10d1849d2a379a86347f3daa0f78cf82f231e2bbffad1fe7fdb8dca16170956fc61300d0fa308fe1e60c7d02237b5f4ed1fbb19bbf86940e6b0cc2ca9dabcdf8459b075cb70939e940c337d79f4c44d20818533b7464eea3e0f5e9db721a2187fe179229fe0fa779cae9f3b117985916f1 (by decide +kernel) <|
  add 585 0x98ec8f4ccb8405b83fa951b38d3b1afb0d679f2fea8ff396a30342c65d9f4e3cc5b19bb28540296eeb29ceed30d08f1e3257c024338750d21a31dd88e580b5dfc752b79bab0a914fee9cbe9ed5527abd8ab1dc0274c198d376d77c190bca9fb279c1631e9b8ea736fde5cb9d93fd97909234ddc40f26eff38a7404f73822402f0919b1792b4096fc496965da76e28db56c53b9c252723b23d213985ddc7187d5f0e81aa7cc2bd8060267677af22e5a2c6ac1abb8d7068a4a9f21b731118e30c3809ee2dfb7566f1188b7966522a1421b7a101d065884592b7a8f27a6e4a8e742835b46f602d80e3fae37042b502e52e314e44d71b0703f7f952519e201039b0105d37001d7512aab65aaa61ee3006915afd2bc8ff844d0b3aeaf068cd4a712a7c5e9477947c61ed61af20043592aae3c2ee08f755116497a3ca2a5e8a4f210635853c1d6653a9612ef57d6b38397926eda3a5bfc013a6ac8ad3d7ae8714d9403444e7d4a33df82e6da473d9da8c8ff6bb04b916e6e57676530d6dd34569557b692ac6481a15acb995e3c700ea815ed9837d0c6a976054c93a117d8ae2d3d0fa9bfef3ac7d3142293ba0eda5ddd6b275b3627a4d1f3f48be079a1ce18e5112caf54b392e81e747052e14a332e9923ccfe853dc7c7c709a19dec19c7735ff24657a97a2f6b3947d0908e2737b3cccee2a7ca22363549596b5b38e0b1169578b0b7bdfb8ae3545a7132b0c5c364620605b9f35f972cf26480d81020c663994f83d5c045b70cded6a55ef71bffc217ecf0a931ba30229c42bb75a3bbdb262906a525b49dd2d6775a5900f387cd34e35dc5b2732d10bcf6fc494532d9edd40b67e60c5ab4d8b5469d36a1bccdfb134ca682ee599c4c8ff195c7ee5033587700bb26735e7b45716be9e8c2f71b6acf4fc5510acf2dbbf3a9c5aa621e5d74273a349db2daef79cba64ecac22baef6750dcb858a4468805a1a79ddad68ef8f049499d9953097e92ed5328914ffe615162fca553a75811d7303146b5aef457af1d4c5c964c0be4ad (by decide +kernel) <|
  add 586 0x716439018d8543d65260ba9dc4fd9980206e6e34b8e24f9492e5babbb8a01609a44db26118f92317b4bff324828b19b3629aac481a66bb4152fdbe8dd8e2a3e6eb5afa9f2cc1b85768b0e71d70e3cf6b5d90f6fdffcd710513aa90123b90c2a31e8cb276f3cbf5ce0fb47870373703de23634e007cc2dd7e60ada5a45e6b533718df07389b59be35eb84295ef4ba382a2821dd13ded2feb762eba6799efbbbbd621a9b4a6f77afc60eb28a756c0d1c7a4db0ed89e0c981fae8fa28eb8975d6c43373bb70bcc44106e4aa7645fe46702b0a313cd595687c167967557e6a9089adfbf29522ee44807931d3e5af4eb1efe7f70d0efd80b61e155ff274216e716b473565a062ace76e4bd0c19425d489814162e73a08c59a382e3743ccd3967cca41a476bbc43d19d0808ac0762ed491e1221a91ecd88b82c8d454f46ba0785bd7bf01a9c7c78e3d29f985920ab1ef4fe564da0695eba381b78b64cf0bf4dd5693dd7adb8a7577210cc88b9ad9d4936c46b6364991ee5f8aff20e767533c46a863b157d21a689a130b7749f054b604237aac9088337a9f17c78b75380f00064b605d353228280827d40715832a82822e3dbbc782dcf762209346882aec0df31cac4a15f13f9719e5ef2d2aaffcf7189f37b72cf8bc72cd52b2a79909d192ff77602d07ab46d3fc9964877d79acf8ce2e8405111d45d9d8582bca4fcba5cc125b59ee538c8da60eaa77ee0a3f4b9ca39248d00ca774192076df56f27984f27c9b8f6383dd4259f98faa73c29cba97b00600cfa22f69cf1d0b430a71285049fffab84e62d9b84a139e359dc4804ab59be740c1d18769c9c0aaec4f471f001f051c80218009cab047c8919579d65e3af4b33b1a24e8916e67aebb08baa15a3a58eb6d9014a21e0758663bab605479cef3cbffa8c3efc3667ae389a8c25e8dcc189bf301628cb6d44493e50e8ea555545186a47711a63f17e41001e458b1bc7875f3f0714656bc4c6a341da283649510c1926c10391e6c38f945a0da81fb1b4f27cf8eba9ac35a29d4 (by decide +kernel) <|
  add 593 0x5da92ff3cf762252cd09ae54ad9a2a1007aa6c535af5b0072204098ac8bd2b624e5b196c4baa0cc3786a29815858eeaa88bd46d1b8bbf00d7cc4291fc7f14a21edd5453af1559663f9fd62c045dd2dc840f72c7863171fdb07ce28f165fb30ce6daa98d197041354dc1880ceab924d2de7af2429a661175e38d7cec68154fae0a999361a0b77d5f8d3d3320e4fc889a3e574cb4e6d15518f695fe0d044c4aa23f8ea5d34cf1772108fd50b1610c2164fe75c4e6910fa12e6d63d29a51d78556b7ca42ea7704dfe2c423a304f9e4fa0e5aad2e5bd20d3096c315ba21dc38b1a70901ea173fcb3397ed1a168ce890959058142725df57e16036747939cd2a5a43dda03726bf2e358051b6dcc055dd053121550a97e3a0fa19ee61ba8127b5b2771e67d7834103035a59e07ebccc0937223036276e39a30a2066589b88c6c1086372a50fb35fa6852686d12f2ad3de42d6336270afc87995da893868701503b104b5742f4e04c5329693874a8c888648c491df0eb892e4855cf308e688194e81026239439dc8f4a31daabc1ef3a9aab0ebd5b252e42e212aa8d2aea9d4faa925ed38965460b6a32365428d2cf474b3b3c385da3d4374bfe86e485b389738efc641c05fe3e1f57775e479d023adde631e0449a10e914f34a58505030b13dc7715139172c237859204591d6a7302583d601ea8f2e7c6c19eb300dc6162bd946bba3f51157e36094c43b897904b112d0c7f6f7fa99088898fb8a6287f746a4805c2a0505e98e3dd5bb18de1d9b8878edb7ffd4e9f22183428b3c1d7e5770e0d506cdbf6ed1b78f3f52429c858b2da9e64bb1ec7310ae536d23b6ee61c5a96c9fad42b1d64bbc3deaf964af84f354429816a27226f3b99c4072dc9e4d08b239aed8ddc6b65b3739edeb7332f3960d88d3eb1cd4c9c97840f048de01895890753ba46af7d2ac4ef66c1d86e8c17cc50eac9e7b48da30196f0f2fbe1b4406b44bf800b1a4971483aac8a5afc901084d38d71cb6f4fb85e425bd372a36934487dfceb06ea6dbc98cc6aef33ec6e0ee31adbd555c5 (by decide +kernel) <|
  add 611 0x6b9a7726fe583eaff51d019692dafc45644c010b4c93691a7b6fa0796ada42a8da71baa21b0bbfeb1458bddd80fd91743ac79f1af3cbb615f442e7245ab63b550baa10764f71118d5acb0ec2625bdecda4ba8354ae9b871a71ee06f934939aeb07afbcd0fda7249e976667e22630da228ea5bd91011e238502df7e757d58a5039810d354840ba04be57a969871203295ff618b811dc02068513392b381ed38c4b039bf9d46f6f8f063900edfffaf5f12bbeb5713131c44f32e7dc05f9ea90dc344a6b0a4c20c43bb60f1456e2b94a41edfd046f7893429a61271c8a430dbdd139519e1d89815e0bfad908735d27f728b926d94508b7db8dde03f44538876a355609974300c20f8df5ae6418403fc791a7081ac57aa873ef192f05ff15c854aacdef5bd7c610e82a10584c92b6df666327fe394fbe53681930a5a109122e4fddd27ba0ce5665dcc27a818aa6a8cc04b8514f5eb8d2837010c1558fa510675f7211d5c16e6cfbb33af443b6974830a4f251b4fd3e5f8c5adaef51a136858dca6583e2ebdd68cbef5750c2bf9b736523cd4985f87dd6f000fd8768bb3f43407a9fdd7e23e4fec817914b052a6c99f2830301885ebdaa720d82444f9fffb51129cedfa12f4ba6a5126755312c1ee6830f23fac5136f6e29f5a4faef8fba86582868bc1fc7c7412aae13ffbfe16bdd2de213da381296defcc3d627ecaa82486266c3433e4135740456857b5d4e8e052e62d9582f21a013c19ec75ac9334b28b97e8203edc8d527fe0c8c2027d62b46b0913a1e4142c08a22dea26852480e45ee8b8653edf62a3fdd72b6c2204b983360da92a084d6cfc89eeebbb7a869f20b5ba440515fd9e210d70737c6be83997d4ca730530ac32f04febfbd2b9000032edde07e228faa6bd16ae61740176630f866de732c463a12f240951bac446aad36785c8245405556e27916a6dc664eb8140b03f72e77b36ad47301f1ce1b39452a1cb36b35d18e73a54d933ed48dc9ed6df49cdef599f0d9e6035c5b6edd0c4151d3a5bf65c1f340fb9fd46bfee19e81df16650f9eccc10098d49f1e351c5bd7df54c11fabc6762df587a777587 (by decide +kernel) <|
  add 629 0x162be5769dfadbe26531e95303cb6e2686e2fb845f1b18a9976741e8e128d9e14c9f306dcb7a89d412ed7ff9212f1262b1c664181865a58d7277b5963def20832461fb278b0b11f341db7e36dcb64fca628578502cdae34fc116eea1443afc9458c690fea0485f6a6e12fb3e23c7db30e4b3504bf384797b8b8a50be89003e2b29bed6fe0faa7c174dda38984c8d471fd2c2e48b4282cbb1cda316ca02ce753fb9a6283e909eeccce541b554fe491027cd2e94dcc503c2152fb745bbe33185096606729cbfcd899438621da9bf79a681169a07266e47f993e55d357183408e030352600d4383de4866a2f64bbbf879ed35b729eae79b19b69c36085cb644bd2b5752385b49001394f4a0c24206fafc894439a41f03b58cb2dd0f4df1af1dc4691da190dd7ce62dc28bc2b8133d77d3283f0cd08bbb7140d0f1c2d916be928f5ca574c27cb19d755d5d25287249791c2dd448e40d464f5be66d9fbc8c18e638558bf2f6f0d94fa444776d12506c373f77c3bc71b946875560afcc803be87e3db35931e3ef2fa74d60039f9bd57f1c1483848c406602ea0c6e5329bbef253073b86a39b79d62fdcbf9e668e58f2cce62f0576da52b208f4a12aeb817ea13ca03b5532bdd86c7e9a0390c2481aa4a4e2602e831da89d7a7592bae5fefe31f8cabfda15b215657b436db1338e8679d6263939f9ca6c50a50867555075ebb34a219b87d8b7b001446b008504d088ba7f296b6f8597e346361b60dbb56c6c550cbcb36a67d3490deb3e56cd9ec2d90ce6c756233543072dfe1d24fc7ecd2ece28f1b4a4be991cba0bcd362885d8cdd3bba2537f60333eea12d5139fdcc5856d02739537eb6463a5a5fb561899e744057d7afb5755ff765c3495ec3613da6dee5772c88002310e1706a12edabc0a858b08ba81143f9e18920e09127b07e84972ea26d10cf2f3da90083362b634a1ba2a5e942dc09262db66ef646d926f9f72f36ea4025a28e8a8efd1c9adfaa06ac6bbd93a3db3e4ff9892bc6b68fb9efe03fa1c0468bbdba789346e1e24c26fbaf85b9d04d87b3e727ebdd190c0f64e0e5f4ec094faef3219dbd96bdf43e6c30bc109cd7f21926cc76f344895147d0f5949fd0dd8dca34e68f5 (by decide +kernel) <|
  add 630 0x1ed2de56765f1c35852f94b0518d13d5a66fcb17bf8b6e491b4a4d3c987fae7849f5dc3e162073204f35efa1247ac56da3ef11bc3018daaee8be6c4410b74305d31f1150576aa449a511b988d7020fba835105e0b175bead204bd0cf35932a3ac46bdb73b55acf1d395a6b36be1ace553876abe6c56f232900abea7764340e6263ac5893498025becda21239ccd711600910d849b94c37786a595e93f84170dddda1fbfe9dc736f59459dbacc3b59014c756abb8df1bebac6243920fd7b84654852f565c0de45a255127b2c8cf9bbe3ac90d5aa687125a899b70875fb8a93e610e18d728a78c9eca924dc5226fbd3ca77fe6c48bd46cf872ccf80c2e3e2b2a377bb33f38f9d8a5d193961a9f0604c79b30eba01b7302d50d4e2f7ea28813b75331b9604094059fd8b0bc5013bb56c8ce1e571a80767f997b39af5a18dc5d22522d0e9b9a6afe02a612b25233f10d9f3179e39209c1fd1dc02a9b3c4c7a8c9d01fb7b70b44d5c729278c61e3e02d08ad7adf742c266990bd7471ffe34cb8dfa6c00470f563c3c5bbe497cf812fd08c5ff0514b88a4c56cca71a0f9c0fe5c08db17eeda35ad369ba5361a52c74fac9ad9880383d6acce64314c0cd8afb755ee1402a06719bef71cf9ea83d4d45356046b8906437d45c5029b2230bb72ce71c992108024f64666e261d455015e74e72557d761a7ce482248e6566e6a3c51c677744975e191eb6272248b04fcdae2470d90b8dd3d1c01778daa1742bdec3f3824f0bd2aa84cd149ea53de620b704e62ebb683ca72199e42a9ce0812cf4393b92890f0599a38dd4db54557af07d4dd857c354d9520260bd5d5d87f0044d81fce7fb90dc275074db16221df5c92a3eb62c2bf129474ad6585002065bbe1367c2ad5a8b86045831dfafe310152794aa59eb771c04e6d5d76c357c631c91bff50e53cc4b8e0b734ada63bced2d37563e423dafa276af2d5319a2e0e53dfc8b848a4db27d1762eae3d3e4054e5595566ab4b57c7c41462378e6ef0c4180fb5a18a4c7b6c13cacc6c16da2df3a41dd70a64da64c28a04eacca36f64dbd43f343eb9681b4e10b8b5118193428f102ee2dbfad6be81770522b313347312dbf73e6d38f92759715a2a557c4 (by decide +kernel) <|
  add 631 0x189d6f253b2ba661564d0bd3c840d9073bec4ead0b96443564f5893cdfb51a8b6e6a3accb1a6e249835a0badbf0e24cf97c3bb2848ac741c43f5f9cbe149655e8a33ef6252e55554294af5ed353a2f36e9c834030a613fa60276ab07fb4ef45386bbd101f7ec97d579dde0cb8923c547c6c53864c61be45ccdc3b5e125e717f484d83000d0a6efc93beecce3d9d54ce878d3dc09940b137fa610f93566b6f00b372ae5b8c7139289db137189401c61935d65965d18f37c933fe482929eeeb2d2ffb2b25668f30e52c4d0470e9ed9b4713549d6cb46eadabfdeeb58cd1c2e68fe4b56057f1920ecfe9ba312d98cc68326e48b643a3396add7c8269909ff1270d6885dcac0dc5be0d62d79f3f67d90bd8d6b884d5a6ad55d2a2cdbb2dece91d27f1a8f9e636dbb063474d1b6abc92d920617d431979ae3bedd51945ae47dafcd3269812b46836bbc25eb818842fdae49051346430d906dc36473a98d42129e1e0e902acec9c1c8f166f52f975026f47c20e37d5925f82c4a38e6b4055acab36e6e32251b73679ee2072b03a1d1d1991de4a627f50bf4eb02e13387ea5c41ed7dae04f401e4ce86f66f05324716467c697a4b2140a00bf15b2864c5cb5b7c5d0a788494cf937a8547708e2faa774dcba5a929baee62265e19dc63e2327dfca509fd6694a6bd7de07005fd4e482ec32040b6da0f4d1722e1cdb4c59ccfd22a7770f5cb61ab1789f2c7f27f1aea3a407464a2e6e2fd923af704cf0312e9749d3a19f2faadd39ddbca14974ea9c071d79cecea6a3879f40e69d2353d99a38452025c3660f38d54eaa074359a1dbac870c8c0b6b8c7f198ffb987b5810c1bb63f85a0ff25fc965125d2da7f1d4a8c697249a96ddf8e223bd65d4c54d6d45078ac392fccc31108b59481d8827332b852e1d0282ed0cb5b3c12ab8cf3e09ae3b2f819b91313824949f4acc4a01bab68bda91e6d69b5b1bca15fdc6b5fcb66366d34c09568420bb8c5a8496cee4425f2d8fbecf898d026d068a42ab0591819048cb5375902bdf7c61f9151a3e6ab1cf3110377454d4b9f666a0278aa9f9fc1a3cd0bcecddefd66568ddfde529137e3238e83074ac4be70f5e7546395768e25ac4cedae38283584aa2e8df53 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block638 {l : List ℕ} (h : Solves l) :
    Solves (638::639::640::647::665::683::684::685::692::693::694::701::l) :=
  add 638 0xaa3f63cda14e5f4c815434d981074a36b6832ca56acd26b436b4ea235fceaa6a2cb1e4a9d04a9c98a731e8a0f0f0bb554543c8552e30afcdf33cb2d3b5da9960d2581b0c2172e6db08dd6ef6128c9d86f684c97c6078e4769f8db5693c12aa38a10fb33ad8f3abf5435cd2f82879b5548c7b53ed43b4ef88e2b6324c28976a36534766d5bab7c76113484a7b39b2177fb5ae8cda6e6b449a89e8668411dc4b280305ea1af3510541a3c6457357c21c0035be3071ff1f2198aa2351c9af0a172fb3fac031d97b4ff0ab1662993ee7c100d3e03b2f5b5c6b2aea1a6329231e941e30746e3ce370b038c87a50d9af8803524efadc7a9f91f68df8c923a4700b7b6c9f54a955bce16e7341cb281518345c958851137deb1ca06f9e86087d83f7fb3530218c4cb88aa3ada82865b89f95c5ba8a3dc67a1e7cda14872122c3aa941a2a36ec3d28045049525b94f832ba2f3090f1a477ffd2536fb9a78cf5930968bd52f67c36ba8f849730d520a2bfa398b1dfb5b643f382c3be36d80ba06c6c1fbe49733ba2e1c95492e43d8cda0cd7446b265388c76927cc0bcca854c9f856e8fd4194bcd8c3ffac3d4cc1428dc6c80d0706c663036864c00fbdcabc4a52080509a9a69ecc6f57a4ca576b3eecbe501a70e7c550c3872856b92f21acb0ab8159bffb8cf0e40b7fd7053c1efc3e3f88690941a674b8c1fde9ed165b41834dc8b40b0f41eedd3b285bef52a1aa77d1a92fb4e075981341ebddb532b7168b9d91e258869af0a40008f52963bea04a79e5d1745035814d69a933c034f26aee4f0d76fb1dbe128526108730665ad09fe6871ef5ccfd7efd871b74c7e71fc75152e3169519a4fde3e0b8cd7ff4776361a9cadfccf78f896bfcd8ae54580f99eef640baefb0cd334f4ba364293a02c615fc088c866f5f645382b4a36e019156ed169f0196a96268b430f76659e4c6951f1aed30977de2fb15d0b502d98721a888533aeb419bad6d2c5daf7f46d2187d51ed4485b266fdddcfe074a771e289da7acc4b67efe2e910ccda64adfbd1450feb68214068f7babbecb5f29b5ded252abd57b2e8e9f37ae1e1be7621af0b98ddc2814f499d560baa73e83faa34f9bbf76e1caef45639016cc75fa140c16efcbfc02210cd07160 (by decide +kernel) <|
  add 639 0xa71834ef2c8f6ac02234d1723bcf97dbcfa0709a1f0535fb88602474ec66284fa6f36f96c7084fe81ca240e633b86b848f679fa5bdccacc50605f206a209f8ccf5cae706b4b3ee19836ffc03652a9acaa9b5c3d8ba57fa1e3a7933ec498dcfc50c53593f3e4b700d5e9985196b58502e9dfc50844642d66b7ce7610795c934fb974c1ead3a0260605c569f7b74cca9d42b55a53798b327883fa5e6f2838d458d053d759f627dfc55e3b6a0606efd403b32f71970bd945de632f3058c5b7b7cc5d6c1944578103b28bf7459427b11fadd8943cd0d57a49aaa117b67e2403f10e774633865a6cc54d2939ff892525ba4dae2b2c17c8df4f14e80d27f0d76ce10f939e618baec48c925a43fd30b81f11472e0ffeed3f7e3002c959e8de3c3d77526b3999e1b3361370d8a067879a952e2312ed2be19e764c5abf83f94807c2dd97b861f40c6a441ab32bb6c59e7996d80b2c3f82202cd8502a3f45fdec1dc6eb135e503efe2f8b1dd2ae79d58bc614e1dc0a7196e29c6365964f7c0b226b3a01ea0a39e84a73b32b670fb411be8a7fdb87c48bb418b89a22fdba4ad47ee5622cfa77902401f7c871ce6a34bddf3138e93885a8817dce1748412a38cb807ec4ca0629cef38868299194d57677ae897a6b1b9fe8497fa9f384808050d3f16c974a2c01cfa6d69e77ebf0f06e9fda2837f8ce63b578470aeffa295a7a4244fcc651b9a82175bd8c1eb45cda6a736e33942a8979e2fcd5919cc38f1868e92c3703c3fe64d0f35af0a6fdc0bf323e57c653d61457cb5098537c178d1d8367b0bcd025801a7329bf0a1697c592bbd147109d428d3ac135fffe7745f0881b2404db9925a9abd0625486288b5672a02bec2c563aae99e4370653d4deb44c8163c4cbe20a9a72f97f9b482e762181e02aa8e07007b8c33a5acf649a595fec9bd74d3710604c99a21ef381b2d4171d2657dbb9451da86e8c440af851ebeeb050912f93d0ff7a4523e3d33b7884e00e6e2c733a93862d83feba7b7811e39240b9706079871c36e1c3b209254ed632756766cb84014e16bcb12ed850593431d3f03c27951397a3473ed14c0d5485044648cbfb1b02ab7a666e7dbc9981acdd49a30348216a3b78e14086d62e8349fff4bc13f1053e8e169c93b (by decide +kernel) <|
  add 640 0x87586ef513a4392399d1ebdcd80751e6a601cb9c4b52dd043b90c44df763b80c3d108969f6cf9f39fab1849d9094439cdf2fd4abb9e6ba5e8166a64447e46bfb3f3f592ad104c5a2dbb718e1a4d79650713468d29babd7f2782af6c74c32863f4fe1400a64d2cb098392351142be29c878b7064e35c578196082810a030656337294f1bdf8fba481ccec666a0724dfc8884e0313c77ad0c8915d4df61624a732ecfd50178351a7dc5cce7e98dd89b61a8cdb4261f4561fc01a039323ed040c0e01148deb242ccbce3a8d5df5c2d6ff6b50b806258a69353ed6df82c72c29f1f14af9ad03e3ff603360a45dff2d584837353e26c3987490d1dbd1b1ae7878d335ee7a2b11d1ea966338e345a30f803bcedf5873c9ac802cce2914580f028583f23d5def6f360b02ff8c59ca8b28595fb8522cb393a93900b875203507d7f4e4fe7caf7e0a24d68066878486db43e34138e1c6635d47b3fb0eed832de1482a048d44dc5ee7dfb8523360dca688ce497506eb57cf61a420b7de76331afa4ea6b578d244f2fbab34ea0b7eeb95cdfd649cdf253c856cb45fd679a8cc7adeb3cc3dedee9a0cf26f7d7bd3ae20ccfc854d81b4f0ea21437e1c952aeb7bb7d5edaf76878204063c496ee13564c133cc16b6f1b5e26e19c60f19306ee85455a6b0410ff6a38037fc007c78638b3c8e267bd1c53eb5c9a35dfddc37b8f65d40808934185ef7934b4f6dd2db8b5dcd4ecb635925aba7b16b754ab3c72f6dd022b0feb58a6386907158502b9fb7b7fa13629340692b0452100aa3a63aba72795c7d43fafb0e1e8432d761fd2758cd19227f37354cea81e0fa549a88bf7ae8bb93f22e07b0280345dc54f55ddf22370433dffffa784be0298ab6fe1f4513181e1af12d2ba5842154231bbc8e880cb012a30a110439252be17756afb8cb5471c264e971330cddcceafcd634e3b015fde2d6d333659d688823b26426c1ee7b0f037f0bb91068bfe5ebc0a8d56a03e35faf2f8f83a31a9c26f79bf2211df33fe0ca09af8c298d2e8fe2d86f539d180b9d7bd89c802a706afc4b229a51bcea70ff350d8af402881e5e53947d2c8085d0ce27230fea795290c3bf2bfb38977616b7768a38d7b9ffcdfe10d6fe7687011dc5cfae27ba7eda26218698a (by decide +kernel) <|
  add 647 0xcebe9958c7c38ab872d468f81ff69fda044b293db61cfe85ed4de3feef5ac7e89872ffe31bf02a867c0e489d5d3655b47dba02bb485da4b82973380121664412950bbf3b2f3028526b7133b1b9a9c4d0283749434bc3150c76cbae25efadd1357712440d02b8bb1f12916339f8441c5add04141361009c52ad354323674c1541f0a288283155c1c791a00772ddad434dcea6a76f3b4dd54f4d9fb7fc132accb64ad519c459de210d131b9ad2710ae7648384369740edfbcf752c855bd29d9fee9733af9ae93cdebb6d9e6d5dd3329b3f39866e2e0803d7499f12058488037d873af102d0cece62fe65ddb95dbd45a4931eee37b9e4a43e97ebb26d76e1b1335fa0ed2850be45207ec7333eca5535cbc4915ef2d3294097c68fc07cf0261af928524435237335a54ceeb86f32a7ef7ef77e74a8eef8cab4ba9843c4cabd867b1094f426120e454dab9c5426c11e56e6dc30914ca02ebc7ded4a72bd25904b5696dd091d78411d006d89c577c313516cd7d2a83e91acc37616a87506f77f6c1821d79c9ff737a1de5451dc2b37854d059e8fad12313b52f5809ba87cf6ada634e8dba93ed80d151739fda5f6e7ea92ecf794b224262819202511ff58e716179208990c1ddcdfe4b0008244f274eae56745c48a0b99debaba8c01555972e80a060160e854197a70be8061e956c273ebd18e7a97bae7a9407aa9f43f5cc17f368313f799afb00aa54507206d59bf4144a9bff720776099134cd94dab9227c00fae5d020fd19d992bb4513fe148dd685dec311fe2460c5c60c4effcbe2b52b35fb2af5ad19165fdc9a0925059c00b8b36ade1eb85b34b31c64385683d85d2c12de6347aa70b57d1e26594ff7184cdcdf638ee821124f66612df84c643d3a5c17d6d6fde81c9dc9883ffe2981625e04bf0e9334ddcb99f7dfec496a56d27486c8ef22448d766e9b022b270f3fa3b182284afda360ecf7b471b84c11057dcf413a43591a8ddc84a7b6cb0e701b29cdfd8822f4eb39d8c0c64fc8ed423f2cd391520f3a681d453df64335f74a173865757807b509f76792344324ac9fe5119bf95466df10b060948f79e60770cec0a5e89792965fe9770563e228e47adfb8be46d9f43819e02072a812d378dd2642f8f5451e31a78831046a6aae9b41cf73a1f32c7 (by decide +kernel) <|
  add 665 0x45cec0540ec55235410c66a18cf252a49b696d53f267ff564ec8b304906064a9ce2a9f044b49bf5127e92c3b8f10b879bcf3ef6a066937c07dc83cf810f4cf09df0eec04d1e58de2114fe06baf83fda6d96cb8325959e5e4c582096e4731407482998941e674e288d7233f52d4350bc7a716f2e263f9fb9cd0965dc3af7fe0525cac96dc47000264500693cb89a946a9831ab688222becbf12535dd0c99661ec78912f953d7816b85ad25504e12d6877ae2809e888f3cb57e09d4b1c8bf100e8de1e2aa6ebbfb6502f5b31aec8dfd7f1fd4b43ea2ea5431052998526e17fe5429c4a3401e6013db127606ed925214ced6211cc2219225030f56030c1dfc059eef6c0919eafdc2d613557ed7af7b467a6c38ddd1629b496bec9460a874fa54d3e09ef7286f99a28195ac9e01556b153a99bfd95aef7dcd77ac5ad29900ae115f91cdc383a4128097253221cde998d11170bbffaf5565d6063451ae4fe533c4d55958d38935ca7e91551c1c22a7f061a7ece4e880956730d5ece302c784defcd21d00157636dac0b1441285868e7c6e5f1d9ce2a3d37d789b7d7d266e08e0bb27cce68ef5ac85a99d8f3fd8785994542f4a7187521c19a30dbb6a43fc20c71f402f2feb83d97926677fa12ffe06847820673bb5f767eb8f16a69ae1f17d50a6fe177657c6b8f38d33e0baa33009f5a421cf7cdeeaf7ef259a7675fda717fd063bb15694526f2dc2b4799faf819966e23965b41478e166b253e29adb1a330c79a58f243f4729b0e152949420a10346bfa03145c25ba8b7c8a35dfbd2260bb825d382f766ce05897380b155a6534a55af927f0b009afda7a142ba1ba68a6d18e1e12ec66b76a752a187a20bc5099b2a7b3754cb983ebf2936cce85675ac1f88f0ed548e1fec9826655cc22a9fe9111fd968cded7f9390f5b91b277e780ec1bab09a489a740b31a7be3227d6e01fa118ce4056ab2bdbe3056e526d1971f9d30138d05dd9b1ceafbbe5ed6906f5fc30f77a3f9a70ed1c87598501042fa80c8ac6b1814ece492d3978a916b431e0141007c1eab4fdb91b61779fe1ab37c431a8e774cb0f65e0ee9c18c88bffc6e2f89eb0be3f60d6af08f9ab0c3e667003c2f10419efc43d523acb8afd44788d8f11c284c26b4d01447348ba415ea2ede3ca4c0f23e5bd84a3c150a1a276b2832e8daec1adc090cdc35c3ba1c3ec7 (by decide +kernel) <|
  add 683 0x40d436cb2cf74ce53fcaad60620efa856e34ad04d449a785e1d0948896aac08bf9f90d439d1e7a012f1d8cee480712485a1aafcbe5c2d85ac44bc9bf4aa2f660d4b7f0de71f5a7f65d6b8b4bcc8e39dbb0738c818bc5f9b9078936de763a551d11bc1ddbfd8ffeafa15250700d29df13e5b4b01bb3778dc4a604c4bf25cd2da99b0938aef8d1ccef4605935d384464a351e4e46967492ec5c3d4f21b5631045bb6ac91a61a96b84613be595085f143b24a460259d557bdb81252b108c4935107b5b6dff24397e4fec7429170b7b3a45419ab6f73421410466668b9a1c43bbee8aed9f90b71d7ad7b008b44f320d5b51d00cafd60537abd2cd0a12b5d7c9f57e9cca8d0dbe2033600968445cc230d18eee844a6ec9d631b35cae9021d234f723287952084a24c3b7795adb8f6e5fd73f02f49926bc78f1baa78c98e7be02a04be1ba2a78327d94d5a093dc5b6de8fc808329c3dadf07b424c3be7b999a512083220bd24c1256bdc06419aa83ee82d115a730ee31e1ec1863bc8d09c40cf44d9d1657f86300dbd498960c29d8ba2a8068f0b7db39a97875e0d6692486913be7945b029867f223b161df437b8b78f5b489f6bf4a1e48b60792769872055a6ac56217ea8e2b88328fe0ee1176668874ffb244c45323b2feaed253ce316320d56865e5ad74377b051cdb9983fc5987a6410a29bbedf966feed6e90c95f599a201b8fca0d16de96aca2afe1d84dc5d5361a80da41df98924d14d604adbf4d2de71d7cd64dbc609eaf0605623e28f01ade86834026e03d66c9c6e4da4d46abd78b5817e4ea0d983ee86c0b6f58ca333020b4a43db92afa5653ee69997bbc373ce8967f32faf67111e357e5b4cb9fdaa27bfe7abdf69f88371f0938804e9fb973d99aeb292fc6dc1442ac12f5c1b9b052f1222ac7c4cd44a0dcf95734a2dce5cd408256f84b0ce763788f0c80ac0785215da103591e5967f2096eda22c5be5f5144168b51ea9627c734e4e65fd3518a08f5d233609dd94905d949c9e52b133159aafc93bdc7f7bf4454d04fa5fe1c985e4ff65c85a7e28677703af2be807786aadf5c0f2eeb4cd6e92f1a5defa75a639c081441536f4714f10d37d70132ded6319b91deb632590f919fdca68f49d585522197c9b46a5015013c36a1a60b58b8da491657c86b0657467d5c56b7999d0db63c18f732269f3e0d5f4e914881fab7fdb3190598b61bcb968d913d2bc5faa61a2f2aa585e4f1 (by decide +kernel) <|
  add 684 0x61e64e68bd31612a6af5b9e765421be934cd1bcc5929bf5b9a4376dacc1eea79bc9d0503563740a473952d8b54131782e34983b4ef5c6f28650d34e098ad5faf723f76b5103eb08810053a1aa3acaf7f059cfb609fec8e87a7331e5a2d75fe4d24c26da92eecc4ed0c5827aee8e2f7b9cc21e2fffa0e173a75c39223e59c14eb6cbf7ee4141259de19b949568cea87360f10ebfd6f35124c8152079685a49115053f908f975e1db990a626664e635da65edd1f1e8f9db76844dd3bd816ab3818c8391975a356fb4b24983a8f4efc2e873e1a03b6b4f5b69bbb323536ac526a2151e0f60f93425dfdf746d5027a8c3ed654f5bd7365f3c2581e59b431f689df7559b1544d2ab03b4f425d4f3525bf620dd4cf0d60612a3df5715c7178b1deb2de1e627f3d01f30c32dab0f241744db684211e61872039223b9c30518e26925b6bf7ec27f6d60c7249b7cf8debbd0e1f9bca9d9ddc73e87e6301352775c5de4ae77d5442f9c85cbeac9a2c537c2e8bebf9f4dfc8e7b263efcd8a5105ee58ea447c2a1a2f21755d1e7a96a9a2216a44d05e2c1ec57967fa5c512a0b7d8eecb0839be17f50e497dc098c97d70446c4d21966b4318db0ec00db1321077652443df6f90fff2fe705baf2f16569ab03298a3fce654d2ccbb8da269693171d21a9c7392bdcd86839695fa36cd1a94a9002519a657fb5379d782caacaed16e105c837f1fa12cfa13fe62ca38e90b33e1dc8795dbcbc0dd815e77e76a338661bf472a051b871def3d6da570ee965fe9b8d312ef53b96f10697f93998fd7dac456986e3bc94179789a9e00efe8324b9b01b25c59a09704845b0bfd15983d3c1ee3b3aaf6bc5be1bf90dbdf0c3004eb4a97f3a39b930490731f6f34eb0a36859886f3f63c073fbd8a6f6b3e62220a340edd0b9026e5c45238281cee4fb216c70ac6d324df717599fcae794c90e147b033c81defb367b7ed975849b326ddae956787d0168f4f9fa8a3b95d81ae08e7a05c9a3270de2061647f0f5d03a6f9315bea33b619bee2986dabdbe70105b3fb5d4f4f4d921cedf597bb4a4da72cc59d5670ff200371cf4761a16052cef47945b3038b6743247306ff7a3d7e886f098f14c4d2a2f485cde6fffa53f96f57a3e85c40462057fbd58052da258d1ed5d8f2518b7d76c0b66d9e7718992ecb552d7a1d0abca63e10993c04feb4f11a8a69f581afb8d01967965ca01fcde244b066d50d4ae5d3785458bc8861b56 (by decide +kernel) <|
  add 685 0x54e2f558042f5529c940cc857c1d033fe891d35789011137f26660351d7d5d0308efd2dea0e825b61ad23703472da6173ce12ee51d8002b1f08ea692c2b36bec18563c5539d48c5c80728beb36f9212d77262fb48937d425bd58a625d532bc1da5336bf539999ec2cb4a92bb652db5bc68753a319b6bc103d19a774016234433a62b5c49174647b2f128879ebf0e624acf97cae827b23586635486d26d2735789256ea250fcd1a5d3e1881ee372e25eeadfe90b709b1c89dff9151bd968f649921f04126b9bfadd30808ed14dc0cbdfdfc189d5159b0276292d3863c0fbf14de37820cd48fd93725478af521a505a38034aece4e6765ee04bd4cd952f0fb433aef5f997a4c5441996baa4e6b4bc4e545bbd6e2a631a15e2dd4fa475502ee1885caa4a4314949b4180ce4789017b51119d6514b9f70741e4dfc38db8d6d11ae2246e0699289bc6b2e94a552ce69606e45835209d8533fc2460709536440af62fd613d70b37a231078edf19ee3063872c1fcae5f7777d69e7fea70f3138ad9824bf5f0294f81d46d9d3f556878b2033fd09fa32c118c46b2fb9cc44eb50c59af52c4c93c1aad18594fc8f1ca6c574e183349d9bce2c70e213656441a3f7560027ec488bcbda5bb9d5a118c25ba6aa0c06933dcdc78138e48958a3dff148cab699d318d679d3a163828465b3059821e1ebea2815e5b3502e572df5f85697d65f974d79128feee488b495738727fc81948e840726e3be9be1c65ff4994e7afe0bb59e73c1fb74848172a29ea3baf70b0abf5f0a3fd356fbc32eefb385e2d43ad3aa8f231d285e33fab17d294bfac788fedfaeb434409fede05cc7df5c32c0309422d4b2af9610c7356eaf39e864bcf6aed56e49c8f136618a802d16c85ca9d58036c055fd8ac928c0757c508bbd135ef1a0585d2c07be87dc633bb072dc0314a6034f8bcf377e8775516991f0ae350ae978707c570c6421afde6eb55c434186fa6f4829d54596d15940008432514ee4bea37ce038a40835ac984c4433c361e2a89d33bb2c867d28d1ee38daefec58768b35f18ae1a2ef9bc872cdb2edde7f237145500b802c3f6c6be3dbe1c7b8a998e7caba85f3cfeaadd71fd0d33344b99f5bd4138c85fe88d3866b43a2683f39c863f07fc2f291cd4c4299be1e8ab52927483221c8b525ce0e518ca94a1c9707c1ee724849e21a547012e1b7f48267209d36700006816af0d4d6069696714231baec9a81f92f79944b (by decide +kernel) <|
  add 692 0x411082c0a2db2221a3f89c68a2d84916c9b9ab60a9d7ada89b7488db282a4daa355e03a165bd2064031b3b6be2751d62fc70b646e37c86d93c41d6f728b02ee9bd4b8e040024b61cc58c16464597c4e2175986a90689246d7bc051eff9f2154203fe67061d01edb67a71627df8cba38a87a3a31b8016f88301b3d6acad12752db150161f62ea2830a252b1f97631550ca9a0f99b1976f6c82db56c48bd0fc6de6504ed8131879f9b1a7a587abf16bf97208b071048b7a20c1a70aae57c16dc2d75703fe0dd43ffa91d73506e4a7f5d129ffb7365b4b17af7ac79376b62392f982f424b199cf87bd961947fbdedaa9f397646637bb676852d1766823f21f7ac73b832350a56faf8247d56322870c502bb16490639496ef0c7c0ae94eb06c0927123767a4f287a77ef53bc6ba0fb6dea2e97d092e89b95658fa1acba3e454d2b8427686bd38f31e89af367dd829a369b51d107f55dce34d5ce8f6dbf22871d0ac109096d3b68488deaa74417f249e61ff404fcda37d833723356bfb51aca57af38fb349adce750cfda3e1bda33dce6aab1f40ab40e630ee5744ed89fc2ed33ea62bf8e2ade90ad6bdee738efc34de9418e2ef002f027fbf89917e45e96a5fe08ace0f3a6847367f0cef5e956d92291888954538e198c8e7b6f3a6a4eb0933326246d8cb42b5fdc190644f88e5921005802252a0fb13a532678b6f5204b4c4787b76dd140e419fca9c999767439ee3f86595fba928c53484ff383664d1ba40b6a20600d8920bd56be0ace3df4de647692568d7805cd7d902106ed9ed55c150f37f13bffe7c47a01f30a71eb39392a3b896c35cb13655d8521855226a5f846292a464364aa430bfd43c852dcefde520d5636a63af98ceda20dc45ce56dcde0b7de62e1f4fc03a673f03cbffa851a47354eb01391461e6c62a2cf2852e4308e8f9e5e771a6d75965bac64e5373258f680df102528d84e71f86dfb9ec08ae0a4f8401513af280c26b85fe4db072340e3ba20cef57ecd254b781648cf080fe226ee1bca8354f4d11513f57fb1a68f6cf51cdfe049edd06ce5728cf21a82075d1f6dc92bc80e0a4869651651834be2889d6b89b91e994e1bcd5c99da171f05000072437d14ac21e10181e833505151269510d1eaf9bdf66ecaa538792b7a286c4266b36d048919db381f83067fb21c6d9dd4461c0b5fab5b86c0c3feb36d1d0f29b86c757ae2cfc02b2df4d6a9c1b2d6a54983bd772cd520cf212d0fec258c86cf64c910 (by decide +kernel) <|
  add 693 0x454592d60924c84ffe78db453cfea8c695538b4dab745971c8d61e44eaaac59dd045faa98f80d3cd3f5508ceaaa57da8154b18b312dce21d4209cede446dbb2aab38bc9bb25b5decec281e6d2c3cabf9e3ac3278b95dd565192ea259553f8063ba474ba140d873b3da1cd0a25baf3ac88df5de38b5db475b50be9c2d5e3ab0ebfe6e18ee525b1194780f3c8fe735708af14f859d8248c72cf5a676000df2ac4fced978d3d60c08ce92ec9653d7e002257e737d36df95347d65f624eb8c92e101f973c9b56753db163c8c749ea80f632042a3d959edc553467a718153e2f1ddd7797bc8ea741b02a4a4d869098d20d37e5ae6689920bccf48fd1dfd1e1b5b18cf7dc49f771e7876896f4242bb9fb57646285c47b03510d7d29acc3455daa060fa5d8641fd2b1bd565c11610ffbb5a677e11e16f76a01f712f619a143ba1d98bf732978f74ec4d0fca1900b74229ba90d07bd6ecf156ad3a48e01f11519c9a73098165b4ae3242825c675be2ad335950d1676db313b76180ec6570047899c97b36dd34c8549b0aab0e788143229a6b2cd51e34e703d922936c51ebd5237b607a2acec2cd7e5db4528f6a4c94feaa43fc9f29cfab861150471ec856e13784b1cdf04511bbeb9bd3bb60a0e095e179fd385652d866647ba69fc4c17734bd783c40c71403cc6ad25f3e34824f4094e1f55766f7b14569ce0d0b84e4cd48951336576ffecd65d845d2a7db11932233869fe535f68e6bdb1c6d0fb69dabfee784518e742b9869e74ce3a350327f66671b6f036f7e6644798f9d60c07b829541831d11fa0c9d5ba09b900e76b90eacd9384c9319a49ae691210cb169b670582a72e46cc272d1af60a6b4444cab975e1e313600be311607d375387a07f28481c068ceb7083d5250bfd30d2dbae35b18f4f7318473128f77d5fc800e0501331f337d993c93713e797d0806fb3b50537217bccb2f1e60ae93efb343ea9e31335bbad8e0a80f69df16f9fe061f5757a308601014c3ca80c2d191bfb863c1879d8ea01eaf6d67e773a169cb0b3361249cad9200a757c200a0b1113d7bfbb903ed115c1c1baccdd9b6f21d47dd618faec8a5337bae0cc20a36cb43324ed62ab3c8e235d3a4fd0b30a4eb4d59568a5fc53585157431814675c4f387e422c6ac8a24e61d8c5ab172e83304224dd0535e2ba028b1820d54ae6a2623ce9fcfd48bbefbe3b075cd0d0e30f24af50b18753375c17e26903a8cfdfe61619351735f401377fdaf763b3acb215 (by decide +kernel) <|
  add 694 0x3cdae58956f93bb6844339f4ed130ee1639c9040e7f7968ca508c35a4de98e433eb94dba166fa131ca38ea4d0e921037c97cedefc38c0d96aa40dc93a9cd5b38eebdb034d34ddb0467e48120ccadefdb69e95763c055ae117188f9ecbbda3dfe7f755c7a5c1462b35e7548ce3daad443e6f4947b01b81f8634ade516a86f1eb42fe4818a8cc3ccaa923e3e7d8691b08a5d9861d707469259c195456a09476b52f0d1839c822dc23423a8ae57eca06e067c369908ecc76cd240d0150ddfe66be57141cc77ffc823e767379b6574bd4e55d24e1c01bc9b26e89006ae9771d9c87ddba08fffd263a33def8558b615c75a3433ea5e26cf1860bc39d3bd25ef10ed93d3d23295d9ddeb7a83dc919bc7702e7673f10be83ed3979f8204e5b9067ad5eabb80a5620ce903745e00c72e09c1fb70fb514792ab427f94628ffc1cc2e8dfda07cc80979ebf8ccdde0c0b4e7d29adb98bd7dbe78a51cdb879f46ea819216b376aa1caa7aab831e19b00c5e9afbae1f8d7da0d913850c598d49d494092c1457de6e9454892f6998b2b70fe197110b1ecaea0e65e9b8010358b4bd68e171466e94b066e13923f51981fec8d273843fb666f91f9843dfcd6d936576ea0cceb3a3c3dd7c476c79a325be14fa8410ebe1cd03aaa2d413d763311d23d56a7d5446aca44e73909f0f80be5dbde33f8f08e96ec62dab0e2bb4a634c2eca0e7422d016eb59d5b89a625b6d7c32a6f98794cc187ff0ef8b853d0ff6e12d6f8dc5bdad7dc7140e0c32a78fb6d89d416a0f2d8106cbbd7ff9d233f0d3aa5acea46fbe24b3fbfaa6333a01080ef323c0090ae0274041dfa1d3dc7341e744957d700c834f20687539987309e64680f82ba3a1f053acc4dfdaee7eb8ee6da33259fe868e74d842864acab6f760a137a05f8b19c8ac9f1d972d26c67532b4f85cac359087621405bb47e5aa5915727f68d4a7f6809484a2d849d3a9278c425b41ca0ef642bca123d3ed361fcaea71ad5140101ca03c7d2b4f183ade52bed307e38229dd1df07ae0962ce602f6cfe593f16963fee0a9db4b189466f7d87af6679002507b3797823232d35197ff15ebda155696e66a200518e3254cbd05a657f106deaeab3c0cefcac4f02749e5076165230e14d1184e1628d06b3903d34da746dc76b3ecbe839df65488e1084b4fcdbc63073189c55af7a39f595749dd9be4d3951e4a66bbddaecf1ebb46725023a105da459ab5dcabdd0c39e2c506804bb214cf3a736eedf8d24998a39d (by decide +kernel) <|
  add 701 0xa394624fc22aebf0ecb9e66741566f398f3e8699b81d7aacecbc8119227bb52c0fda31a7a4c591c583785f9195f9f57e6daea346ee123ac26bba3ce8237e6d661ed3d3f891ae5780a65a6a47105839141ceca0f688ad2a1646d1c945189e79e792204b0baf2c0d9674ca42e901f07d3424cf3a1241530e8521045d54a4983d46fe77981755b864b3bbca7062378476441d4caa8523a33d72167c22d6d3e78e2bfa97e6c647dd0fc5ee431feed398954ddd9b752b2d08d49a75f13ec67802931746d07c8a3bb0a48b4d9aa0d33de1f2069a20386d1289bc86d9fb58d8a8323b6bea01d3c567ba89c9010cb9823e21ac533a031a9217f37f6f490a5113ee02eb87db030f68d958ab8cb1bc8a7b4ce3e4e7f0ec5f3015a0b4571eb32564bfd08b850fa78e2af53bc03545551b1cee49be098329e6fbecb3ee07c7553d325e3a29e0aab508d48eab65611cbac37a072a6a91312e04d7f3e6f915982a5b41205f65e93073dbbde5c787724f3e03194a707bd4be66fc6a7f1bbd59a323016de6ace8c7e0ea5963a238b9007772a50e8bdde93d9e612c345c231335283d38d4bb6b99301b31e3d653eb6ddc5ab6dd80434b2fedd13302184ccb06d21e5e2ed4c3bca255675ac8e7fd9cb10ecdecb9703bc3f387bf148d3610b85a481b32a99520e22dcc38e4fad90d8bb8c87d24370ddbebafb8ab49f8e72c2b5374bf39394c4d043449f1204d1a97339a9b3d0c549333441ae574e479fbc103a6216ee41e4474b60eb00e48d2eea53f260a119a99dbe3df3a9a30363e5f7798d54c74b4648e04dfcc4c212a2672b2e24d1a706d23bc70b28e513e3eaa931f7a8ade8627c8979775ebdf0bb35ba52ec6a2f7ab0393a0cd7e827eaa1c21b2f34dc1fabe9977357c3a0c43f3bb761cf4bad348ab2fbb081736a5fbe86b009b2ae3441a6e9c467288ad31c3e78564fab71af452b6b6ac682ba7fba12aa0a53b0b980ba5f8cb86cb6aeb60c337fcd308357fcb0f03accec8de54416d086a18302b7cd1afa0af62e1be777e2b9cf6c366ee7e75bd7fea366cd9041f017245c87a2c7e633874891fb51895c76c4fc748c92b6bfaa32f85456ce95f208125481bf64345f0e2e93cb7f8dc922acfcb1a8b93febc2e929e19a631ff408fb2550833ed90233ba1df30ef4c643c34278de8731b49402e79f378c13aa01a6052f33a815aa639ab52d2c62ce8dcb6f7e8a9d398de7d217bed4afe079a75dd23bb319d8c2fc3bf147fdbbd5b2bc07463991371fb6d68c15673aa3f69f12f5 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block719 {l : List ℕ} (h : Solves l) :
    Solves (719::737::738::739::746::747::748::755::793::800::801::802::l) :=
  add 719 0xe5be7bb8cdf6c1939f9f6738724ed8aebda1dbdf5ddf3a8de36e1d1e454a3db9030f4e2cf22f6a6fa5a549b46562a0e24612751c3b01e93ad1dc7a716698b0d979452580f9abba93b79c17702d902a1fefa6a17e0454f43e0a151dd6b5890dc27e61ef9a737b212747dee78cc840d8fcd5cc96db8bdbe5385c678eb9d0b72b3e6fe612d582fac1d458432ed7d23d6d3d237a5adf812c5628e36ff54c316a99c74bc6390c417107bda758815136eaae314615f7440dfd1d9097e43698515fbe562790d61d28aba7fc86e1b35dd96c37ab73ff6f2987b15534e7106c31d0ddde452d79b778540243aba2b6776c54dbd3f218590ea698fcde8c360cb4440b143e9eb26a572b86dddf300fe9b2fa2b4bef7685edb57bd1d8f4e5331daa488770dd6ffe30d0c7582a6ffad8a791f173e1479b739adb1c5e0af6d12f079542d98691204d34d624ff4ee4fb2d62f03bfd90693d386f451b8ff73477b642a58c47ac2a2230fb103d13f8e68abcf3a9ff7ef960eaa3971eaa88bd8d433cad84b68fa116f4a2b99845902730d920fde9ff2800b9a7de81d2248cfd9a27e0cb72a0c86f1951bb42e3277fd68a7bc5784f0f476161ad24028b581f5d7dc52e9f08f17b0f9871b0be32f96687f8dd98691deeec8fda6b017c211c87aedd0765862d3ef3df7604ae2bc2ef3873d305b5a282c446ff669b8ccfe2e76ecf3bc7a743ef487f2e6fb99c0977cf414b0ff8d8817eff19af509c7f6f50f13b88697c24a40faadd33f647aad9e4843500594a2a49642aa9b8dac7b8866fb8be01183cdb9a04ce5915fcfc16cc4dca363a0528d9efe0fee8a7fafc84efef6b6c7fa0c07ca61e1659c922782b3532d0b0bc33bb1d3f69e2559f5ffc43479199ca8e5936593fa593def717dbc3051881deb5b793355bde132924495a52ec7dc20ab8afe9ca15ac70e28f68def5b6f006807229a3ff9cfc0555a402ad5ce08283f67f60a34393f4af387019f8135096f7bbed9a38d1840af00599328dd9336a8d8bea32388d7364601d81eef74a3143d81f2c7e4d17a82c48f3936756135b75aa9541c9ee85bd9b2ecb9ca44532b1ecf76956486daa440a480f56e9d560a18e57b0c13190503efaf1f972db5bef24ce0794f88f38c69e1530ca8b6abf8b88789d3c85479c3f10a1b861e63481116050584a5a953db5a126f4eeae08e59dec3f36f3cece7c3fa821da1e6783abf7269645f75437055b469707401d297dae451b5cf1cfdc39a2f03fe3a089f23606f1566b11b2c449d48119a9a2086d23f7bb5964864c078387dab214a0cb23f31d866ec1f1d6cfd (by decide +kernel) <|
  add 737 0x3580f7fb09306306d3db49d0df0cb5f7ef4d83c38209c4e79dc5e84f8b7794132bf78ab6643dd2cdcc8ac104ea7406e5a6adc4c00567feb680bf801b36fed03db8cdc42f47d334082c2da891a54f49c69734c23c7e34db285c2b0c4796f5997bb5fd0ce22cad7efc2cd3baceae7c094d725a648e2d6991d65d71bdfca86aaaa490f8f33d49cbc88b1312dd27e3c4720f29adf49317f6375293b8d43f20692169e227bd236bb7cb0fa474b33f8601b5e6993b9d4ca243f114a35a0c2c7e4b6a4a3fa3504ac522f2c2ca4c70fce9744d926f09fb488f30378e23cc82d96f63e1a9b3543acc60b5c976395bc851406be4ce54d531382e174cc153ab78ce250f50f741d45559c5693bec4dc53eefe2f5da1457c1d48e1e1654cf8b7cb6dc68221bee076f21068c4392dc8b2f4e809699e90237a2e585be4cca8efd7e364be29384da2c88248b297169f7baec473f7876f5c9fffb629d9fcd9a0a5e8c10e8a86fb501973f04295d0004c27e5f25df3e71813f583c78c51d1f316fd5d4d7e77aff5ed897ef124624c32562bc4c28c6bf33dc9dc56cd197d64ebaf7e43ff4a5c9e6db789b9eb28046e9dcf25f881faaba4c9d9ed2ccfa37a4dcb43ac9d7a494c34fd2a070cc5f0aacc7b92c2600200c5f6992910ba2939846c2373e0334d493f5be4e9f6215c801741f4507dec4176e8c7baef34f43f2f9438e4862a0ac18b0f38d303581887e4cf849cee04f45a3bcbfbb67e5fc9b25c7c7318ed94002bcf962b4ab4d3367e262563cf4938f2125de86723d4bad8e814fb1fab494ec8c87a25b3770a65671bb0bb786aaf00acee5aaef8b8a4cf91052c79dd6c5cf1fbe192275df5d5610ffc951d2aadf54be03f9ce08f3e34b0b8fa958b805db73f218e58462fcb4716db903485d0f18427e1bf84ceb5e7859e445a710abdb9c9703a15780e1ce6cff64b776433bd91b5ad59525866aa7abd956bbad7fd679e511cadb7c93ea65e4984d3c0358ede361ea80e94f34dc1d30877223b3190747c7b24543178b243bd62287255bbdd009aea4ebf9e67b0481ce93d8a61ddc9b306ca2094b9fd3052e0f37e1a8c8025537892663d65084686076fbe41dee168d908a942b1fd376e888dbdc0a8a27d0ebba9544cd8f54326ca270cd6c92b284fd10aae9cf676c1f187f9c372893d340a347f6d8e967945fa29fe95d0d804c5794b38966604ddd675e31737629dbf305b25074ef54d274b57af6055b3c4a3e2c729292f55a8ad793ec43b3d34a98c7f3a6faff202ab6dc16a349df8833401b03564ab8da7395b9e8894e855701766d5a36882844f882b9d2eec5d9e9abd91fee3d64ac0c40bd8bc134e0f8d104275 (by decide +kernel) <|
  add 738 0x573616f55b155a578350b51b3c2ef601232bf48b8d09884b790d306b29e6abf447a39890d4f70a1afadf42f4ef781660897909586fc8e2468a5203abefa5d74abad79ba38a39492efac246166beab8692a57dc71794ff673a806af5a4e39282e89837741e0bdd5ea902a94e40d6435914e26714d440fcc2ec7f737ecae6709e3a0794f5360a4c80f1ec1e646a4886a25950d142846ba605177039b3e702af137858bd0f137fb4f796b89e48a58a633c4e467158b0106e95117cf60b013ee4566c59b4bb19f0b62cef1f02eec043ce74785b69595d2d8a6afdc5b3e7f790fbe6ac0f177570a137283626b304df7bdc47eff1376e9e7b7d2cbd7b70702db36be497671c4c6ec6f6f54a56971beebddf9991f0fc6d2699ce9cc8e0384c240be30d216619076e58ebb765857ebcf39ba95480bbfe592496454b43e2e856331b2d0a2d66d0875dbe933b9d6afbdf7d14621115ef446d4bcf9262b22dc8251bb442998dda6608f0cfab07fe889ed394c6e6d675325acfd4b40f3bcf4f267fb7472b85f629717bfccddc0559515de04c932f99f91138c7c58b8a98805b376ab983d1514d670deb46ebd64079187fd8dd5f1ee853ab8e5a45302783862df008d2e0ea8a6649c45ab0dd25c207252f6ab954a6c8029b925e34fa7e9bcaccb1b5f61fe66d0ade9eb5b15b829829e05a8de191175a008a7dce364770a5c2cacf8685e2ee7671e89060d73b2fd39e1e351d84efe05c953507e755aafec461c3e14221863715bb9873e50457919884f59ff90282186b4c535cec553be2ad270134801a57183b9dd7a7d0e185ba5dd4820a08b382a11f4e623162c036690703e24a5a93746520b4791e632b623101257eba2127dcb33e29dab40a096d4e9c7f23fbca9761676092ca516cf78853b4d1840c3f68afe08909a27550dfd5b321cdf0df74daf9623a5a14876951ca04114f504470da60f6e64d3d31d5d198ae19a7e8a1fe840f47d411cd30d51ec5bccc261fe965b349c470f045d153b5478fbe66fb372b762bebf15add39010072917c1101b80d6be96dba53761a5582412556bcb40144d48a8218ae464ffca19ce02ee5c887b3a5a9f1d38078526c590e0cd3e7f2509fee6fd0f073f479c12556efc52028233f66394e556dba7e4318a769c2b614ba55f69a2c93b0c9b647e8b849292a9cbf5413ff74b9f03dca5dfa5d978d2d5ad4a1c9e89f3ac9a0defd27f66052ba4c281734fc4f6aab214dbf12215afd93ce9dfb7f65ed6ea4ef50db1ccd4b12c4ffe754c6f49c311379d111c6c6a1039a9c570b8ac5cc37adef8b4278fbc6fb18bb73a545ccc869ef59bf26fadb85640cb9bb48f903f944d15af9bdf (by decide +kernel) <|
  add 739 0x5197e18944bb31366bfb69d30d7a6f642aae34d868cd21e0f798bc07e6bf0482401077be10f21c8b04635fe32d0a95b111bbd3c5e54ce91846f9427bb9d43f7e52b845df7aa37b1cd46755fa6841be2ca6c0c6f447280d0a067bf51e48e23056822219f3dc1d9c78b857b457aee051f2fbd858e8cec0212141750548376dbc56518508c3df854e696e9b0810d5eeb2d84e1d50a9cc16aaba77ae0b3cb09071dbb3d1ffdc4c387fe02ed1ae7f2071b4bb1f30e73e3e8ab9d343453fd84573441d4174e1edaa5a7689959a3a48f89254d64c3b9e9920864dc2d10938e81121da501948287a195122b5f722cfa2b13fa8dddd814ecdd541a3c285975394a3b3aafba8211798d894c1fb5fd52a71bfab093695ce88f0703b98b9669be844513037921a1e03104ad7ccc937028da06ae01d1753cd19da96c9414647618fa2f85b660f5daeccc065a217893767adaad4770ab7364828f6f31508ce5e1fb16e4fa62d9fd62196c18be1194537ffd05fda8a540e886191276f5a5afcb8e764e9a2e5b535cc28dee988bd8b5fe4d296ceb49e6bd8cd7ea122c319a6dcbd40443497130d0c71fe0e2a02e36079b1fdba13319e1c3f4239576d01de70c0ff698d144ae47111003594e4d39b159ec768dc68bf001dbb075c215197f141644f22d2256965c51e6dfa69dbbdb9fab6a06233b62e880d69e7764bd9c4bc62a759a0faefe7bb3e44a91ccba98ffcaad69ade9a66b2c7de348e3b2b05b4c6bd479317cf6f7e9b6cf5f993c16bfd4d0f0aeab7483dfed37a16516874708f7e65f7d7fd1d7c6a125923bff255927c1645fc8e9048761e104209f9f3d050dc006dcce24de8a15fb7baf454ad681bd933fef8dd3b61d17e689ad4e2a893756d2da8b467e42ac2741db2f2a278d00470a948212dc97e5955bd1cbfa2503dda362c89451b6ff05111f5f6a6088d7d0a098f14abdbf79939606ecde4481c823f6a52f26a4b3c380872558489d859a47870c1efc7de53ae30ef43bd9a676200ed7ab94bf8ceb2b183101cfccdf308cf89defe6e78968b07cae1b8d7549da35cd227e24d99f08967f1c4ed98902e64bf3aefadf9e19a9a9d2f5635147db73a9c10b378b415728491c5a710a754c2d19e21d2abff0f98b8b06557307725427b9e67cea95e094b564b49ca9af6435fadc90b33edca0f2989748368fd069eb51c90e00fc2721643c5b8a3aefbeb7cf3eb36f2498013540acaf6ff3e8e39bca85a6ea371b302858b3e2bab82991d7bf54465692fd766fe372792b01ee3bb28fe70e7c3b784ecd3a3a70545d324066009e5326ab9c235cfa0be1ac63fc3c391a073455552ecfaabaf46a327779b55ca980d0a0744b (by decide +kernel) <|
  add 746 0x6a3072113426f08d1e10a348d6fa1f7cabd35a40ca8ccb3f53368fa09e4227868016698f4ef163d2df1e614f48ef9d5cbe3c785e2d3900b804b6a96f289e11c1e4b7c2826c2d2661a7c2cf6c04fad65c7270727fbc91ca8f27a81a80515931c1584816fe68378d9db008205dc96b98f7bdc8cd1e226acb97c764b16bae08130986e535219ba0e858c192910775b08a6d4d5b797cf8f6d28646f48ab2d9000282d6ab1ba822e31b1269253574c444177ca1c244b3c75705a9f123b594f0a74d10db944e4ae45ce31a3ea3b7549268e50cf5393a3109b0b1129b140ff7d25d66caa739974b688e495c411ba96eee8857f96b237c44c1bd42d3d4a1bb2492222c440c95db78b84a7ce29b37e94dd8de87263d274a7162e792f2c679225262e687bfbe1fb33187a8141007d94db3dd72dadecf941086e8ea8b5f609cf311859b67e0bdd29b25e7cad1ba43514d7706498ec484b9358f6cff8d63d5edbb4c82820a85bfae2f7fddfae362f2480d5fe6491b0335daf7c9fc4ea83c94ccb6f2f99fe47f8bfddb493ddf23315bbd751f1bdf7eb06766c5e9478206d183612c063d845f49be505063e721cdf1adf6b95339060f4f9d737c0518752d0b43b8102dcb2a509b3837c90651b154409a4f800509ff95a80a41cf7abd043482f8f44b7b385ed724a70cd72856bf3dbf465afd8960b36b453dd73acf1f36b68f96ee719c3576d230d4d43054b5dccef95504c3a37415a2435ad1a9095605b879bcf69a27f9ddfe01e31ae0da380db228fe13d9508120e9fb4f8c7de30a655d270f562d4589659987e0d7624c4a03a791af582b1f159650cd03a2117ad4b01f645c66d8f3bbfcfaa2fddcfe0a9907ee703c2ad9c391c33abf7e531993896314e24e0a0c8f9b59ca378855e4324eaa5d4208593fa2cd2d2f164722314a1c0c8f85cf267f3e21703c64f5962a45e53177a42f1f52e683ca3bf328391c07ab0a837941764ec7504724ba3b9a1dcdcca13855133760aa18e82ad59c3d14d6d114e65999782f8903961c7aef63ec8111d1cf200200e2b49f1b2227a9e0d4f7474349a9e877e29e32bca9e5796124a4989c94c8e15138da5e3a85d9120bfd32b84971a8106536fd2a387805c65b71430e85e14d268fd5040819b41b673df5b209bd54d0b0b7130173ffb5611e599cba413e5cb1679a48b78c445c2dd6a711c060c88f881b390cbd0d2c93cafaf0a83a245e378a3eaaa02c488aa11b16292a4b06c8b83d37e6ee3ab1ae522b26f3be0b55e61213beda175bd5154ccd696962d7c5d7eb625729ddab289c72088c4817e1065cee01680850c91f1917708f6eee4a76e484c3408d404394a8859c27174b6102e11d056caf521969e5945f (by decide +kernel) <|
  add 747 0x79e393c99956d7218a0d441958bb88983a871615b2dffba65c88cbeed873d17aec564cd072ebc9221968ff2958a61ec91a0f1bab27429b55a692931375b85344ee4b44b6f681c211a5bfa5245307a685f59f595874853b02e8a58ccbdfaba053874558bafcb68a0595402728cb73fe2922b38a1f5f990e77c51b7050df885cb2c27992012ecfcb6be4f5c2e5491bcc5097d721b941a64e4e00ae04947ddb6dec7d89eaa7980eb1dac66dc6e7132c3dbfc3851d43c567ef0e1b5c7b10cf757626b6b48d8f02009e36ccb984edf743f699ce44fe022f2aac3029fdbd4cc8c64c08368601a9322ac877b3892e9af8f6f852e9cbacf88490ff0ee9a3314f46497034e95b5c7d4be3b8e4850d17870f983aec76eeac97a5f2e1105bc35944550beb9fdc9db7abc10733a7bc6b2f3fa147857e9e11951d04766ac864b6848a47e8e449b4850f40e0f35fd91797b9bad442f57deb5a3a01d38de43bc039da1fa236a0b8a4dadbfef8351ea4977569f81973fc705e962c689f89c4dc6cd4f31cb3a1c70ed470afe72166703961ac208a1d18980758e67f29e6999ca1a25e4a19558b5fa165cfd3d8ace83867f6323a8d68a0b16a20625c98eeefc8cd8a7dbdf8fbd841ba1cd91a64e36e47ae042b61846743c51c73cccf302127a4e7a83e26446e923fb4d9521271af01746181977e465400cdc214e40cfc694d6007b5446bba11907830786eadb109b060ae9f358a98b023a085545b9d238a0ed5acfd432908528cac9aacf1e9d367de9444c0bbe8282f0b7c403320376ca849b4e83d78b1da9e955f7f3e1c5002b91353b357ef65577b75a5f77e821814a50e789898bc2bdb96b8e458b1c693487ee89326b9764b8b08589fca83d7c3a75eb3bdaed97fcea7582797a13a13861aa2301159b0a4eb52ab4d777986933103f806729be0b2157b3855453f6347dcbc0c5edab672dd7231b1970359286f1f5297cbb22432440b49852bf55fdf2f990f3b0f00a18ef38029d8833c68008e2ccf06c64a11dc17e88e89ef291eaca16b7e5fd023b64d2ad150bfdc99d7c45d5f019afafa6d623f7c7117b55f408d735433c8872d1cd8cc1eef69c6e1b2ea870897fee0dae5a158f1fa280c0d11d74336dbd1b8c8ae4ece62fbe0d0d5ecbc055cc83d812956f5b965c5330d7d7326f3b9323260cf40591089579555933a08bd208edb36718477662c7cb62a78fb8af0593bc17b992c883e3424d98cc3ab1e6632081da5e112c9df4c7518741bdce8f565ac712cd6702175844d17839146616431d595a67c670e7b53b18b30595770348c880ff309382d03bed0b8e7fc587bb22a62b1a7f9a0ab5a29cc63bbbc0357abdcb614b82ead6044dea6a268d4aab0b (by decide +kernel) <|
  add 748 0x736dd5487325280f6e06af670a6728bcd4ce49727d4bbebd81dc2e9cde61ac0a7f7eae302df658e4b8d02b4bc902d8c3835208e2ca4916305481aab01c7a239ebe42f0a90bd147fb6f4183e5675ca7c7e13c64cb2903d3161e45fe702527a7a95a7b75b206a17c100d85c9f6563aea0c40ddf766436366e84d440d58292f9bedf32235d9c3b34e0c1339ea471c3ccd194cb4d012aabb7c7be8cb9914e46cb6352794b1a56de66a4d43f2286156d516dcd84cac17c0ec798383b145573e8b021ffe1e4e7816ca4ec78c8534914b4db879483bd3c0ff4988b9828466c004723788888ffff8e437fba83616473f682af39c582ca1ec40213a4100fa8f66c8e398b158b821a05832f8918c672f36b66a198f223830c391872d5c1d2546d67e56e7debbf6aed6363578322715d62b986e0bcbe0458f51f71f75c5e6ab78fadaa343bebd29bed3cf15eb24414d301a666fe7d422ecf0b24b50b62cd1b025a29fb14725dbf93b2d6857f558c9fd150d4f179260d420885e315e868081a1293bd2b89230a77bae2796ab30f45812761ed6c75737ec705a43b97f792b28d3a591764cd0eb51f17d995275c6a3bb5a053696c47e79b197f9a74360ad5795d3477eb8c1ad43f6def5f5408e2bc2f082ad9ab65855bd35ba2f43b6f6e9b9a7bc143d025e5a87321afc4d3ffe105560587ad02c5cf66e3a4ad86a05cbaad61d7322858952edd447539b1d2af7c98b53a5c5a5e8273dd81ce61576a94db9107686d55d8c84f04c5fe768ae312c1c8c5e5b8a790aa8fd00ea8160ab9ebc67461f87c082bad97208d97418cdb2237af2f8f316daa8642a7f56cd567e469a34ef04686476dfdaf45fdb2f078f3e7d6bec3013127a48801f2063d266284ebefd20c0d645c8671f1eca107b4d67dbfb30a909a04d7f76d4dd0196efdf23afa7525a556762c87d06951ea912603c38be52d825f4f7d7b034c2c3f122cd7e227212ec7b6f118cf6efdd2c83b50e48257a6c816df372e5c5b95032f29fc856cae7734e9e5c0440eea941a7d5ca4e8883c5d13e1bf94039ca6e394e34fe9fbad9ed9cc634559feab124401500783b298d8749bc514809ee99ded0046fb06f847e5d87d51204faac0b5608b4a047ba44407e6cec8e6135d7f93efcc755d721e6fa98bf47381c9c69b7725a005c2643dfaf3ab73f6477ea4403f69229621e5ba6d4949b88c7dba82f007e026cecf4c3be80235951b35a92588ab35c2b3dc85f6b22b790c41d2665599567e558e65724b020f7d2c562a186f80f91129d0de67f141119fdeab2de13bc53cf14c66cc1e84e88542bb8f831bb8dd710f43e48909471807542a8ee8e9511be4f5727fef9a55574a9fe989d9d3bfd0898578aeca330 (by decide +kernel) <|
  add 755 0x20b69f8e3fe0f49d457752b1572813bbef61b46edf72029c1faa18160cda7713b226b4a2354a482d98daabf352808845334555aabacdfc0db810fcbc7219c8e66e3d981745614746a9deb665fd7ddf8bba0242e006011562a56950039d186f4f11ae180e34a12289b90f1b8320f32590c619452dd40b78d9f2c28dc4e60247cc6bbce50a920a900eb8825afc58c728e89259f98fcc069d770ab048c599b315e4c873e7f9b362ac7b0bfc1179bce1297cd23a2e07daeb2b8c80741504309f5433b16f79b7eec427992c88557cb5d82f3aaf194a76e424d3bcae827416e5affcc9222e197896ccb91b9189bb58fcd1ed2a9c226ab8dc86abaa2651c9be86f58f8087ca3c3a98878465e0e08fbcde1fc9c15295c189d3077cf292e77368588127040558ea8602024df63aac872261427097bc00ab75a15ebcf70d93b8dccdb599c1b7656544048306b862780e5c27a1f9f76964cfbadd323ac600f3c7e2ed2fb8d03cac0dca47fbc608e3f883f6cb09103ee77edb226d021ceb57512a59e747278d3dee6a475d206ebf5eb7273368e75ca2286eea490d4dad8f93231814b5b15961a15ee66401f9d75c009d6abbbb9a26b5f2eb87f195342f9ab3dbf244666fc3e90ab0fc392afc1535f86a62a8ad0c3706d52abd41d9747f28166dee72016d372d63372701e75081eedddc258f10ee35d0b699307f821742a5812b31ba85a4b20409f28ea3334d93e970cb9c77f8243fdade26040f2c391451beb623558a4760642a083651c425a341b2f5f99ba1524fd8c607a05fda5ce75d986000812f5c562dd758f8f975424178785f2bcfe0b86b6f27116d0cba7ed26cec9f18c330a85948f4c5d08cb0f8c0c1247204bda24f5bdb18a6b56a2e8cef375a32ff89d0f4f2d734775f1ff21dc0c3f333243e021f4f6fe93a45ecc5492ba347c8e20e51fafc8c22b3fc7f1decc0fcce02b781e69de96220af9d97effe9c8cc7f18450a5f9dba3873f0f571e9e66aa776885de3c4a1e0f915c5163d99b5417aafb37550d1357bed6d99bb62818d8ba17fea8f41b6821041fbe587a773ee8e868a3400fedc3e63cff5a4a89538aff7f06b38c939dbe058e66141cbb88f1b2acf1522fe98fec14d1d76d98b434286170159269f11d16ebfbd91d12e7f28d6ca681c2867206a99add5c767b548bd4f40f4274e490dbb20ede5bc5a6b3a8aae24d10ced7e9ea3a721d66dadee2bd0a438c6ac24057065476b50445ea23b8acaf5ec6ea2d7bf516b3cdf64843bd78b205db3ff2da41866c822ce21d7598d66989a24c2346f87f8ec0387d532b6065419d36f287b63aceaa8f1a50be315be497e10b74dd0e26a4c349fbfeaf108c7fa1dff6fc2d42ad244ae030e261b484962aa8abfe810310d1f1 (by decide +kernel) <|
  add 793 0xffcbedd489a89d469e02bf627fa2708b6a6287ac34bd0aa617992bf8bbd2c8ace5fd11722c14b716b4cb12d05e70fff1f4706e155b05387002d591a0b20dc2ee4d87c07be216d9d662f3476e1ec8ef36739c4cd0a048f7afa0e3ae53da68e1030d23b42961faa63741e529bae419139ac12bfbd945fc083b8453cf04f3b9d967c93d31582889d51cc6425e4dc10ef96659ce781c843bc4774e8a1d4e8bb1f8695f5ae1009872a309f8250ecc9dcf42e3cac295d522fe6667b2925a13c00135ef570e3b1c756eef59b943cc584263495dcbe37059413544e58940818cb39f154cc3a8bafcfa4ab21f9073643af8ffb5576df963090552f6ee6ecc131ddb801503ddb40e53a51459c232143dfb9dddc90749b8dd3e4454fadbd68da1d5098e8a25d85fe759c3c39df92a9685b39f9bab4422c53873471ce3b2d7d74ad08cd6916f5af2208d2db0c925772230ef9a61f8dec523cf0fd28e1f080e50680822078ff7823e5c49039f4e45e2319de7af744f93e87fe6e48b9b025903016d8d508a396a3454bdc04354bcf10c444d2665f1a9f4915de7577977e6ea906aa73df2feb546ceabc6f3fe637fd74753cdaf37dfcc0023d24fb83cd267a2b4af8d7135d657addc71fc0fce3ec9625dacd61252df5c0b01cbdda84665494ed2baea828e788c9b682e4b2118968ac94f85a3baa8f4b9dd78c5987d31511956a6f8b77718d57f5a7ce2adaa499c487d31cc7b07268df77e22dd6ee77eb2c4012f344e10389e2f38c90bdc8fcee0a64167be2610ee267c6ec7b50a1b516d96efb731cd4278c5d53cda71a4f1949d85ced681db72797f587cff7afaf8699b3d060779415427a065429b8ba198981df41800b6fd4ac71399f3bf50e48b63e06bc3d5b3fd904d27f98f414896cc1b8317cfac59c279e23071ed9a8307c58b5e7e4ab1a126caf7529d3a89da34c47420c62dca3d54e2fc623217f64105a6e70273f15995c222b10f842a05443c81e6fc6cef8ee6eea0ca778723888f88f534397fc1e55c8634cb127750370ef87167c6e06b307bd6807f479cb50c32e22ca5974b8f5c6707e9aa9636c26c87c2f4e2884f14be6eb2287ea3b7e1a0cec3c30deea89424d92efd4d83e2d00838a8a6cbcf1c665fbe5345f6c0ec925760f8f8a95cee70b3d3132d41ee39faa3a2fbd9ee000fad9c17fd9f9d2a98c28bd5e8519d9c93f21a910fed478e6bc69d96631bf150e32f6c8722f269d533f23e4dcb55fb24fccb455b30a5aa88900fafa88fd0059193d536124dcd0fab8b9742af4fdf8ba9b92f3b088bad8cdccbfdc986cc1c21e683de5b1202de080cd6aeb0dfff03b4ec15098ee7e91808a9604561614bab34164e0e7b356a625909219a5bc79c43fc00a2e41f882f1b4d6e78df61f24f430f45b3c7085f5a79d7e543093e98ee100adfc2c0b959608c435e4365d1c6948a79d25e1112419dae79b7cf0f3dbe73b803a9 (by decide +kernel) <|
  add 800 0x22096b1f456a1a42863f41cf7190bae1560bb44ec576862fb5cd5295f5e5244da8fa016d2b629826381aaf67000c0f352ff061808bf82a9f97dcf091f33b58dac698905c6787c85912e963e3a5d411beada197c0cf58b8d587d74c4141d085e3104a670173e5940aef44e262005867afcc64a659d9536d0b4f4e9217f208703e43965b841a2de94b840e334009cd1bdab3196855a81429c4d4144e252d49e6c80676f6cd857454ebfc87940788482a01d5901efe5ecd9748d46bfbf3194f0b2c053e4fe45114f7c9023a63d736233010b0b68ef7d10635ea7a2ec9789d9201e3094d0ffe693290b19b85ce94fc4a97689ae9efe54d35aa0cade202acc8547b039e717badf1713bbcd4beb3bf7e37c00ecf8d3066563359bd69182b715109de72ca07c4e55caa53fc80d764a4b43eecd57c9f8c88de7089fa3c282a375e7fbf38939d789781314d05e5bd7821a8b8ef7d8ad5bf07ef5b64bcf250f5a8bd5c3b4796d202be0cdf8bc3708199319c01d6819e05711ee054cf48cf10defd1fc8b96de9b0c8bce9c08a5cad774c39e4e7a9a6fdc18db41273eb7bbb58818b69ba83a374e9e5a55bac52bc6a421867d26767e2998dc2fbd031d689f0d8e41b7a390e438812791645a13c75cdde6c946b99812a7dcd0d9475a82d355fd1daf466399cf26afc62b5010ef874ea2f97517032c984e6e5fa8a1d115c01da5c753760fd433605b1f58b2beac126c99cfa94a9f20fd4548de8e5ff117d431bc5dfe320c81db0e5d1e3f1e24c0ef8aa5d0b994b96fc60cc66d378bfc9c07a088ad2a31444905b8091b1de8109d3c9c235bc432be4f6de02ed9a3b88cce61f64aa909875b9462b43cbba2a4b239fbc7b2d6a82afb6cd4b6792a1727bfa4bed91b0cc759edba7a83587c3fdb3b227e8c9b3d279adc5bd96e680282888e46fb1e2dd7d2b141ee685c5c39bd15e70e2783cd12c8ca52933921adadb6e011cdd91ad3904001902c7bbdfd488ce4de9790de58dea62196ef5e0088531f7cf809585fb2f5ec90d48492b459f11f8b45a96f883e6dfe769c88dafc649c9ea80d3e81851ed7aa87efbca542a6d1782a9eb81b3c5608f44dee3596e9d0f8601b5bd80a7533c9c767e029a4fd0c6f2df27ea436903e1b030b307f1c90f3c90cb4d3449f4d97fbc0075c02da295d8f269746b6330add6264c0cb7c5ee79ce1087181c9d9c19cc1c2cb71fd1cf5983b8f9569cf29138dc9a524505443939cf78f49a8f5c0bca4adf3233c5fe5b88710c3908ed3fb044a22bf51de1b90be8b9e3f3fbe101ff1a0e20b26f7bdebda1083ec5e1f89d7128290c8501da6b938d632d3d5849df286b4dc6d84d87678afd0da50f21348e8453331680ac228529e84b1bbdc62cdf6af93000e17cadddce0d47c96d2c71fa0f9b94b6ebd4bcf698113bf6980ae54f49c21fc1368de00fcddd026dae3e6ceefbc0b3c5537e890a5a4f384939b2da5226a3a7cfcbbc9f9f734b (by decide +kernel) <|
  add 801 0x29e67b650696e32804a69d534c6c56314213760426e432c108f51390583c09a99a093662691ba7f1e8b94c789b548c122230df6e70c0792b83dcf9827810fc30b3bf982a8bfedf9d069090ad13372f112b09f4661f63109fde33cd5ab1117a23683c3dffb895ee825e51c41a54a3f5c6aace9c5c32a5adf6b2d2c26e125c1657e616c0ee1ca22a71391744f0286796f5427ffa2f0835c16cbfb9e013530e262d60043cb950faea0e4de7c13c79630d44ee6db4f7b7d2eb3df911c128c1cca8bb147983b81e985b5d77409a5b62237ae907f5fb268658b8a8eb6f65b811d9f6ed011924447d441ee84137acd2b56780341aeb4aaf7b366a8e213a4a3fab4e0ca57fafd33d500f81fbeffa2a3d173565c1bcd8d8cbbaac4148ed1882597a90bc376729387897c02f25552f69aee067f4fc39e4397b7625f51e80e7c66b3e22216735c7dc396abab9bdbe3624664fa83aa6e8c16e632d261732668b26ff4e26863afd9e1059534977178035b26ce642480a9c2c2cb1e425d835cdc35c0e353ddc8d9c537bb123b30aff4f7449f7524550aef3bb14449f088311944f52264931b5d723327002a02eef4a3998303b2422afa4ca44c8e370573ae5425d994dfa142ac6f6ca1419e451c91b699f0ac1cfa652c2496c59147d0bfc973829ecde580c1d0550ea253b620eecf11fa450d160e17b0b9b3385e0bf291dfd47096c16c973ec32bfe69803ef6bc4de131b076506d3c9097f8d4db4e45df145013448bc05c8c23d37fe6eec87ab93001ab539946a01bb79ec7d924c03bf31d8eb6bd78601deac7b2e19b071f7556beaed05303fc1687e8cd722cc364dc6a39ae6084f8d8c85f8aa0a4e51037c61379f990a3162d253714f733bca1ddc9931735afbf04cd92091a220d8e8b7b0973e5aaaca8065a28949cf9d2b83c45aec48dfbad08dc0c5dbb662c9f8fdc1cb0f2b42b413dd30921a291964a7c81ab3cfd8ef14425a28cc2e0324d3b75637027be155e2b4fb357dc0076cde8128c8273436f03c3548c772a89ba6b30d2cf8efd00d4d3dec4b8a372e6f81913ca9ca7994ac67b4c4c8bae24e2b127876821809878fecb8d0e72a071038e7a37e354f9c4c975ecd3aa1cc0d63a9066ab97ad442e18685ec1ed4c5f5846b088bb11a201d7d3997b03fd69ba17c3e2da75ed0f8216f621e39d2eb73d8c0b0d74114558bbd69ec5f310e9e064ff99f7c95ed2ee133dcbde987727a438331a168abd78ac7451978a27f38dbcf1d18a5823e86123d0510bb2578b65107deba16e21d55bc4da6f90f3874d1218b65b4eb7f0a34e33f4e57b4888d819e9575eeab99e91a93428014b98ffc60caa2c66ea59374403b372ac4a7114b1457747e63f25d79f6e7e62be75213c6a0a61eba379f452b7a54bb04a01567a261e817c660152195d4a4cffdcc60cba3a08af948b314c9fab3478d382e5e4dd3adbc27454213e6c9ef58510833aa2dae3dbbb8263703afa1145 (by decide +kernel) <|
  add 802 0x2a8ccd662cb3fc0b1850f8f42ac8cc169a9c544c0ea8269bde21b4ff98fc647de0460a23b236731e74a4b069c7b2f3a895d6021d7f7b5478e55d1aa1088165e8426d8db5842cad999519b9ee299166d560b033faefc2b73e86043891ad9ccf5886ece5da6c20e787f54dc71530cf255cdb7aa85a49955cfbf4f799a71660df8fe945220fb867bf60427d5fc3aeb34ee4c39948e8d169dc58cead7a5d860cb981412cd80241eb5527d52939dbef0032535066539fd6356647a95e8a142712dae46489e97206fc6275299941639e41b4b5e22143a9bb5bbc2bc0e30237a5205d7cf1864579851608a11932d850052e76590ca3a6c60df36a94912c37102690957dfd5f4db1c2c3665b8d422d9fbb5148185641e4dfff50a2cf1577214fefac062847d2c2be71d3df8c748a1fa47ae045a3b14223ce257132e0b23c7a1be57729b317a17fab11f2c893c2ddfc6ea99134493aacc5e488278d70a7d406fcb2e25d4ac054a2870f0ac7125e0adeea245ff8e7c0fbb5c6952fbc35c203ed1428b684831d66394972b320c8a32f6b0a6e1241cdc6235ac901c4798ff8c26b36a10d93f995ea7bcb4f4340720ee9830f36cf1c1e9c944ec8d51294732d7b15253b43ffe858a6a81928eb5d904c4669072d22eeeeb5f13b5fab8cedc1780190e2bf4bfd1c0ee383197af253a3d678d298df4a02bc97dc718c713be07955221e7121a68e7eb7aa24dfd5d1501ef8452ce5900884fb406b28f3a0ebddce5ed6c9aac1b90e28d88f6345bc20844a7baefeee44b4677857d24ff429bfb8b6ede4fa115d5a2cd8597910dcf2c90ebaaa8f60ac440383e99c6277ae2c1b17ce7c2eb9a732ab3ed617a226a6af1cc2d7ea81b0fcd201fffe3ca73b32dd83da8ac9b51c69a64e91f3c3d5d0f2db3897fd8fa5815c92173b50741a064f2ca90cf1b684a56c70f80925873b0e0cf88f2dd1c3cb6b67213fa1f57be230da514f0237602b7f39b324f32bb3a2b688f6b86b46542e79263a94d3182e8989d862fc0a4b0e2ff64d422fb324a7f7aeffa1586e80e506e6c72fc74f0cb420d4fabe622577453db52bfcc7cf6251e8cfbe5596592b46dcc1b5c1390a373be1b54c7bc538206b520cdfce24be91d2b9c84d905adf9302107a14e9a636032209ae42bb3bd56521c7393372c3ceee74e829571821109c17b353a7910337c9e10022c1b35b905b4cd8a51bc89063313bbe850a3f3fb34824eb4c05d17c7e4cee0e45ace315b641e02319b845bf9ec0e0c76636b6433500305c5a40c94b5805dc907a16262da4b7d3584c4b2a1438d3e4ff3837c66468e0cc2fa741ae9cc72502140847291605b16850962c629618541287c9e838ce5dc6fe1ac415ecc83c46123f7c10abbd319709ec903515948891d9d6cc3712d85ec908770b7aee8cc90539aa36a89dd47049b0da7504534a6f676e1979242a430b5ee5a52762adacfc77581b8fc3399fcfc69a25a663b3ecd901271f070a (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block809 {l : List ℕ} (h : Solves l) :
    Solves (809::854::855::856::863::908::909::910::917::962::963::964::l) :=
  add 809 0x139dc1f114d3b277b675c3c653bef2fa4f70a37e31eb48f2eda893b37f0358600bbec62f407333d3174984eeb2a7fac260f0caac716d43ae9d92796dcdc280c8f8006a01d64e7ec233d746de773e393fc025a24860e29ec98b5e898941f55778f929c6a985cb378a5c341e9846dc62afdde5423a8ec1085f07da6baddd1b8f8d251a65cc54445fffaab0eebaa82b12cf908332a2e284f3daa7ad4b4c7ed30730e0bd76633c32fffd756fb85c1bc754aed61228d43e9f860b17aca0b965cdd7116c999d135b6475017ab786b85c5dc683bd2fa3f4379e90634f56734ffed61e64ecffe8a08dbdc95b9222b7c1420f04278e97ada361fc6df2945331d4929159ae05f1bb49c4c167a24fdecc96b06bdbfabbcae31ed547af1d5e7d65d458d3470095b82afe9d71159b22f1dbe69fc0a2b158e52245ef16159d81b4e799c942e63d97cb5f87ef46da1692fa4445fe40c10e30548f238fc122ae9d47732354507b54344dca96aab7f1c440008ba9dd0ab646d30ad56e2172897756e46c22e04c2a848e3366d90f37b8b0e5655cc727dec9fd9eec5665a3051eba1b608d88f3f6de0af8a01a71f02af73b72d9e33e3d9bb05101bd3e3c77da6ef68bd5eb4d8765409cbfccf71f7f88a990fd20b92007aa0a235b0fb190148a168069d87a89aa8e827aa49b2ee20d8ed5c9c746ddab04bc5eb3d5e9ccbd26cb90adbc934b764123465edfb0e0eff47b7d85b3a3596061c9feb511bee71c80726f7d21c5f9efed038351a17fb3d41efbc37253213d6a7b27063143fbfb038d9aa059449f975b33dc1258864d0a5c45ebe96b84f57c7896d119a5a18d8a70def9d9c73a9ff56a787a54438eaeca93fe6f324c335d959ab390e6acebb2d2d2fb9b14db86bb10e17cd7a7ff6f1a669c83937b9c616744e523205c8f87de5ae3f7ff71ef9f7e3ab68d7b72ee049d2c9a9a61eb41e071ebf3e59a1611bc10e5b4d06dab29f6a51ee20ad8972f83d1fa6cc583a8647651f7b4a5219c627dbc20091de581d0af77e433c19ef546f66ae447b3cd2aba309e25670d04d79680265643ee7f41c495c1ec83c88e1ccbc95b2be11a52c9d4173769d930a45d8715a303d3110c57049753657ace51af3198315c48717ce6ef3e054edbf34b583ad99ed3a33333a52059a22bb86154d908340d67d6973c2821b5a12b84eb24d69fe488d331ea0b8d3dd9cdb404e722510c8196f11d0f5824d74715d0e91c6faf724bd0c0610e6704fddb2d9a54e15df7d034970253a4d6f9284d0d47d7f4a3d3896626557e019d6a1d60450ce6bb62029bd93732b283a38d546ecf5f4893cca5de101402f1cac24c5d67693cae396842bfb3cfaaaee34b4a297f7e1b1939d2f9d31e13543fa173335a5fe79cd28dbceb3417450d9efa3ae98d767502ed97a0dc0a1dd84a3ede633bc623c9dce0ea602c9133409407a4f778a15efca4b25b0595aa4034e15394bd08691309c2e1431c4ff1880275d21e7a471d3b53584579b9ef (by decide +kernel) <|
  add 854 0x1a4bea8b271dae5b20a3cf8fd5f4bcb89d6fcb144b299e2013742103c90d1d94887e93084591f4a6039fdb7cbe1488871ba5bcfe3144896d3e7a9353e1ffcb4d627deaf2367f628aafcbef2eb4c61eae386c540e39c3aab9e77f1ad6a4aa977d78f7dfd93a17ef9d268ec69f971a290e565cdb3b3696af75ba5caa8fc071aa071181e7c71ce44307863d41b1235fc1b1b7396dfe3d2ac1892cd1b45c85cb2809a82898bc190492ae10908640dd04980e88b0d5215467f26f6c7324cd5335d05e3de91ba553fee382d489ddd3ce794bb2947b6cbf4544eadbf0b26a6fa5e6611f3f7af59e359b52e6ef20603e94bf762970020fd0f9c7bfd4dfc4f557d0e01601e647f8ef8ff27b2e2af7047826bd3557ef617f7c58ea6157bf90df3924ab51f77ae0d3d0718191e7c76dc00e9f3c9e6a387f15d6dcce315c7359ffc4b1116af9b7c474bc0d25c870ba337bab35a062ed22b82fcd9953559576d715c77f38e6ad0dfbdb207130833cd026fa07af3693a7f233001b6cef48db79f5a88d3b5dac16a82f7d27c3844f953729d83218b78ace2ffa6581c7db4f3caf82a76850c6ab3d3136c3ead1aad2db43cc05fd84832ec8917b73c2ae703765f9e5c90f0e269e0b0a9533021b6896e94443908e7024ba62b4248e9a4f0c9fa69ec3ba409bc099522da29610a314abaa172d8cac334fe6b05e64b8d4d0552fceb0366080e96ebbcce1292e8f074d88d7f3780697a4735c35da502771eccf2108a19470e677eb9cb5a686803f83a7164e292d416a2c173a7825b32985504ca0a5afbca2c505a27bde3054f50f7918b7443de55accf4bef305d923f58d680c56360336207dee5749c9fe13b39bc6e362cf8b3e0fa07fceda0479f10e6f5dac926a5c5564b91e9eae776500be498936d8d436755adc95eb44f16e6b71347db8c5884706a4678ed797d17c30f97c8161e9e24ddb6571673aa6a666ffbb6fd9ceb5b5e3f90408016cfb61c7ed722ae4fcee3ee083c45ddd4e818ada2e9af650ac14c493c83e6903e8911a338273d7066fc4860764bb7547715855d41cccf17aca5f0a700d9861241539426bcdbe194d802f935e5d5f131bd4932e3555c4d10f7f23661f557e90450dcde51c5730a3f0a46d8a618ec25f07bc707ea67a9840e1b23420d0824c5ea6d748f2dfd28c2d543ce21224e10e646f84300f4ad810275bd7e1815d76954dccf278ead4d5798186cb0f4b9c3db006c319227930e7509fec4be9d5d0c6796340c0e7ba5271ba911638bea824fd856793d781be4782de6b2bce6dee6441e3d1c5cf416f16de186ddf31fc99ed00fc03b5372c44d8739eb36f1cca278dce9c9bf3a6ff0da289b9ab6b4ff68f713a55d6ed501e27ef51c7c7b05154da442d810609b0971d9dad426267091c12317736ed60c9b2021ee590bb2633236868ccda982edb9b15b5ba232820659b2e768bbd17a112e3ab109711dc07e361281626bc90d8b5a3e2aeb53aa13e161972ed3915333ea6e77a754138180cfc1e309057af0c9acb1810eae37743a5adfd587b7313b633d32cc772ace14c84e43abb4b7a7302b035dd4a3d69dc234803e5aa9654273ebe341c5ccb0a0 (by decide +kernel) <|
  add 855 0x228f2d5ecb6e4a116d4c8873ecefa79d64ec3cf931d7c37205849a6ee1ab675a613eb1ca90aaa673e483b190faf554112a7f97ccdeac8adfc96ba89782de0e36cf54c881d065fbb7f43b58a5618eac6665d1f1762b486062e01131f8a556cbd2d4e46fa98fb88418718f966410c3473a3845a595f476ab5d8a8ef952c64b51aaec2015ab5d6c305ebe0da8dba6f59c415691e15eea2385bb7f85efde9453b7355e7f6dca5450bd3ae1f5007a345cbde6aa0d1d5b007efc4b50fa6bdfd63d4a3233a80f401658b3cc5f6abd3a0cee13756765ed8be8a3f0a29d5fc5836a017877bd25bd2f7557cb16bd8eb9114b5789748efb080a78a269982e3af597d5502b85505241f78cd09d370290b9a4ad6111221068a4f52814ddd10cbb42c2c8f78b2bac4eb9439a1292b2638a52be8238e199d73f294069a0423fa427f532531f642ef39db004492d5c4ca5a7e3f7d72969663e287019cda21a027957d52ef1e1c8951d09b0f0d067e723c2399f12ae290c8e5d47f0c1a8ecbe60d6e26b7744535ae880c41bf7988cf194e90f0499afdab3edaab088e43b1dbeb7317054d301c9d9eb808ecedec8bb4266891418ca8363e0f9d375a8f77e1f15e0276d3c2ccd90f713c9f054bf375dd69b193ff4247fc7751c24bc268698ed23023be5206091825870d830c1209dae019720eb2632d135ad1fc0cef806db2b50e23a015d351d73d12f1c4ea883a0598f956459469f6a23f8e8a948965a1e566127d65375de031d3478a93c2b05301adceff33b055c788c819beaa2e6fefdc328c5298ed7320b6ab1c1f472c8f65fb9216d79777a840922605282d8e108b1432583980875999b1c6e6d7c0a4bfee96ba9d0f6c423208ea78ee1c3f5f933425eecdd5c788c519ad39abd8381bcf23f6dcfd1fd3dd6a700b883b61f1db48d1acaf478a0567146ce3adbac67092916d22126dec6898ec39f0f19c286ff3259571dd73a148d4b8ee8039052adac61904d00aef7e5a44f479f4800edcc312c7878541da6a2d1fa9cb1438880307366d10bcc852165a693a0abe1d78c004cd0237099574157d0c3b4b994833b62c600c223273af795baa73ce0cc93780bc84aaad3a697f2ff9b310f82f39cf33c677feb4e8139b972640ed4f69fdcd8d4c88164044812fa8dbaadd829561cafbd8ff04ea54e6b42ccde2579c379f4889f8af4de47952eeb3740a82174f1e2ed2a2d45f215cadaeb539a6158ed50d8697c47484292d70cd3520f4c66e3d994979eee10a45428df98d97c64d4284856c873e68213276efd4ddbda1a40df79ee495810c1bf2701405291b175663bfb03b8b8b605a87f1e6edd60e95c2aa5036d6900c6fe855f87f1f5727f8c0f56b978697f3b4df746dc6ae53e3954de7af3dde03133b8811848668ea3048883cff68df7ef40fe262e065c064d1a9b1deff969f6d7abf9ebc0f9c8e08a654a69802dcb6beb9396791d16b8a5a7d5b6f372bdb07344f2a6b0f96b9ec4b7e1d45237b13dc89b7356e7df0c1e803c3ad430157d675123d4d7f3772e649164e0fed28c4d24f86da0335b3bddb5aee64f50abae76df25736d7be4c68a6646ef89ca7cb718986da04c42ad (by decide +kernel) <|
  add 856 0x25766d00d23fff694dae1c56dbcb75a2e1a561d50ce10f18d875e4c69e800e46a9b6833eec539bb7799ece8db02cd536bbbea508bdfb0c8105eeae9f0ee752d5edec4bfe9bc0064b26d3e5b71f486cf01cc2ece1e14cbff45ff342633894ffb8c9955984c2d13a473b80ec8429e5cff8e1d9eaf7775a61715f80cc1200bba4934091f6c83804b780545e3b3d44948b033865420f13d0dc87dc61b0da7678649bbe9f0b3522e528a4c544148ae9ae755b3a04fb3e097c8575d891714862b1edc622258d5b893d1ec29b7e1b848f5c6b9aa00d9f61df29a0f11de5047a78b48bf19f6a6e5979bd6fea0df9337c2e4792560cf414175ab5460c350bff40efdb88edb62e67300e9bc37adfeb790b213a2886d47c027d7d932992594c074515525190e7e584c354804bc9a60edd3a8dd83544d47df6052fc596b476896ef56ab75f589fce9ff8205eb34d4d441e420bbd425266e5dc31891665c2c92bc02af49de67c173685e065e823f524f3f84a3f74e6011e1eafe9cf928b2bd96ac3e3af9cdaca8cbd29c09d8dcf2f7a826533dd96b8f4ed7b1d3b2c9afc3d6535061686b140375bb763bfcbe7b6d65066f9efed5774a2a710e91e9d958af70108bf1ad3eda85b1b87ee9791a1bac80fd06897edb3cab7b5957f5138074befb99803859882264258adcbc541636843c72e87df79df0c32fe4de544d107540e19612e546b6811db9a7ddc61928e30e0e35cea75825380e44222610bacce392958be8d19266d27f7c5e6c2e451d725089696553c7e085a9cc19a9aa218728768360c58b817a9c705f2187902fc77c54033fa030702a8b4ef0b149f9ef1081b48da31843b38c3c9c61106b8d1c26d143d373fb230b0b4073bfac8cc51998b472745a73325a92d6e6e78dffdba8e99ddf344c6783847ca690cad1238599fd41f2926b3b48188e06b74c78779cfa631dc94e8fbd1ecf85e17ee284d0b22b375e2579dffc6eecdb263d6d1e77db839a108cc551b83d84ef8f12735893c6a59618b36fada6d1a5002b9f9c0542a74c30c71cdd87336cbd490b4d12c31064a49eb289a626be635372633b1bc1b7fb2fe110da1b738701bd8c3a7fe75083d9ccd5bdc3c88cad7c1ab3ceb72853909f36ec4f85a7bac68087f0b4eba3b4b388108995cf5fd1125260938f7dc8605ae9459aec221131c99366d29b29b6f36e189d858f6a1fa867cd41e4725a259bb82652e9c58a9933409a8ee08ce5198fcf48f4b27904f28a55383feae31ba7219f7610e40a2303cb820d0f27d0af2f59cb3710327aa72890fb5f3941de8c473648d09ea9861fb3bb5121dcf685007674bd44f92453e0397b00dec52f902842c3e9a67027c6f84db5827fa24c48ba820808134ff4feb72b92e312489547ad64976ac1cc28714ecd6e8a1fea25cbf335b1d1b2045cfd7b4c41446e05954b0a0b56788e33a25d4e50f8b1ce9a7b0f78a4e20952078f67065373f1d867a1aa50939a2905bceb23a1394495691a4b10a740904821dd3f1e38c80bdb6724d663745d21eb7bcedf37d33fc0f4b0b773ded2be3724757dd93f1999d763889f6d490cbc9b0940030f661c309a32a5053194d4cc7f513a288c (by decide +kernel) <|
  add 863 0x1b3839cfd51ba1f8fd7ddf1dd10c35ab5d29f650fddfafb1a0d6eeb0fd648c09f59df02548712fa26179061dc52defbadda3e8cdc368a74b43640b873594804b410c590febc3c48e8e84d22498534446d5dbf7bd5853f08741e82c8f4061e9de47245377603446177c2b9efbaa21dc79fd88f28b11b12e213ae5ae499b7fc78380dcbf03704f00b7a2f4c67c8023962f407b0f4fdfe634d8676480cc323fdd16473e9d605a9c8f55c7ecd969aafa0d17c95e43e8aa944da8bcc05d0e928a6682c923b2d5b0ceada452fbbdd47be9a2ef0411488ceb4b1e087c54af8eb72d4a1f185ceb8cd7a14d31e036adb56a3c4fcbaa07c38eb1cbc2d2c9f1efdceaeb4f8a803c12c55f7b277451d13bb16e71da3a332a7a98a32983a184b65934f60bd28024970905b9bb401e58cade5211d15d4c4f165a5a06e60750c5ceb7acccf03a9dd9696d7fb362ef94d9755a323bc3bcee66fe80cf2108421337f47fd8b32bd7105b969d66734fa827971f4ae431cc78be3507fee4db71634148f7df621422ebfdd6882ccad56adc9d3a689f00235cc0b29c398cf7448a59c8e06855b917cc825c1b43b45823e48c33fb32278ea5449d8c1d7c7574a23b4c25528b8544a09bd7670e152822886a246a2990f8b8444adf49cb0eccfe507ca837426811b0faf73ee355b905b2db16731f2e83602e7dac618136791c7b3ecf0d9eb3264137e5d83d3e99dc0cc0b16ef0158398c4ddc1f339c81f5df4a6f2b8518515a25f95c0218a09ae39abcac8580ef3302c52790c97fb65f590f4326040dcbbafb83c04b1513091abacb6d694108c01ee20ca34a674ea5345198d7165d4b557c560f31a8d53bbd50bf98da3d9325388d18607244d45710437fa183f7b4ae1be124ee5e53298b8cc80988b6a785c246770284d7e3ad2ffe6151fd57087af1c8ca1b842faf071657f914fb161f4faf3819cde8cd58144bc89fcb3e98bcddef99da3a1d5185de8253eddd174e1520b463824c1b38a43fa6be208bd8910a7e65dbeb7143f84ac27db5e2fb5b510a70758006aaddcee965cd4efbde8d800da3f937ab34f9b16f17ec53a912867d3b2a3f6b6c295dba051ef08cdd7c715ffd621d782055908ad04c1e5db4803cffcbb9c46ff3a72f37abfe868bf3289b7068873106256beb33f402f009a7f1ba19e04891bc6fd809f77ff20a4e766afe50512a9d0a2d705c95c050284c9ccc9c05f045159808211c845b839b5c4691aaab0faf6bc970f2e227abac68ba4ba98e9e30b8ee075c25e144cd502730da1cbb518feabdf590c8999033edbfba80f7f44542c7277768c7c95f2fc07742b19790545087c37ef9c58f2806366b5f968593348f5468c7fba4578c1d428d4bf1c571276a70e531a281330afa6d68a32e425a7b34db2d5f928f4b6d788237379341b78b2eb9637f22575cd08ba06a0fb2fdcf9aee2db34fc117dfc2b93af380f9a92b2498d7937450a48a775799db0df1b0d27f790eeaf155d0d83a6f40f321c89bc69f8a15c854699910c84f18dc90b1b44ed32cea101205530999e71ec5bb2d63dd088ced24413f79405227ed3ba2736c9a897e67f4161b2a9eb9f89fd29a74baa91b174876e2cb46b8300185eacac9 (by decide +kernel) <|
  add 908 0x26d93a7685a0226e66e77c256f6a910b6fa9ea586cff445c4953c1d30330a23d6907df9ceaaae8f1c30ab6f9334eb597bd81b8f0dfb79a0766484d2765260290549df1403cb5715ae78bc4026bf8a69ea139ffea7904e0627b3def3a577dc23b15b5a7e67b6b4374d5db8b9f1d780dd82b1472eee49fdd8415e0d05eb1b2ab027113e6690dab56164f41836c54e5031f2c2dc56aa78b60cf6b3fdbc7afe142de639e04d844ef7507867d9a6a2875bda61cbc5a177ba9601d595c067aa4275bf1bb935657764364abcda5f08361eeff6f901d67c250c965c7971e4c6c7f435723965db0856d393da03376efc02b4ad9e86115448b265e5b79948dd6d51c88964b55fb28e38f253d44d0f06b390308abf881069d040684f19a29396b476ea6a8aa53d7c8976df455b1247f564f2c55e274e5594623afff6706590659a806c112d7fb66e12ff4de37edc023e9be01e99fbaf59a2df3794c43940680c6e0b2a2cd28922f7f5f8fba5953ea5e958157287e5b21959d061650a6d6ad53b31c58a1f63a2c2b2d640206c4d321a119a7ffafb66c53b6277a79afab25dfe71800401a2e758503b76d4581fa5e3b66e375bd15ebe990d57755bd222bd4d88ad94dc60b6021357e65e854c09328bbb15702b2f98fecabe5f6eb2b67e1c1e5df5ed95eccc3a8dd9ac92da6a610db3e7abea434fb49351faa0274bc479915043d9c82ebc10cdfa3f9904b0388cdbae641a26308b74d549842145e1c81f78e1404ff9c72836e8dc6e9723eca31f2f386d82ea5573982886386be918947e5779e6bb9e56d0301988166ff8c7369832b990516840d4c8f2e3b6022c729fffe6a23dba1dbf1965c34e6e731574e17db443d9fec51dd526e73736cdf71565bc5323fb46716a7331f38c8a4b41d34b1b81b25cd7f889d1a39f23c5ec3af547d75ee9aea4d63be940af7d701bc92ee2952c768410b2fe3d4ca626dc70912771d0d7dbe6ae43ad0141e8a6e2cb7b4a7bc44ff9e9a8c473da6cb0224f4d1c2d0af658d7ea26b7996caa82e9ed6c6542699a96ff05062d454df68ea1fa0882563356aae6953f7ef8c6c210df12f4d34d403346e57c28359c8ba156d6c3cc761e7d20da8acaf87f1030f571e384e9332370861503374fde1cbc3c07344c118d4cb45a4695b6cabd0e263d49c4055889e38ddc37903e561f4c4b824645cdc0470d606d2c3bf6269ccfd3781bfe52d373a7d1104fba9d435883d23183daae2c53dc89846d3f8f705442899a1b43e7b81691510556d2edebbe2a9a5a4511ca1cfcb8a488b884c2697e4a75b36e1a0b0984d8231903ce5e1e8ab467f432607a6e1c65f70f3f675caa2951ce00197c4db458d7d82114136dca7c474b9fa4d13377c8353004779ace817a1e2e45763c319e5673e747e35a8228f1d1fa6350f2253301645b6de535e865ed341fb1ad5cd18bac9b55301baaf0a693a3d806022a62341b412e0cb88816cdb2f6ba54df270862bf9af09a6f99729ea28e2efd3b1ce0b1cc7f601842d63890eb6590e6d3933de088f65acc8f8a91b79034bfc4232df4435f69efd87f34707735d2cd4540b43f29f78045cb4fe9be05d9aebf36bb97bab1f1b8c96299d9edcd5945a6b235f7bc3ed78b9cc9ed5a53119e6644c3c94f2839724c705f794778192f33f4dea5a5cffe5a8b99790fe49d2518c9c9c6edad3dfcc9370028322e55963e8b9a724ed7a31143b3 (by decide +kernel) <|
  add 909 0x36496f7a4eaa69bb865709ecd2fcd342b81975d48aa944ed0b0e1c8661aae7ed7d0c61706518cc15a85936f7c3046cfb707c414feb91ae19213a0f8751564b187028df5fdc78a5df449bfb1b2df31a1262584d3a4d54a69f1ef19033e46411a9d8980eda6ce4e7042e6cecc4e7b373cd1ca2c2e73eac83ae3d13375b654d747678c28c6c0e9fd28db0cbad90d1e266b30fcc882544d8dceb7da033c0ca9ce26e05bed3c93f51086fb5f8fb48d83ddeeaa604fc882827d2ab1000e1dc82cd0097f5dd445c3dd957def77a5f8c2771c21abaa35816c77298605bd595b572d5ce98b4c639a82015cb27e821a9229db69f43cf0968aa387a85c4b317a575db971864c5f9f72192ed710b42bc1649bc7ea6b6d1805a748a124a69fdcf46f1ad56a8c8af2cee71ed73aea01445e2995582da5ffd1e71a89c8c7340c0ad5e875de0a3b44e2991afef75320d6194ef52291aeacabb1a8fb262ab3f5a6b9e36b08f8f87732466ae2549f60c013e9ce8c955dd2a4857f00e09392a8acf4bcee42bf843d50a88d8cd6c74bc00c545d110743cda254a0e2318f16e9e0080bb86bb67510fc2ca5805add26a331ab5acc7b60db1de4b9e71d01f2b8f69f570d37e90ecd5e6dd9f2f2ee46091351f3ef98df4c23b43c016925f9db213932c1ef89ac2ee334fff3716077eaf21900de11813aab1731065938fc05db0606cc5c0c07a882df6842d53b3f0901af4841ac2fca09d1b4e624197cc4192d054384c71b50994a024ffe6ad1284b2cbd77125be926dd834fc2eb4adb92c9dbb143dee695a4a89f9e4d2f6cfc2d41c9d6625e82a113901539ee6302539b46409d3ec1ed34ce9283eb885b91fab1eb4fc5d74982625a14eb8aa13614e0b1977e9cca55a5cba1775d73efc73263c10141d8b828f14022470ad0e8d08e976d3006f724c6c6aaffab14f90de414fea019212f267aeb83725771f6f7aaac197531c965424940edb19f8de88090cefcd4345bf046a2190889cb5fc3ba32116ebd4d71e076d450a24c51d26d8a6954613fd3f25b69085245c21f7978faff9d9e9e55dfff4943dde3391e180c12a0f10c931c58ed22ac16deac50390c01fb7d2c24425ea00d941c2b90f89c0097a9b17e90172971ed3ad8dd67777c16fc669ddebae0112e9a9d8128f9e24856bab52d5bd35ee743ee8ddacc2aa98835bb2d3900b2accf4c266262278e976c4fe471ed6b56a6916bbda999b4957c6e88c6234748764fe0c76a238111e67424627df8d74c6cdde0941bb7e81d967465b05895e5ef74349783d6dbb5991ade1dff924b0de7972fec920ed018f1b02da514f6ce3c906919ca49c5106a3b46557ebd716993a322d280b08edf661ebe6918899158972fbdcf2b062b55414632605897e0b9b5745d3d2e46a3bfe0a1db604421049154d98aef227254159e10d5497d4f2eca2ea7f2b7b12da2db4302c5281c7290894e4796ec83c3da38d62463898fb49b4e7153d1f5d5c74775b707376469f859752cc391430cc6aafebef3b79ebf1da0a910ed8ad786c7f49ba4d681a403e9c7dbf5cc1ea512ccdb73aeeef032120e24b0afcf7e770b4263ec70ebefcfeb910d7f97281724bc4ed627d90dfc2e1d73e1587890a9461dbc61bde7eaefe1c6c6cca91221613d4597d90f38d16b09c123c97d60269f79db6ca7261e00c31b0cae728282212aab2555042b91d072890919239a18db3ebee949ce9 (by decide +kernel) <|
  add 910 0x3e90fc5a6ad8ae607b8ba74ba3c00f61ee026133dea93a9014586dab7b80158e597dc0188faa3659148228feeca4fd3b310b6ee2264dd185dd45f5a301fa0888d1ada6569a18cbae68c42e2194f0d6e42b92c32bd0debf15c7facc8d16a22e714e84f4c49e9c4ab937b25805b2398d0d8932e9a564158a19a9f001b82ed2f70663eb51e017026aa3a0f40d754e6aa833fd553bc8305d7835549f1d31ae3b4c5c06defd8b05ca7bce4d07c8ac113211dee43dcc500b3f55950311dec02fbcae18839b2dea475426a229220061bd535880da82ed52c25b2a28704ed19b27f4cb077675667ca3902e942cedea22a673d66b90ce2788ce42ccdc9e1e7a474345e4dd1d9225ab2d6a4bb68a34ecdf040f87338fd17dd92091f47ce61fab34bbafcc1830d3c96c3337718c44f1a08cc78a676d77ec79dd061f54df312e94ee84ba0cacb36ff7da2d6fb23b16364dc0adea141f72807b0633057a1152260bef752f47a1437eceb2f34c6fbe6406becbd08467f9de762cd706e42b0f22e81f120951f9b5713e7840c9d7edf1f37b7db26141b5f9de1cce5b7743c7c78717542c7bf08ec40e266e9c10208b9081c67e36904285f5bc22f6e37caeeb417a7a2b6fb3e7d2e440734a9293ba194f52b03e13d841e97f21d31e217c723dec80dd7887582e83bd5edc9512f1355423952dce654310e92351dfff8dbce955966684350aa17888e8bc68ecc69962af3774cb692d3b2221c3e8f5db3b442d1c8be486d2385115a45b8e1fe0328839607ec17453495600839293ff630e0fd06a4a7453611873aabc8b6fcf11296deb8373b3050b8411bc1d4791d08c950c8903b23a337156816c1d3222b15b82207b7e430f09b26102025a3feaed02273ade419c9441b07937988e104f7902afeeb5476f2fffb92884e55da973cfbd4eed1e35664e08fec719dcbecd7190c279e8e416e828b7a97b8158b92690ad70fd184fd4383168de02353b5d4c3686ce1f36307f804a94c3bb61bb35e5c1d93a4532cdee606a2f8d450be708a2487bfa3903f20eeb146e6bf214e7517cc66fb5ba4e8f522644f86a82e85120c742f1d708b18b7b17e954aa13b4915a39e78934a3451db5f168f7c3750589a789a82d1696eadcafdf809e58ea149f14dcb278d9eb715b91f751e3911e40606c3246b1d931b4a48c6b8346521311c0dc216a09275a2561f31de4dd7f5dd9db6bece1360d86563631269d9a1e98c4ed2f2214785705185f01cb1ce60385d296e9efda3f519d46e0edd09f7e3a105c7762f80030eb80915c4242e783fa66a8a7a4dad628114f765ced548121f35040fe870b24f4c630df0a3501ff4aec8239c3e0f09cd379fb277ed9624be53bd529ceb7e40e226c89503a9bc1119f617b934982e615f2e53077cf1c4388258be101fa53ee39641a4a006f1920fd8729ccbb6fec21978efafdf8077a91803865c9c0839e466ca72549a4fe46a444557f8a9c9cae40c77b7a8c4473ebac4ad3aa612a5515554faa4d362383186e8a0afa0770ef32f07adb7b8914f53d1aed1ee657f5abb67ccd2870f5ea116a6ea6c68e7a05ea5be9b56f5c86c5e7d5f9d9c515c567d93bc44a53edbb5640ab823af74f39583d8ef1c6c128ce8b55791b5714646767691218a0a52e4ef24594403088e8152fe4ad485754120a77ca1f88e12020d988e44c0a0a511dc577bbcd1ca3067859ef875fac1ec861391284b71 (by decide +kernel) <|
  add 917 0x45af1e7a21f5ff276b8b361724c0a16456c36c583b425be51f9e1d51f9f9bfc019d2f8874ebe07f88a559fd03c9f2d48ebe1ab21f122371f47e247917263584ee46ab4f71743ef9c9ca7c706a5ec0a5a914566f623a69ae391ee2c6920a6f4f9275265c8d238d3a1106475b3a0d932994c20dbfc8cb3a5f035826657439e38edbc4c5f13859615b44fa37a26d2cd2e1620168d8e67940691301d0025bc0b71fa8c6a38955aaa28055d516a9055cdb2bfc1a819e71c883bd878c8a2cd1a6760811a1513307b55657bb3acfeb241d8d6c5b667600e2b8fcccb5a2ff05adb838c757ebb4b599007f405501ed459a0a7a558656bffbac5a5f82de2d309c1d36793122a3f187202051659a6f6ceff2f23f2a3a7efa0b0759fa92e8d10523fb5880ccae650f89801c1024afa59e39e414ffd775c4298618cc89946f9f900164c7bfc8ba8abeefe65172a141252ec6d3c6799fc79e0acec99c4e3bba9aeae2e3e68afe91866442794d330e80f5b8cea948073ed2d4c5855791a5cd0286200886281e43d922edece4e8c82bd29f78152aa48e5f44c44a84870a7f5e1a8a2b4e9b07ac40c369b2b559f02a699ecd8521776ce00ce2c3b7be5920ca24699a9a75985bae9c1e37145099ab03699a6da5b21bb126954c7c989c1478ac304d1d75133354486b787fcc71c8815c50d91dcaf021e84b43157f80569b12caad1bafda055f3e012c7be1408f52c0022087feda558c491fc5ee981b7e63163fef2b2db881046c157e29481ee6892f47d0d51353f8001c27548b211e26a665f8e797019058034be82c8d37e1cbd43a1c2f8e4ab1f280d57ffd20c3a923f027b6b55e6908d74b1741bdd067a540bc8b89f2380ded921bf86662d089e2a275f2d9efc376cf726f0a3f52fcc273f7231b3d658d7b2bb57cf194ea02c46d1c9c97346d89e7a315f3f3c0d7516afdf5ca4beb6df863cf4761d0724a9b61e035ee5608aebd95101ed1a02a985369ad1a6a30d2179adf5a003b693a86c3bbd6dedb482250375fce5db04a6a4d7c4ce80846307fedf5d4ce6d8653aba0245d630323620349f30e29419cd5edf41660a55ac7f61c672b5c3b0c00f692680c2c8b1cb49c0e9c03da60bca050ab0e346d412fc24113101caf391e003e09769e297db4f253acbac3da9e3ab7f59bdbaa76987a35621d0e8673cd8562a58411c5498fb5fcb6352a84c33ba4e2f1a3b651759c35afdf3c8a2dac55ace5789b1fb86f9ef20dbc161e747efe624130a2c2f830f8a59523be30366271c948adcb54074198bd9888ac10a6b063258bab6beb3e74c78e25f4b746875909f9daa51e9512e49baf8d748d24175235b70f1feacfd78addaefe82b0872f31a49a039789c1d814b76624506036c8b6c955f0146bc581a8d7699aee1c9013ae4888d2dda9a4c8291136373cac3ba2937e1dc8581a3e05430d53d76b5ed04b79133f3eda6cff57457070d040f11cb4a42b17efebaadc49a266382ab60c62ec4d9b6ebe608ddab6b14632c69ea85f67cfbec746f187835617fc51e57c7d1c14450a6566a1a78a2ca868a02e6e4d9482cb2e391fc888990d6662f3e4c2cc6f67c4566af8c50a19e05e42de90d4eb6165166baad055a8d462a0844749d46ed21cdc755989097541fab4f266ee94fca30b24a51f5ac7622eb70f9778f67bc88498b60e768fdd7e02c1f834eed5b93ea825055c2797b6101ea98b172c1fa85265ceecb9042edd1d2ebbc655 (by decide +kernel) <|
  add 962 0x597fb0686b3bdfd302bf7e6d582890935de7700a8741240bdd86bc59b7a1b748f6c28df86cdcee81bdb07adf02dd3d1d6d0732a69b99a72b949d00a49d1158f29edb6a0a1113ed7eb3ecfd4b6fbb86732101de06d6b60f43709cadcdd6493d73da6e6782b3a1ac2181a66cdaa7ee3fcc2c9eda754caf7375ece497fd734bc6f04081c2f73405f4d425e4db16d50a8ff826118678d322d2ef4bc4e9de2894ba4af0860b9afd7e65605c29044519ad6a7650c76294933a3b3f8ef0d28b332cde3ec1c3962d73c940e95511f5edafb4695771e0fdb56b0f1f21b60f7c93b94b396a62dfaf5b62d9262c58ca16da07ab800fe2f364f6b4411c647bf2afa46f824dc9ba789a157856e555cc44c2595403db0552dee507b3a2b53f80bdc09d9b8ca168ac58ea16814c21f102591523b27b96de48102ea4712577c1beb1ecec1ba8967a1229337b9d39c325cc303516500bae04793a856bd096c4a26e1167ea6c00b2108fb16329150ffe78fd63141702379b3602ebb966c552b4aaab40d39eca278ef43cc36bb63cdf4844811c66b2c003d0ad2a1744e0544dbd94ff8c2366f27b7e923ffe4f5663c107adc5a2c6aa3518568b5517f09b12942aa840887ff2e0b692db7a019536442fef8e2a486861946a85fb71a5c371389d5ddeebe15f20b428138bb7647e872e7b7f7321a0f5e363c72a3b765eb65243628b58fa4e2cdbe0c12657d7421211f76b15939ec7954687620ab140d6a0d285b4f2828e7d31f9d7423cc361c7912e1cbd08977255058f9c4ebfd348fe1b527e1579a8fc49a650be52b343324a77cab14d3efcf23725e66f01954216ea22a6ccc708d56eb9a263fd0b6f2417b54abba6d8bee0da9fb91905e87d791a640fc3915239476d3ed1bf7f52b1f323d020486cb9b6eba5a88a5064f969c174956b66857360c96df75597a9c1cb08adf174b705a35dff2380da8c2e0a10aefa1bfb77bc9b2cc28585cd6cde9aa4badb4e8987150baa35ae80fd04601975b729d04222433bd628b2e1a6efd74d3dbc8b033eb56ad55d55161d9192b03262e35de868d47d661c297d331b4c669bc7148154ae2b011f6ee01d9a8b07d7c60cf4ee62a5621ead1fe9da279fd33925b63deec501ef28f520fc4ed279c0b7b6e3298606317d9a10cf59206f1e60e00ec588f626e27c7547bf6fc8451c6c4166fc28b9135a68e6b95d2cfef53ee3b9dee9dd629cbbcde4fcb77f9b48e497766c634a6cab9a160086a1fba3fea294ec941916827359f09a29b4a506a4041e3ffc65e5a06353a0e580111a10b360288b60611866f596a57f0ad80041ee8a509c278e93e3d4b068ab8b4e0654deb5e00323919fabbf311f33041932077dc88dfcbfa7211fbb1aa801351120d4800146fdd12aed78fc8576f7d9413bed41e359eb98ccaf24c770d52dfa91073c740921c3393ac68d35decb658b867954185ea440aad04e1536b5645d6f19557eeac89b9fad87c168b07ab7b4b685fdd9a13300a06ce4b3f40863b4fb1c51a81ebfc52e8a63a18a0c72226851971cce8f00439176ab8da153c7b9ccdbd027cdd5d999f2d69a53888726ce0799e6e5aeac60ae5a17403fb848bd94c4713df858638884fd843de670db0b863d934797425749846bfa83e4b5448c7dd305b0cb7f22e21da156795f3167434cec98f163e35ad9b3f01f310652b112b8ff2d8d0d06e8c64d2ca3e3fed9eaeeb4d20db86afdd1f0a39f0f9e7846dcc7249c7f24f7c3e99063de2ca6f0b7c4819eaca23f6cb21b22b33b39b71952f9541b645a6331d1c8aafeee33e07c9903961001bf8a8c17b568922b82e8c40d1866f32d1fa3e5 (by decide +kernel) <|
  add 963 0x84829b74a0fe229927fa8bbace25705cda3e1248d05d059bc394eade4c75e0092329c0f31ce599f0c013aa038ec755d807a7a10f9390b9f690a34455f5960ce466be31ff76f65f71df06e74c91a9d2ad204a4949b7d5689c8c4bfbd751428a2fd9d0c71d4a911fa26c0c15e29a76844efa49e7597cffa1300e34e34adc5edc8e69467325a047458879064efd63d78ace2f41c2c6eb595b4780645772325ccfda3626b8f924c87489b423522cdaa9cbc14230a0e32478074db380abcfd2bb18469c8214f8598b186c3dfd02fb38fdd83614e073e213b26048d04128d80079a8c0f83e3d7854f0ab8c1bf4c3cf8207788ce53b49b5f124aff6d3be9be66e0886cedab96a5e1377dd6ace8341191d622d3e5bca361ce8df08c487d39909c33f56c6a57595859e04ca2feb19bc187f53e1abfddcdbc93572885c2b302314e8eab6a65d98fbbc9e33fd9fc3c2c4c74d784eec02620121b631dc24f23c756c6c0b0663a7190dbe4232602b58cb217e32ec1d6fa32012d4cd96917cb6be7d74c394f77cd1e83a8c7a8373a5c4715e21252d126c0790a1cac0f0b8bf537e7df2c00556219b2a2f7cf64948436c6169bd3b50f56a3e4342892df689ae5a39aad405a300717dcbf656b110dad42418f97dba27d6c1ae842d4ae20637ffb9383ebdc406d02a9b92325b759b164b7eaca74738dd1ec880057c1026c526d783e7a213392fb7b78026142e4204c1c06c032db801799d082c9bed7331a54138641bca57a60ab14854f59cdbac54b3de487a9fa9b8e23f5a81d10bae11c977b0ac3da506d89a817eedafb3774a82323eb61242520a9180d4a58d00db40fdb658f0c3c8644c0736ebccf6234fb948cf7d507373271ad1e23adf9994170656fc0e6d7ee59208bbe4b5ee87f42d130de46af8f6eac39f741bb0243e20d1f670ae6f54e480c89c14d68ba7a4e0b6eb569a9bb6854214093a8828e571bce18a22fa07924132b6dd6dc44c0235c9859114f32a289991d11bd74621aab70d18ab042ba054b19c353eae5df53f2a85a2bebe313a9f05d42b13433e20889117c06904d2a9834fc27ba0cd1bb01514f7c0a476806729f55ecfc096526777cbefa75bb1d328903e10b197623c78f33419744492191bfd69de5d5bdc5863b4291b90c2e9a238c801a40f5c033cd0f6c5866481a29b361513efa455eba5d2ea7fd979a7cfe382ca181812108fb768825bf1ad03ac7da2bb0b0b078126fff0ed6473ad3e84f42e1062ad48766df87ba551bf1a991e27cbbbc169c2aafcbc2e6fd3b184fbd87ccda00d7ac749ff996e9f98bf4a2dd0b3539f422fc7bc7758e49e658eb6494baea10dd438ccd224161505d1254267ce9503cfdb7c9ebe6d05780e5e113c78354560be4a30e4c418bf70712de207d82ce67cc0947449fd683de65e8bdba7aafd3ede27681fd39f8036caede569446beb510fd4d58810308ec64b443dc73860e263a9d4cb4eec90b08ad95e0db95085767711d16ad42a1fdafab4f470e8d9edf32c01f7047c1bce0902b7aa4a111e29000f45196af3d887b836a3dec1c4997cc3f2451b63776d343c7d083a0bee3e77df7b21a4246d1db61544caa7d2eb6929939cb9ff21bd6e2ebc42617dc959c98c654c34a4e4dc40246e6cdd4069cd305a016ee688f66fe5200141b0eecc3f00d5cd6cb9e0774ab65f683b304efb58607d68a4fc698216aac8b003adff82b18598fce82c0f756ef9a0d359205b24ffc128571548c3de3569c097a80a72bcb29ac2b637c4a4b2b057c542e727c9168514c7eb342dca067cd63ab6196035fad23e15d5e5759515121ebebbb999cdb9298defea9f4d9 (by decide +kernel) <|
  add 964 0xa1cc1bd920dbabd7b77c18986a056f58abcecdc7b7f3972af1be9559beba477baa2ab358e90ecbeed06406966bdef96453bf8def73e70c1cb6db55be4da95e69e879c03eaa92de8335416ea8f143bce0c936e9cd2a322efd3806983e12d59f9620ca3d69a57071c1f85f0478bca092fa1b8c654b0191bed451db24fa8f3692c73c0ff95bed6deddbc079785b849e8ac99483732edac8e06db602b9ce9f6950a87b3b015499da1409b3e6eb8dc534448e4978488d7ffa34a452ca4cd135fe8996b29a81bb5fcd3c70bbb81eabee9be4310aa2e6cc455f7da4eaa19294fe092e636a712e674c5ace40f29bb79e92344e74945bbee8859a0ae14e190f3428feab5f6c28989414af47c95923d6da77156ef82f556c2d15b3fb50c09a8fe3e7e3268f82866b7e75e36b315022cb7d7c0ad07d7b6387ab33d2fd8fd3a58692047c61fb71caf1bc794a96537d417dd815ab1430341753cda431c8ecbe75e5add04ac4b75dc0b64c8745b4266f29b757749c0107d9c72a9f82d620ef1e227dbebc15bb5fafef38c407c32e6fcc7eb64d4620930acf288985991bd5220cfdaeeaf0b96c5c0797f3b1ea91434bb639c100bac7a40d378257724b6a3b3e84986f3af10e95a013a313fc9aba4c13d70c8d369c4a752880f376d1fc70df601492a8b3ba5154ce091d82a0f5ebaa18315bb093441dd2bad2185d326d2708ec0065a484af8c599ccb4a330fa14b1d881326b16873990f416d1a3f0027f88232d92d70a14946c10fdbc7ed3a3e9e6202fc48312624acda9964d0964ba659399eef0934ecad2c7179f34cb3407918e824221950cbe409d5a0fd760c3c3db9134d713f9c12d1c4fc17ae6a9319552fdeddb9e144b2d94a5e771005882c0c6cedd80542e57e9f605966beebba964fb3446e1e50ca82e411854a000110c45f2ae0564c5bebc16b841997b78d7319d5c1f96226649b858ba8088cc5c26fa9dba07fff30915046244a0bbe35085e6d9240da5c533a7199575f8c668998ea343022a36f559356d0085dec8e6ea10abfd63ef97abcc5e9070e78718b3ddf96b36914d9821823d26e83e82b07b24f05d04e2e1d721b00e5e0ff83120bbf79bc005210fc9b37f18adf1a299fc23a43a83f76b51a12740566568b2841149b7b36d29892fa63bf54dea88c81fb9f922a70711105075195eff753684a78173cc46f19919b2d9b2dd08960e65fb174071146219b5ccecb7cfdb0bd06933b45c6ef37d08f916625a1cda93aabe02fe089a7a9efc78cff2dd7ffd069d2f58ca766e9d135d187aa6ce38b5303305520d10b6d9354659f2798594f78b50a2bf6618e679907a46cd40b15b0a2b53144c7c3641d057137518fa83236ea53ae886c941b2f65111156cd77013bb04cde76db7703a2339b21557198c8e2c334e1b2dfb5ea6ad8483eb5621c0d24d59a8ebf5796e7ade6e6e496f6f8846afa2043d132823d3be6100c577cc88208f723228d41e0d4260d6df3fe0b27c8c26a4de34035ebd94d7ae46b80af170cc2ad736d6ccf32b289cfe18f639506c90e94fda9ed229148322d1b9e700fb6967afce70361c6c90046ea445702ecd8920e495750dc40ff67e1d863b494431fdfe4d4f56ed30912d073eac968427ad841a376b1c224c079e0db46805588c1d83bc736fe50c9411080aa85065f0792763aafa4d8001fd1c22322079fe51e36af119475ca668bb18096613073895a88c0a4a5fdf5d8c6bba4038e400fc9d4edb09ac5963f72aafac2e300bd749187bb5401e9cfd3601b500ab90c1a8a870410ce8243a0b20928bee034d520c0a90005299ddc1546f1ad1054af76b3c6d97f61dbd5d5 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem block971 {l : List ℕ} (h : Solves l) :
    Solves (971::1017::1018::1025::1079::1133::1187::1241::l) :=
  add 971 0x10d86975377cd5cdf7bec460f3b3d7f74268766dc888a7901856d78a60fe877011248f009837beb224349b4268157f5e764d21df09a606fdcdb8b709764a6c1ce31430af6979fadc539304e8102bedcaf691297a67b4c5ffa88ce38669aec90f7e21e37961e71a78d3672b32fb59c7d3e0aac2c0e7832940311f970a881603bb72906b770b3752152d2443d014acdafc4426fdb15422868d81cb626271eadafd30477592883857b17a1ca49577f4dac91953c50d2acc0ba470f0db907a7e5e520f7ed1d42e6803649f80ca348ed6a03e9107b95fcb6b8be222a151ddde3f23b3e02d41569d00b10550cf62dd24146b8fc426a5ef92447d834137fa85ef19f59af5bf646e84570716858f2ebd139e041c09638657349319f11922c5e87e912ac115be70b98e3992aaaf605483bd04ce05c4dfb5bdabdbe7ffd2de1996f6bfbcd4e205ac843817d788392d02c83e4c93c830b05ac692d3a1b0eebcdb9270e564570ec4a07bfbaca7f6ec65bdeb15193d5fc5b4c907b4d649cce49290949e7f5b247a8015343ecac6f942a40818e33a36e4bf535a2f1b00407f947f352a9b7f99178570d46f855fda3c311779ef4ec9557488e97f49d81de5a13e2a5f8ba250940bcf2bf85b9a41e1a5b59cebe76f0d45a8602807ac721d5d82e90c4c70506c999436026b5443812e16b3fe248d763696fcbec410658f7b082662dce434a4c97864c1db354e8554b2438ff5e711ff2e4c7b061280535334bb123c05e05c06ee675d3b748eb2a9c89e71e2849ed297efdfe0e387d7e9e53cecb2a8b8e2f9b5be59f5f70a64fde3a906bdc2f3a6b1f7405de706d3c5c0241c1f30bcb74b58acff9069bd3be0f61436537441d04e496f7884f822c3dac20dc6d02bd379519c84aeeba622f05b8e15d5b545ae22640799c951b8414b4755c63804bfb30d0fefcb9acbdae0e72d17dc832f3705ed14abc6f11d473094fb89f794dfc2f7ccc5984aed9294784824d95e089995aa5e9fe8dd36793ae6b3b2f1e3dac815695c62cdfa6408f0229a3e28dfc25afc6b71cd942bcb984ecb08e11c1b133c542c7c7870fdab71d9c73a0c8751b09d5e4e225a665dd5dfd95f870108d2be8c12adc3dff787b1157e9150f25eeeb4b99d354279e455c9bc7841b35ebf4b804d6392224b233e820bb809a5e1d1f66fc3864a961bd2505838eeb6e143d5c1b7be58717c60c58c645650dfe848033a60697a8d4ba52d7a554abfa0ed0e2f51ad64a268960a80cc22798830a0661baec788e189ce592ce37176b0653aa307da917e74095bee7fa7d8631de1b60ccdf9efa82d81d2c961057a7be057e277ff75f187ce12da90d80e795136c943280aac40fdca6840b16fb76dd707955e6c2020d7a701017beca49711566d2a00b66b76a726fbb3d578ab0c4be157ec3da2c831ff1844a6e6fb1c1c177e95c8f70be061fdc2ccf2eaa5ffd35b9def11bdd388a822cff727bffeb1eeaed4c0bda9147a5160665515ecc9ebf5d88170fe23e805472d88f662683bc16c0c3dbdb1f3ab06644fbf7a28c14f6f39713bf90164977035f6d35d522abdfb68b273e7444a3ed70945d0665d3a1343fd2fd5025b9942e672b3e2d591f1a225ff17294d7f8bebb0f140a28bfa0fb6be4fb51da210f8a6ebdb7c4a293f095e1c1e9e7d4f9fcd5598a2a6841d4cbbcd998f929e969b65e1d42ac70ebefedc2ad33eda797f99f411ceaab459d7f48d799078def273807fb540c5105f7403cfe4539e417958a9474d6e6d32ebb480ff714eabcd3387ad489051c7c7ba5dfb6b6a58636ebca9143a9ec555460a99df40159212e918ff3c1fea08dd975b54188d95b3fd366648f2eb8dc3763 (by decide +kernel) <|
  add 1017 0x1a3928653841293cdfb454b7e2e428d9f3df9e610bf0e2fbfec6d18f53fd2ed869f9dd186ecf907daf301937201486b07084e96291992dc3fb5b27d3cf93a90055e2af223c3f94b455b76d2e03fbed56656262cedff612052dd37d0bf4bb30f59e25c8e894050692ae1e3dc182051c116a66b2d0bb62dc991f31c5fbccd204976c4734347d42a5feb025d1bf2d84f5ee31173eaeabd8fc1e69362109b28d50bc761f6dbf53a62e83c837925768878bc0370b8f4798a6aacd608f4039ba61cbb1aa4b4795c069355900d8858526d914ebb4a5d000a81a114dfaca6e26fd45809595296e230dbbc1d7fbae0e5aee5d4360774d16a4d7c4eab20187721c85d79ca80a1d79250a4b26c249070ecaed74d739a2b31b9ba5fec4f7d9c269040601bf49477bafd91600be344e4830b9572ea9cc5e90c3d8fee5d91ee88fc53763d4e4ebdc3f11a138798cac36aa888d8fbf0009ba5145fd26af693b147f794cd71ad890f69f7453a7cce017398f3995f39a890419da5f2cce90d57f9e7f74a622db4be6597d0b56472d438d048f17f4c1ffda283cbc7f64ed4147011e1c10cbe733412dea77775a739836b0a9c44cd0f2ba6848dfa400f19c6257a8c669dc163eb2b39240e29ade2a7d92b08abe56ac6c35b5a7871d4c199592aaca6148736e3d91896b46ce09d3652e482a423f643166faa841c57f200c8d789ca7926e45892f227050a3deed596ab27da1c51cf197f107449f831898e15d236c49b0b8118f7b3c5889336c1f7b7f21cce89adeafaaab106ebdbfea427d84e1b4e760d1a0fb9e8514176f07657011b2a6378e8ae6a7d1d547a53c3b1724280524e27ac0c8130c7636de7a6888e60bd44f16bb608a6b619842669e5ce875037dabe5d4865ba2a109315535a78d212ddb3dcc13a220274222525b671dc44fa54b3004fe13bb6465494e9dbe9cdf32fb499750f525e5571467453aefef148976bf76286b92c986063f60a602a086c6416c9746a6989fbe92c8acce8e5a6596d0fccdbf62c730e772ce73ed0fac08d0a0cbcd214009ad4d5fe929f3a080ac53117a5926ad7eeed2e1d14063be88d11ed3e13f172cd4b9428c4b0a1d057061b4a6f9f2b9f181eb5c9677285bc39d00e03b7747955f3a6f75b0a5f439db06b941c7f363440dd2fa923593190ffbd7a55095b0affc47efcfcfefaaa015ec8dc405b9f32e9663017dbb35b48bf8fc13f6f9cd6b7c6e2273c721dcd5695aeaf78ba996ee6b63751200be5705c9d2333d752a8eebf8315ba896589f49be5914c718bca364d6817df6f883ac9cad8f77c1256b9625b2433bbb0d30a7c94ddad61815e24ef7740de04aaaa7946173b7a07fa9b815b386057e421058415651b51d4ef81835f29947e23e8614227cb9cd416e1e6d68f0e15b4fa3604422ec4569b014f3e376337befa4867c8a910d5de03753798c5c2fa0b277d7f29bebcc3da33bb0683435402ab9e785cce6bafd69056de89e70fcebaa3642c94f87dffe907355b694377ce02a9c7c6a6314fd4aa4e471d670252ef1d28e9f0f4aad507f81d5cb3c5270d6fd989372d87d90cf179c052af41af0a9af2e70557a8453e9b9f6a49fda7432143acb6ce1f79f478de440721a1121699d8c387a5928f4cae65f1cd4d391347e401aec489e1c823fdeebc065af6a9428f0da67a415de578d7999194588c15e54e3088871d0b2c799282300e8ce2d24c5e03ef0fa0b12a58f7febd75d0c379655b63868b2d2e1276a631293f88947b5f5e6aff3ec4da992aca48dec983e8df97401e5b89a84baea88c95f55d146023699337b9d0d82fbd83a74ace100f5d2fa5e85c53d252a8ad157ca8f3e9e019301c301d7a99df3c64e9c27befd38db337f2954a39fbfb867e290e3de814217e381b3adf0687b6b5b8b9ea1a3f50871a90e86ec8af82bcbb06afb205fd57a368a535b0f9bd60f3cd3da43 (by decide +kernel) <|
  add 1018 0x21d0c397b1f7d0a58d515b0ef2fd9307f3b42fb37a1173962ecdc765cb3e6c828c1510f933370aba0f1b0bbcc884e5138e95c9550e0420b16568b93c041de24cc3f3b2479a27f282723fa0588ee3e56c83e65c4565bf82f647a52111fc47b9e5c6130579d0c74c97f10aeadd21f0d8729ca439a841963cf0efabe848577e1a01752a58663598e24873b61e3162d724cdfec266f13662b1d97eec877eaf90ee56538ebc9f97b580ded22546b25ca533f096216a615fc7f7b851e7009f6220226bc6a512580e80957b1c26cb2bd49d9b97ece5514c83b3cabead4e2d0aff226f8bc24494c46a7f5b0443c5281b9bbb10a3fbc2ad4c9b17ffaa1f6d6bb903e91b30ecb22bdce4abea8114d3e55f5c13b0a9fb733127036078897712a818800f31fce9b3143568daa39461dbe42e961e97268bff6ea7583e382733431fc6b907c1ff000f5b9aa0f38d05dac8198ae2a775bef0b84c5b35be7f462693d68b10d0697f5d33b29aed90f8ce63f8d5900e6a09cf791c98a02b901de8d8fa8b1284477aec0d307edee8f742bac252977021047e6b4ec4d75664aa6c46e233ccbc9594c1591e1a7b3b1ed1718766f1a83d0068ee93378c623e2e777cf77203b8280f14c38e64892cdae95dc1f80919bbcc87bebe0414a3912f2f47175fa0024b9a9170e0bb41fdb3c32aac2469b64d4c302c21c93cf359b68a34a535f9afe9cb54b6230022fc364037c79f159356d3a5b190e78443c323aabd391b6e1224f653e91aba1c6c4626631848241679baaea8794aaa48b675f65db2cda6fb23bfbe37ef0d92ac617cb8d3b36b68362473e5681e1bf5079d8a68892f5fccce0cc7648aadc1700b3213f0e20353804fd814ca2a81d8f963b6d5839c5904636c976811785951d6f50dd789d22bcdcdbc2b81a4438dbb38274d002a869f7e709b3d2e915f3b42f47c6e4d67ea8b695e661d08a438e063f566d4d3b341da823f3ed7d37658c0dc7a6a537cc23ba5e0c5a7d3137036ebce1fca4409dc81bd6cc14ba5e63bba81282c5385fce5cef46993c69b57a9aa22b1369b6c12777f8b6a6c4786b9485882c540434710afc556ec2494556d333ba08df3eaa5c2eae6643ef07da14bd9451c4c788bd44f3cdd4f35ed21c635f4bef553c8505e4c688b01a2b71ca48d6c946a7e34230cd18df6956ebbf8b980904d78592121634a0212dad18e8435d531e2416e224ecbfbe8fd1461d1c061f14901ae6ba5ddc7fbc6f6cada791507f39493fc51701fac816358415e5bb8313b680d2eab06ebdca01fbe86702beb005c181d3b22e37dd1ced784f86f2600268a0f2640f157a3125400c0261e9007c1fb562fd94fbbb9544acd5d772467b706397d3917d902b00393ad7c2ce9a5878447040ffc89697fa698ed77c9b43d7feee4d3449dfcca777ebf6696020e31c1bbe72582338abeb0d6407f40feba580c297cb15ed5c56dad07f441f45901641314ebcfa99d480ae3d34850e61b11fb1b3442eb8aaef75b16f81e1d7d7d9a1d2b51e9ecf4713d08a45e8a06503f71150055d714cc608b4c0b2595f21da603f6e8867309d44dd67d6d1165c6cc10e87fcd2b3702142acd4802e65f161601a0c998d89017400fc58599dd21ddd51179b30bc414750e15fdb6ff548cc859d2afdbbe39af8003fa3d496651251acda3f0366a990e1f312fa8acaa04d5633b5e194c7165ee591371e0f6d15f8d029308059cf0999c09eede3018a06853e718b9f8a59613e0ec6b8ed7590c40d894a11875e160e5e55839a40b11b2223556e4de6e76e47c44b38198d6fbb2bf4bc08ebb03668b29c6c21991822d31dcaaf594a5d16cf7fcc60c31db178ff304233338d275ef942cbfcf73d2dc94c6d5c5ba08a34f4ac01f718e6992c11a6830e3188ff433f77aaa0a75bd81927f6e89eebade33d3c5cbdc3413164e0469798eabfd4cc4743daf67e2654bcdc4e (by decide +kernel) <|
  add 1025 0x526d5b79c522c9961158edc64e76dfc6c83bdcd1736a535cb937ca742d02c49af3ddc911caf12ca5c4f76a92263ea2b4892e2c3088fb69942b5087662ec7ab499d8df98618e42aab5919171ee9c1beff3e2197b9585b1a206eb9cf39075ad2e1f9c3ba6af2775ae4dd01aa75c8372483cf56e5d7edfed386c56bdb7ba199b3068104806702b20c4ce7a168f2d1fc30a30cf90d61255de6306eb5a021a979bb86efccb4fb71776d3c5d5ad9d1737b4c976372ad6082e05364c46fc59c626720f4aee080b64dfe1eddca06f407f719eb4b075ff6683fbcaf47fc371efab7e86b9c113e96f056e940d267b24a199b043b76af983cb43199152f1d6cefd37bbb66d1b39e42c6d7505a642698c6ca7025650213f4d5454abc63275e3af6568c05e253c364fd3ef1b975c0ed98293a805b09e6b51416ec7bca0d9dc931f6c03fe8da69d9a6b46ebe6665429b4dd1b3517209f42a67514aa1f5ae2d0faa7b97ba0e588f239d16c401118e597f408c9b9930d9a29800292a0f44d753c9a6cdd8e1c13261198b115a9557cbb1c823849049c7cab3c3c2361b6dac8b5275200db8f81a6783f4bd96a104975ab30b15ef99eb9c5f401c54982567b2998d86eec737b74a41f5cc3a7f82f964f03762c13e8f061844dba999a20cfb9e1c7d35271fcb0ee341755e950ac5802806bf384cffc783c6532619f257a1b90279a7dc66deee8190a97ed38e1553fad8c78b56f3c29600a19570793fc6cb572be19739fb20eb202d9c1d0efc932f446056d3e5fa963638dc8534a92f36217d27172982670c261565f2c7dd2625620975a4e748c1271d22dcba5d09c1f6670be741c51a0debc7c09717514534a9d207468bc011bb010856033bc81160126411b025b5c52d068e53b17924107536a7989501852b23a18bcfacee7dca86866d0c61c412b2f35120a2022e02a84a7eaf92edab69d67c7fec4bdb025bfd4df1c6cce8395d9d6acadbe61b8b272bf38da14c6347dc2517179f5f3ecbdbcb5581df6ed74b71a67b6199f025fce37b87590d41909f977094bc011c155b0c07f6950d8838fa550af12fe0edcd383b0cf9e8ab58d081f097ee693e41d9ec514d59ac62176260a4182b5f7eee660dd7e2167a289fe283d6a5937b299e4846566ae91baf22b0c05b75653febd09a89934c9e9b1de61f8e6123683f00863a80d26f20db1112d9d9bf03720eae56c8b5bb7b8d5f31aa73946142d24a26eafad950a12ac3c0c00e641fa00d0c5cece23f883454aa89b1ff832f3b3ff106f07b9ede31e5e8b9c2667a3ad9c95817fa877ccdafaae5d1d48bfc412b01ab16f161a111591f8b84a103714633d4db40b37a735138fadccc8c6e338f4d559993e851fe326c52eead3d30b75211041326bcfc696e854ff437c9fe835e5060c456708770822b6a95c20349a26b8a34034cd76107c5d1413f59d0c9f72558f6ff586570b48edfefbbdae2ce08d54d2f85b792c366c7531bac278340d09f5f1ea214b336c735d44f009a920a061894a2a1eb77aa02f1a46f314e750adab6558986388f6110aa066258c3b4758b53808bc7e4f6704799d40a318f1723aa5461804917dd348b4e7bd6b6b1798606a22dfb93d2200d6ec7533da63be0959e4653c3fa41933eedd85d1f921d32d6aaeda160d3c07e9b02bfec1078099ef49615e767b5c43b61b2b1b907d3e95dc7d8b0d69c76468f641808625d6fdbcb0b4586c8a8eba2264b175083e731154ba52c50c1bf8701e425cb146faad1a35b1e840968e0e0eeb00f41ac1e8d6253b587265b8ebfa58610109bb2d00f7c3f4a4dd1bea814f66743f5da1b51af8b519ad7a784a1d8c474fd1153f03ebed7c7a2987a751b55a95f79de6b8739805f7563d3e5894a6238378e7bbb2d1ea0d795479903897cac2a30d448c34b07b78752a43d61d52f992bdc999cb7cb0dbc96862905a1f45f84b31c061b54d79b2448f9229aa1dfb (by decide +kernel) <|
  add 1079 0x1b35888f5755cca510227e4ca75a2b0ee5cdc8dcf3505faeaed4427e853c556ca74ecaeb4a760c21a9243cf099314f582eefdc0ff089a0740496793951b1183272d0d92d42b7106165c02b0e642b33f35c8fcf53791b3ef0ecd5d4dacd83162f0ab20f4d217a828efae358d54ca40ca11c01f182c443e246520ea926c9d12fe9f5acd4489cb7c3c2135357a57e6bbcc6a891e12b590c6d6c1678ae2559ea4ddcc6f015fc2de7f5f3a63d68099e99a3096cd19d9803168d2a02bb31c428cd64bae4c19c41ed653b8e4495e9be8fe855f775b13625abc5e40ae3d4c78c8df681f8c51821f3b54cb3a18460cdf0cd72856419df32db248d66404c96caa68c7026ed997a0af0816882b18c3e84bf9ca6594b596199b8ae70bfaa012955001358b53338c9282fbfa286a5aac7448c9c20a20ffb1866dbc44209049da5e877c708188a907fcc83cab2e28962d1a06e268100797f050cd18307afb483298e1365bed46b6580d57165cb2956df04b8e7fbc5f3cf51a9c55647d27573e4e8a5608f658e7d8ec2eae13bee7a2e4a771804b36d4a1c7361a9341790ca42b88ca1958442c57813a4282e360981062b19fa5da58659a60bdc31e839aeecab9f6cdd691351cda06025e568f658e23a140b2da8569f95354326b7c4d637de4f94d76fb72e760f9434d6850be7637d0d1f8b3ef6dc473125c87a5c82c378e830949a705a4977812b42c66b1ba416315a251bd201559463b349882a92bee7fb461e895cfe2474f194b16cfc7af48cf23e73f6d90be3ae3bc5399162d7cdfa9fde4dcfa61ef1f4b77ffdb4f9501c03eaaab188881b9ec6fc9af7871f9de23b97d0d32f0973263fc3a7bc4d2a57492802499e39b41ed1ed4992156ccabbd82cd78bd07edc501b2a27ecf2406e745389842c387cf912f6b585638f72595e4858fa6740aca9c7f8504262984aadbcb0e04db801f6440fef82d4417b1e907aab722688799e39dc9b9311711ea239c547433a11991fde3a2b2ce7897ebde39f2b15961367f5de3c72be93be24a75774d08611a414a32ac700167c90a56151221c99f9960c15f640cd8540f96b258f968e4776e341036d131d0b23853d74fe49c420b4b2c75a2ab59296f7c135c97dc32f1be5a65eef5528da4d89c45f92325680c42d26d381e35358511f731e36d6b17d4d7fc4f6fa328d373cdedabafdad08a3a5ff18e8216241204dd6c021f0fa47271b62b24782ef7c024b686d0356229bdea57d80ddd72f4f7d5bb44a2a214ecfea6334315e2cd9ff118835f3b45d02964bbd3123f48a5559510d5438cb7a814269b66f0b0df659b09f832cd7a0d9bb6241cbda4f3003c7500af3d0c28fe89ddc67c59956500e24340cb4450b6e716fb94a11005fde67a0bc2e49c97f9a682414ef073411e13f11164922efb2e7dbb46945072b07bf564a155456a1b9c786b45dfc63b4b687bb4bd2845f61f2774f1b9b933371a0ffcfeb881dadba8321bc8571a7e25b10f4e74ebcec6f2a5dca1d1b1c833d7faa10980000a5e4c42e50988194c2ac2a129062ddd43fea94478d2d6aa8d83543f358d573079df26a63b474ca6249b736d964babc61922548d7955ae09f8fb3019c8052b60e070ce97f73847a8b0a305f349c77d4c32f43e2dc5eba75e04fd49f3a0ceb3e37d23db7957bbc4da9e9c7950671a96bddfaeae516924ab96c078760a56c2f7f9e227946c2f1d321c77aa9938939ac42531cfae0e9cabcd95e59c9cbf5f4f38202731a9b20d771993ef5cc379b02c5b5b8e9471c50f1003a05db3f0429c09aa4b1fafd9fbd0cb4c384c23f0535961b6880c158161d2d546a8733323cd36c501bbb2f7432c5a4cb688db50dd424ca8393246361abe645f4a515b4fecc2edf79e1a92019e5f2098d1bf8ffa9cafc8f5430e40441dd1c9408b28352637b1d2efb7d3f98f00eda13498e2c1a5f3ebbaa34f94026b24ee04c4488428df96403abf63808b0e7199e65d4710b5e720b15f6db44bb0e3ee527f9daee8ea0f096ff01730a6f044a29f6266e6977acf7115f72525f721b415d1ce3142ef786ee656b92a019f3aa4942bc28aa885f32269c3badac0fbcb (by decide +kernel) <|
  add 1133 0x8677dbb3ae798c33e0e7976b68b11da50cb794e1810a1656c1058a31d54b049fd6fc14e7742374522cf6405dddaaacb660b6ba7896b52285370a1ca2175480edf3d5a06e6373154deef03a79d90e386b4ea773f2d2fdc4946da15553a7967e2e8425deb586f3388092871762e48e0b04c298ed3f1a508de0454febccd866501049d4948a0f7b9694d99418d56e7aa834a2622d39ebd380cf9228c3f52c07dc92078458bd6d371b6ea28566fae1af7c0def4b346bd886537758e90160de1d809fd5718f302c3ab14642d0a5d4ce6d1077430c09cbb783b878230b806e6e9b21fa62c3b868d9fc47e212f386c9454ad55bce704e5c6913cb0c55274b7e9cc2841b89568bf5293ece4e24248d23b1bb641fc17c5191360b9a7fcd5fac15f5211b6c7c1c95b96ae9ce3b921eb0c7769910b6fe3bbd12dc2268ce645c4c424207fdd94e0d628730b71015665078d9854926f3e545d2ea40f91fd03d725832a24a543dcd72736aa1457574177c57a1c9ce982cb14353692b4f9fe942a739860088b22ac95cace6037798a48bbb29a322a09af5def0fc45fbc327e158c339df5f1d1b48331f794b19449fa9b7d148f94233308c9f11561efbc65d503489dbf841c66390f1ce945a972e7cc8b9511e92b72aa11090465bec47b1076aab7d45a08d7235c2412acad5380af69fe36e17ccc3d47705d72997f6306846dad15462e6ce09f9ca4ef2e931ff746c5974a9ec383669f01ed87b0855eabe81e3f262c4241425429e06fe6ae87b201b938f515823559e6799a66aadb051c8f68545803c6862b62cd9af7d558e5919423a527773662cc29dfe01dd105a8479c108588dafa510ae7c6c1f975b5b83e8b7ed51087bbf741551f73af3164289930fd8cf31e74663256a2733d3c6a955e06b3a49d771a930f4b071e1cffecfa54163bb8807a7438ba5c9dca7335be38c1d1b905176a27538aa6eb6ab123a5fbcce8e05beb48220d02d0dfdad5a53ec6e91a3a18d6aa2fcf56ddbf9efdca0e3596255bff2f2008421ad69d0259afe592fda5172e56a7c971bd14a728ce271b1426959070bdd9d42824d40b96f63290d91ff450381461daadec2c0718937d8dde6537937bf024f683953e093568e162796bd0d8b6ed8f0e0073919289a868f5ad46b21b80a58b36bceb4bc6acea24a5dceb7da46f6283c054ff9383336d6d5a9fde6005647c55017a066057f9be9f53bee2a423ba41a36d07287053f5af353f45d95cf808d00780a92b4803d4793703a9e7abfbb0b48cf635ce74cc9e367b2622abcddb68dcc126d29d4f4b6c9dedbddddaf02842bc4e16fd112b1f15390b5f7d55bfbef2bf179cba3502bc15acbf746cfc4f64bfeb84c71afd37da8d558ad5110947cd3ad9415f4e17ec1e4f35e9e24f0f087e9f8cf170381b669c401dfd185441ce77bd0464d777ed30fb2c826871fb8fdd3b10dd21173a22f8e7f50014f3e758c73cf3938642df5c819e2e4ce97dde87ba5e5af0dd832eab9ce71d9ae8f937a5566d7363c8bda1f207c53a8a10c7fab0e3cf4a0ca4eed908b67161fc649aedb7dfaa3e5ff53b1c9c5dfadef8586f3e3480649034ebaf6bb132610cea2f6bd500f50cf180d7d3bd0a1bb280325f79863b2e1c6231b99be9d211d68cac02d828ba9f6f0c251e464792d6a8c36ddb4b5c8dc4cb8edfedefb31579f14b151f74ebf240966bd22f59e2cb6a21adc53d703917dce7cd895fcc8182b4b439f168f51a7b610af65171ac89eaf12d5dce34251e2fa4c7c22e3cd6a76eb07b28cee1d96a1c8e690425789f1d616cf69ecb3b625e13aaa47ae7bf8fa662d8c96ecf34f64866efb8e759c2772ed2a186d2a43acf0a36be6f16020d77e091fb869393cc8fb7e4d95f211587256568a03dfbc9c799a4520c2ee1efbf43144a51fdbae6198a86371bd5a893393f2f7b679a83cc4277d657fce31bafe1aca3a25ed3b171b7c724bdccc8716530d91aa2bcb34a9cf966f5dbcef3aa1c3ecb91af6b8a28b640c30213f85096ae5220ec4508e60919555e87359b2a5dacc3c95f0dc3a737c036e07c040c27670337eca43cbf8ddc44d80c25b2f8b8368bdd6eb5ef9d74d245dcf0d30eeacca661e35adf5be8fd1c391c643ce11695ba876560fbe3d568807b8b91be2ddf8b3b419deece8441eaffd00c2da5fe9d72425d8c94c53f72670cab8b5f09f102088bc335732f28c2d2f9 (by decide +kernel) <|
  add 1187 0x22275dc4902dcbfa8f6ee6326f38d8964edaf436e62263d2bee30615c7d9593e18eb2be32ff6b9aa323d4da328cf2ef21e40af97829fe40d93e74e727e21a6eed6968aac53dded661922da5f945e0847f634b075358841ab117b12f7194b853675b174dc81f60bd67acf601bf889495b1318fedd383d38aa5c8bbc296c03d3584212718adadeac1214629ca3cbdf854f4952e44d1854dd69d4b0cbf2d35e80a10030566661de8db02df76a45b7bd5c6ab77f84f8f90ae3c82715bbfe78cd0bfb3011f7d5f7c689c7fd71522d98907f108fd23b72aaaba9fac64d5f502fce32e05abfdbdc06f3bd600f53531a25049eedada6e1745a5d2e46af22ddb7dc284a10e45259517cb45f616a583fd5876cb5f6257ca306cc5ca5f42534957b2847077dd8310c17614b035cc5da2ce35f006bab1e32fe10fd3878a050a9f3018b1d57f734e65b0e9adc5da73620cbe987cd204eb66bd352f24d4fdab1e48cb3f2563bcece30ff0205d09c1910b316393668a4cbbc5b5f9b2099902e34340fe8edeb23f3cf562f8bb790c1259d8c8e37a6d88db2fb5d6d3ec19e60534de46c3f4ce2aaf6be8bc6295a99abd0ba71fce2b041c19f0a9ab7f7705bc30182c7252e4af2c4a1d3914fa497f2a4464fcf413b70e893198bf74001fc6c1d28ff2993a794beafd1b0a583264f8adf9ffe298cae7dcb3abec071c91ddb83f7174201d2814c37f5675065456706ccdeb5369eeb31a85309e5abc42d564f658304972a92acc37dc06f565839c636caaf75348604380772b302bf329abe279f5b0b499f15d280fbadf19d94b5ef31971848e379b4876fe86eaa4acfed27c55775d9d7667dbf7f74589ddfaa6b43224c07551bd61853e9dbe932be7df1ff0320eceb170e3c5effa9e98ab1c96bdf044927b8d7eb9e13dbd668b4902e6e10e0beef5d8dd69f20605db22869d6687df5c07b33e3c84781229ac40198803b0324ce273d20000ebe356ac197d5b1eb9666c0d853f64959717027606debe6d654ad0b604c3c1c03f3276e45eea6a196ffe9c4f1614b6ddcd602d76e7826351f47baef4495bf7b97e1062001b38b2af30949ef0872c8b640aa2c2c2a0007c058aacc006ccfee8189c27b6cb2aebec68bfe07a61f971f254012905876963c7df3094261b161a0f7e25dcbbed28472686cceef3feb4d9ea9e13c797a9e8691ca992d525c1f2a57ad94428b496602e3dd1356221d220f99f6d84c81b6ba73276e11c20a707f24b1ba0e6a10af57e321671999ed3b2d7df04ce998be08275375a6086c20f83cf7e3b1158e0841376bb535542904e3667c6eab9d5fb5d497c84e4359cf54db387e4f5e577a6638b31a857c6251a4332c3072f7e44c42b12e11fc94bc1332a6ed1c35fcbef2fdc145cb8ccfd291448faa05fd61fe24ac3d1509304b12a260e0ca8005ffcd5c69f33bd1bf23f60a29fb8b19be9818604e0ac0705de9de1191c185c8e34e3722957a5b0551080578f69040f64b5328ebad79e49794fbd6d1b62ed7c1e74dc6442b3a9437fb67babbec4df784056e35e9bd1f76cca46ab048fe724522881942fb1556992d3af30b1d7d879f60373b637c0a7cc61443b7bbd3a0d25caaa2097abeca216486046796bf307d45c64a89ec839f2e2065fe40a538a54716d3d0f52e598f2432e4700d98c041bb4dabf8e895fcadacd5262963925b716d0c8b910307349699fd17c634af7cf6e9207d3189734364aab9eec9f463d1e41689cf4912c51fa5df028d9d2cd74b90fd4366eb07700750dc8526a5de0db85535315ed90635c56ac8acc8ed17579ea0c8df734c82ae9a1a99f98bab79499c56e80faf5ad161974d74b449a57c68ad1b2a79ad82bef51077242f12a1d8ec697a2fa6bab755260b36ef03c948248cff79618418b8718dde4400b034ee3777986a5f6890f5199f753968c0fed94af64e66fc4d076b4d4f35d3d1e77bc51a7f9962e94af60e05bd1b9259c80a5f886e93b04236988e03fb3fa04477e159a20c28528bea10ec3c4f0442be17ad913877dfa891e92bf61813ab8af632c52ca9c58f4c7882e3d7cfc003810435e0a3a08c9e5a021a239448d2d2df94ebfcbce713c67ed5d07e6b4446498f0f59c83ed44f79be42763c7e00f19b47ec3dee6e6a0e04968eb9bf77a4e686aaa35a00730d59d4c8685ffa294a6899b35076ceff41665371ab0525e8296c522673c0489e15ade204090290ee463bd6c851a68706fb766f5a9b5919238c6032c6be98aa30e28709df011bee8611adedb42c3cee6801fea453bd87f1964c61baa44b889c526a3ccfab7b634cafe0829976468f7714bca65aa55 (by decide +kernel) <|
  add 1241 0x657d34a9c261f6614cb9a2d27692f8b6fe55af66d41014b62af40429d4f9b2d9e85148b2f52aa38be61d2abdcce5f478b12d14ea02a21ad2a2cdbf7696277c8125e208f845be6f60ed623e73581efbd63f2c4bce0b77a221ec97f5b604e3250ebda0dedb86c2334d3b55a624bdbfc1917225bdc3b939a4bc5f3e4b2e2080bf0e3a5b1101486f21a22190a33bb89d6c10178879a71d44cdb0a3c6f0a5007efdc21f458194c5d890052b3edad32ff7cf0f5d9106fd20498c079fd1d1e951664acfac981648207f56db4fc18262d76daddf3421e69f20a83e80ca7ae1a80f329b93b8dd635f5e968f7849223d61e9db00b9ceef6dbc97fd9ec07b3ad348580838989d71b19a95f3773dc015451c5eea6dbe7ccd0847694ff4b86412ff8f78f906a29d63881a08c525faedc055d3a0c0e7bf4abbf5e4c554e64c96c27a8a35caeb991cf9eeec3e4a51ba23091a9b729f58ac1cbe21f2ebcfe0ce0c58ddccd9697dcc937131190f012045f0bcebe517db34b40ad898a2180ef24d9da7633f20bf009455627bbafb7051a06f07a152188cf9687d3cc3bcaa77a077994f7dab714c41cc7c2d5e9a07dafd79edf0eb71c2de245558a1f18b0b51b2c2abcadc7fcba9731a54056532038eaa73859e4f2ac879f8efa564b090ec8f73544f867e18a235a81c3990d1e4cf7cd0dc29eac19fb8a635823696f350cc6dc217ef253e417e12539b7793ec24b11564288c9b8c81738d12f64e7717ea8c5d2ca3999e785687851bed2a3d583434d013288ac9f164da06d26362dc0286c4c9acd972a3799487fab26d96005de2f95bb5b944eab51972f64d467673fc05ec48743ecd5c6418bb002e623cf650062504f8b815f8e5408214c675705ff5d347d45995ee24b4b5422864c2144787ce5ec6e97d120bcbfb065d99757d79cf8f685c1071cdd3a736a2d0bfd6416835342b5539fb3a1f549596e3810a8c0399b2e127b3933c490eb82796c0e1377f8ba46a90022c3ade9289122f827e142429ecdc5ba0dadad82fbd38a9f4696591acdbce006feddeecc02a47a38135536308924b0cc049ec0ae946004e23a61cfeadf22bbe20566710d3e1e79e9dd97e806578083727fd02b5c3cef2272b37af57aa34ffafbe78ad2b157717b497aa9ae4f27f7ad79d5af4c88daa38a90fc7e5467db3041293820b9672ac0aedec81459514ebba9ab9ba24c930e2fc0f76dff3226c9594d267c10d5900a375b65fcabbf8ffd5eea589ed293f2c8c268fa00b52c5df30d2f8f7236f45383077bc11e0715c32bc4a8db925cbf35cc20ecd8739bf6fa636ce56b2c41cb167a1407f6dad46acc8e4ab682e8947746c7cbe3fa6631d5d366ad196df34d3483e843f1271ca5d92f8aa00f3b75a2e619525ff5c31a0c4741ac7118efdb7345dd88dbdbdffe4841184fb8ab7925f4d21f77b23f77c1f84d3e1f044c47b290a1d4b28d7936077a22608e6073571d6c686e4a6cfb7a0ffe41df46df0710297daa53db60d9bcb83b61f8279a37ad8a4f25de5f53b5f92f9dbb6237749693df158621f0b41def391b8349dc5cb4295f2b8a9e46306ee31a5a51832b483f6b592b0ef5777564c23aacee9abb3963b1b038555a26726206993a2b7fbe870ef7c025119229dbe659fe99ea29b7769851f596c1a1bcbf5c5215eaec83dbb41d451fe08042f45eaf7d514b343057192ee75cc0eaa4511c2e7743c51f70797e68d89bd25b979523b2e431475208d902cad7203764c352070c73b5049e1a15df703c1047ea24c8a726d6cd9b7f6c8ba6149203bddf7e50d4f4b02323e6560a72d6c09d8ab55a620633aa85c1d2825cdd5bebe046066ce3435e8f58a4f140734fb14e89fa1d157fa0bb7bcfd1222a83c7c75ba582cb8d233ddeba61c86e0cfe158c5afb758831eed929ba362bde7511b6dc6d12355f98a22839be7e6f1dfceaab0ddc349c7b62648ab4098320f04779e542aeb0afd7a2423ac6c43cf5fbb7d38cbf9fcff18ecc4a688626ab5a46c45e317662ff0070698bbaea3e75ae527ba20e5b338fb25f3b1d7c34c25b19ccecf928caefba43f798146f9f4b57949b648ce193eea63264049d15bfd5deb168211257205eb77343f5c2cd85ce4ca8a61c9e57241253e10b8ed85357f8f1c5676df1e38e471dbe0311b89c488d4831e366ec0b38a31c41ef055d04808ad484316676ed4ddc63ddacd8c6bb372c81f70c00c1730bf99da00d242ff3176849016b0ee4b5d316a7d887b6e5320aa089353d2f53aeeae5186d3687a52cc40ed0034645c4c673881cd41d308367c4cc1b39159b907ae35078f35e828543382c5dd0ba20f4d80d7d702cf5f3440f09daade677e8fad2e5390ed9b884e7326ef0c4f8278218a51cb313449da1d4a2379afd25c027eb1ac5f553cbed1c42c148fcc6c579321275ea96da64edfbde2512f0a66187266651e97f18bd23b9 (by decide +kernel) <|
  h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem allSmall : ∀ n ∈ smallOrders, Solved n :=
  block458 <|
  block496 <|
  block557 <|
  block638 <|
  block719 <|
  block809 <|
  block971 <|
  emptyCases

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem small_order (n : ℕ) (h : SmallOrder n) : ∃ s, IsLangfordTriplet n s :=
  allSmall n h

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

def shortWord (i : ℕ) : List ℕ := ([
  [1, 2],
  [1, 8],
  [0, 0, 0, 1, 1],
  [0, 0, 0, 2, 1],
  [0, 0, 0, 2, 2],
  [0, 0, 1, 0, 1],
  [0, 0, 1, 0, 2],
  [0, 0, 1, 1, 3],
  [0, 0, 2, 0, 2],
  [0, 0, 2, 1, 3],
  [0, 0, 2, 2, 3],
  [0, 1, 0, 1, 3],
  [0, 1, 0, 2, 3],
  [0, 1, 1, 1, 1],
  [0, 1, 1, 1, 2],
  [0, 1, 1, 2, 2],
  [0, 1, 1, 3, 3],
  [0, 1, 1, 8, 2],
  [0, 1, 2, 1, 1],
  [0, 1, 2, 1, 2],
  [0, 1, 2, 2, 1],
  [0, 1, 3, 3, 1],
  [0, 1, 8, 2, 1],
  [0, 2, 0, 2, 3],
  [0, 2, 1, 1, 2],
  [0, 2, 1, 2, 1],
  [0, 2, 1, 2, 2],
  [0, 2, 1, 3, 3],
  [0, 2, 1, 8, 1],
  [0, 2, 1, 8, 2],
  [0, 2, 2, 1, 1],
  [0, 2, 2, 2, 1],
  [0, 2, 2, 2, 2],
  [0, 2, 2, 3, 3],
  [0, 2, 3, 2, 3],
  [0, 2, 3, 3, 1],
  [0, 8, 1, 1, 2],
  [0, 8, 1, 1, 8],
  [0, 8, 1, 3, 3],
  [0, 8, 1, 8, 1],
  [0, 8, 1, 8, 2],
  [0, 8, 1, 8, 8],
  [0, 8, 2, 1, 1],
  [0, 8, 2, 2, 1],
  [0, 8, 2, 2, 2],
  [0, 8, 2, 3, 3],
  [0, 8, 8, 1, 1],
  [0, 8, 8, 2, 1],
  [0, 8, 8, 2, 2],
  [0, 8, 8, 8, 1],
  [0, 8, 8, 8, 2],
  [0, 8, 8, 8, 8],
  [1, 1, 1, 1, 3],
  [1, 1, 1, 2, 3],
  [1, 1, 1, 8, 3],
  [1, 1, 3, 1, 2],
  [1, 1, 3, 1, 8],
  [1, 1, 3, 3, 3],
  [1, 1, 3, 8, 8],
  [1, 1, 8, 2, 3],
  [1, 1, 8, 3, 8],
  [1, 1, 8, 8, 3],
  [1, 2, 1, 2, 3],
  [1, 2, 3, 1, 8],
  [1, 3, 1, 3, 3],
  [1, 3, 1, 8, 2],
  [1, 3, 1, 8, 8],
  [1, 3, 2, 3, 3],
  [1, 3, 3, 3, 8],
  [1, 3, 8, 1, 8],
  [1, 3, 8, 3, 3],
  [1, 3, 8, 8, 8],
  [1, 8, 1, 8, 3],
  [1, 8, 8, 3, 8],
  [2, 3, 2, 3, 3],
  [2, 3, 3, 3, 8],
  [2, 3, 3, 8, 3],
  [3, 3, 3, 8, 8],
  [3, 3, 8, 3, 8],
  [3, 8, 8, 8, 8]
  ] : List (List ℕ))[i]?.getD []

abbrev ShortData := ∀ i : Fin 80, ∃ u, Path u (shortWord i.val) u

private def codes61 : List ℕ := [
  0x155aad5582c160b0582c160b0582c160a286231188c41e0f,
  0x161b0d4aa552a954962b12010080402010080400f0783c1e,
  0x156ab55984c26130984c26130984c26122c5a2d168b42010,
  0x11a8d46a351a8d46a351a8d4562b152d168b45a2d168b45a,
  0x1128944a250d86c361b0d86c348c46231188c46231188c46,
  0x162b154ea753a9d4d64b21e0f0783c1e0f0783c0f87c3e1f,
  0x15fafd42a150a85415eaf1f0f87c3e1f0f87c3e108844221,
  0x170b85c2e17066b21909148a45229148a452282412090482,
  0x157abd5d7cbe5f2f97cbe5f2f97cbe5f21c5c2e170b82211,
  0x1647abd5eaf57abd5eaf57abd5eaeb75badd6eb75b5dae9b,
  0x16db6db6db6d67b29949349a4d269349a4d2684422110884,
  0x11b8dc6e371b8dc6e371b8dc5a2d162d96cb65b2d96cb65b,
  0x11088442210b85c2e170b85c2c9249249249249249249249,
  0x1188c46231188c46231188c44e27132e974ba5d2e974ba5d,
  0x10e8743a1d0984c26130984c248e472391c8e472391c8e47,
  0x10f87c3e1f0a8542a150a854289048241209048241209048,
  0x1637cbe5f2f97cbe5f2f97cbe5f2ef77bbddeef77b6db69f,
  0x15eaf53e9f4fa7d3d66b31e8f47a3d1e8f47a3d100804020,
  0x1198cc6633198cc6633198cc5229142f178bc5e2f178bc5e,
  0x154aa55180c06030180c06030180c0602246030180c02613,
  0x160b0546a351a8d4560b01f8fc7e3f1f8fc7e3f110884422,
  0x11188c46230c86432190c86430944a25128944a25128944a,
  0x16fb7dbedf6f68b3198954aa552a954aa552a86432190c86,
  0x171b8dc6e37167325929249249249249249248341a0d0683,
  0x11c8e472391c8e472391c8e45e2f172e170b85c2e170b85c,
  0x1677c3e1f0f87c3e1f0f87c3e1f0ee773b9dcee77369b49e,
  0x158ac5617ebf5fafd7ebf5fafd7ebf5fa205e2f178bc2412,
  0x16eb75badd6e6832d96944a25128944a251288542a150a85,
  0x1667bbddeef77bbddeef77bbddeeed76bb5daed76b65b29d,
  0x1657b3d9ecf67b3d9ecf67b3d9ecec763b1d8ec76361b09c
  ]

private def codes121 : List ℕ := [
  0x11f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7ca6532994ca6532994ca6532994c4e271389c140a,
  0x181c0de2f17872391c8e472391c8e472391c8e472391c8e472391c8e472391c8a81b0d86c361b0d86c360a0502814,
  0x12090482412090482412090482412090482412090482412090480a8542a150a8542a150a8542a15046231188c160b,
  0x143a1d0e8743a1d0e8743a1d0e8743a1d0cd66b1d8ec763b1d8ec763b1d8ec763b1d8ec763b0c86432190c8643219,
  0x186c361b0d7dbedf6fb7dbedd55cae3b9dcee773b9dcee773b9dcee773b9dcee773b9dc5028140a05028140a05028,
  0x182c15e6f37972b95cae572b95cae572b95cae572b95cae572b95cae572b95caa9190c86432190c864320a8542a15,
  0x14ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2e974ba5d18dc6e371b8dc6e371b8dc6432190c864,
  0x16cb65b2d96cb64f67b3d9ecf67b3d9ecf67b3d9ecea753a9d4ea753a2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f,
  0x12190c86432190c86432190c86432190c86432190c86432190c84a05028140a05028140a05028140482412090180c,
  0x108844221108844221108844221108844221108844221108209048241209048241209048241209048241209048241,
  0x1359acd66b359acd66b2b95cae572b95cae572b95cacaa552a954aa552a954aa552a92c964b2592c964b2592c964b,
  0x144a25128944a25128944a25128944a2510d86c1b8dc6e371b8dc6e371b8dc6e371b8dc6e370d068341a0d068341a,
  0x141a0d068341a0d068341a0d068341a0d04d2691c8e472391c8e472391c8e472391c8e472390e070381c0e070381c,
  0x189c4e271380c06030180c05cd58ac3a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4562b158ac562b158ac562b,
  0x187c3e1f0f7ebf5fafd7ebf5d954aa399cce673399cce673399cce673399cce673399cc5229148a45229148a45229,
  0x15aad56ab55aad56ab55a61b0d86c361b0d868c46231188c46231187d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d,
  0x12f97cbe5f2f97cbd72b95cae572b45a2d168b45a2d168b45a1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f078,
  0x183c1deaf57a70b85c2e170b85c2e170b85c2e170b85c2e170b85c2e170b85c2a5198cc6633198cc66330b0582c16,
  0x12492491cce673399cce673399cce673399cce673399ccd269349a4d269349a4d269349a4d2692592c964b2592c96,
  0x18b7fbfdfeff7fbfdfeff7fbfdfeff7fbe9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4f0783c1e0f078371b8a0,
  0x14ca6532994ca6532994ca6532994ca6532994ca6532994ca6532994ca651cde6f379bcde6f379bcde6532994ca65,
  0x132994ca6532994ca6528944a25128944a25128944a0ae572b95cae572b95cae572b9349a4d269349a4d269349a4d,
  0x15cae572b95cae572b95c62b158ac562b158a8e472391c8e472391c7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f,
  0x168b45a2d168b44fa7d3e9f4fa7d3e9f4fa7d3e9f4da6d369b4da6d3630180c06030180c06030180c06030180c060,
  0x12d96cb65b2d96cb578bc5e2f178b75badd6eb75badd6eb75b9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b3d9ecf67b,
  0x16ab55aad56ab54ee773b9dcee773b9dcee773b9dce271389c4e2713831188c46231188c46231188c46231188c462,
  0x11d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8ec74a25128944a25128944a251289444a25128941a0d,
  0x1068341a0d068341a0d068341a0d068341a0d068341a0d06221108844221108844221108844221108844221108844,
  0x12291489d2e974ba5d2e974ba5d2e974ba5d2e974ba5d2d56ab55aad56ab55aad56ab55aad56aa6532994ca653299,
  0x104824120904824120904824120904824120904824120904211088442211088442211088442211088442211088442,
  0x10582c160b0582c160b0582c160b0582c160b0582c160b052190c86432190c86432190c86432190c86432190c8643,
  0x12c964b2592c964b176bb5daed76b65b2d96cb65b2d96cb65b1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a,
  0x13198cc6633198cc6632793c9e4f2793c9e4f2793c9cac562b158ac562b158ac562b130984c26130984c26130984c,
  0x12391c8dd4ea753a9d4ea753a9d4ea753a9d4ea753a9d4d66b359acd66b359acd66b359acd66b269349a4d269349a,
  0x159acd66b359acd66b35963b1d8ec763b1d8e9048241209048241208140a05028140a05028140a05028140a050281,
  0x140a05028140a05028140a05028140a0500da6d1c0e070381c0e070381c0e070381c0e070380d86c361b0d86c361b,
  0x10783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f07229148a45229148a45229148a45229148a45229148a45,
  0x14aa552a954aa552a954aa552a954aa552a954aa552a954aa552a954aa5514e472391c8e472391c8e468341a0d068,
  0x142a150a8542a150a8542a150a8542a1508d46a1d0e8743a1d0e8743a1d0e8743a1d0e8743a0e8743a1d0e8743a1d,
  0x11e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f47a3d1e8f478a45229148a45229148a452291484c26130981c0e,
  0x185c2ddeef7771b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6e371b8dc6a71a8d46a351a8d46a350c0603018,
  0x18ac562b157cbe5f2f97cbe5d15aad3b1d8ec763b1d8ec763b1d8ec763b1d8ec763b1d8582c160b0582c160b0582c,
  0x16bb5daed76bb5cf2793c9e4f2793c9e4f2793c9e4e673399cce673393198cc6633198cc6633198cc6633198cc663,
  0x1349a4d269349a4d2692a954aa552a954aa552a954a8b2592c964b2592c964b2592c93c9e4f2793c9e4f2793c9e4f,
  0x188c4623117fbfdfeff7fbfdc956ab3a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0542a150a8542a150a8542a,
  0x12e974ba5d2e974b97abd5eaf57ab85c2e170b85c2e170b85c1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c3e1f0f87c,
  0x18f81c0e070381c0e070381c0e070381bf9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcfe7f3f9fcf47a3d1e8f47a381c0a4,
  0x15badd6eb75badd6eb75b6231188c462311888d46a351a8d46a351a7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e,
  0x169b4da6d369b4cfe7f3f9fcfe7f3f9fcfe7f3f9fcde6f379bcde6f3730984c26130984c26130984c26130984c261,
  0x12693499d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0d46a351a8d46a351a8d46a351a8d46a26130984c2613098,
  0x130984c26130984c174ba5d2e974b55aad56ab55aad56ab55a9e4f2793c9e4f2793c9e4f2793c9e4f2793c9e4f279,
  0x15daed76bb5daed76bb5d633198cc6633198c8f47a3d1e8f47a3d1e80402010080402010080402010080402010080,
  0x14ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea753a9d4ea7524e271389c4e271389c4e2673399cce67,
  0x184c25eef77b71389c4e271389c4e271389c4e271389c4e271389c4e271389c4a61a0d068341a0d068340b85c2e17,
  0x13399cce673399cce672994ca6532994ca6532994ca4b0582c160b0582c160b0582c1389c4e271389c4e271389c4e,
  0x18e8140a05028140a05028140a0502813f5fafd7ebf5fafd7ebf5fafd7ebf5fafd7ebf5faf379bcde6f379b7dbea3,
  0x12592c95cee773b9dcee773b9dcee773b9dcee773b9dced369b4da6d369b4da6d369b4da6d369a5d2e974ba5d2e97,
  0x14da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d369b4da6d20e070381c0e070381c0e06633198cc66,
  0x18d80c06030180c06030180c06030180bf1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8fc7e3f1f8f2793c9e4f279379bca2,
  0x18c804020100804020100804020100803edf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f178bc5e2f178b75baa1
  ]

def shortIndex (b k t : ℕ) : ℕ :=
  let stream := if b = 61 then codes61 else codes121
  (stream[k-1]?.getD 0 >>> (9*t)) % 512

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

theorem Path.append {u v w : State} {a b : List ℕ}
    (ha : Path u a v) (hb : Path v b w) : Path u (a ++ b) w := by
  induction a generalizing u with
  | nil =>
    rw [Path] at ha
    subst u
    exact hb
  | cons d ds ih =>
    rw [Path] at ha
    obtain ⟨x, hx, htail⟩ := ha
    rw [List.cons_append, Path]
    exact ⟨x, hx, ih htail⟩

private def turn : List ℕ → List ℕ
  | [] => []
  | a :: w => w ++ [a]

private theorem turn_closed {l : List ℕ} (h : ∃ u, Path u l u) :
    ∃ u, Path u (turn l) u := by
  cases l with
  | nil => exact h
  | cons a w =>
    obtain ⟨u, h⟩ := h
    rw [Path] at h
    obtain ⟨v, hstart, htail⟩ := h
    refine ⟨v, htail.append ?_⟩
    rw [Path]
    exact ⟨v, hstart, by rw [Path]⟩

private theorem turns_closed (n : ℕ) {l : List ℕ} (h : ∃ u, Path u l u) :
    ∃ u, Path u (turn^[n] l) u := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact turn_closed ih

theorem no_one {M : ℕ} (hM : Good M) (i : Fin (M / 2)) :
    ¬ IsPeriod (perm M hM) i 1 := by
  intro hp
  have e : perm M hM i = i := hp.2.1
  have he := perm_val M hM i
  rw [e] at he
  have := hM.1
  unfold succ at he
  split_ifs at he <;> omega

private theorem period_two {M T : ℕ} (hM : Good M) (hs : 3*T < M)
    (h : ShortData) (i : Fin (M / 2)) (hp : IsPeriod (perm M hM) i 2) :
    ∃ u, Path u (tags (perm M hM) (digit M T) i 2) u := by
  have e : perm M hM (perm M hM i) = i := hp.2.1
  have hv := perm_val M hM i
  have hw := perm_val M hM (perm M hM i)
  rw [e] at hw
  have he :
      (5*(i.val + 1) = M ∧ 5*((perm M hM i).val + 1) = 2*M) ∨
      (5*(i.val + 1) = 2*M ∧ 5*((perm M hM i).val + 1) = M) := by
    have := hM.1
    unfold succ at hv hw
    split_ifs at hv hw <;> omega
  have first : ∀ r, 5*r = M → tag M T r = 1 := by
    intro r hr
    unfold tag phase
    split_ifs <;> omega
  have second : ∀ r, 5*r = 2*M → tag M T r = 2 ∨ tag M T r = 8 := by
    intro r hr
    unfold tag phase
    split_ifs <;> omega
  have h12 : ∃ u, Path u [1,2] u := h ⟨0, by decide⟩
  have h18 : ∃ u, Path u [1,8] u := h ⟨1, by decide⟩
  simp only [tags, digit]
  rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [first _ hx]
    rcases second _ hy with h' | h'
    · rw [h']; exact h12
    · rw [h']; exact h18
  · rw [first _ hy]
    rcases second _ hx with h' | h'
    · rw [h']; exact turn_closed h12
    · rw [h']; exact turn_closed h18

private def Same (M x y : ℕ) : Prop :=
  ∃ q : ℕ, x = q*M + y ∨ x + y = q*M

private theorem same_step {M x y : ℕ} (hy : 0 < y) (h : Same M x y) :
    Same M (3*x) (succ M y) := by
  obtain ⟨q, e⟩ := h
  have ha : 3*q*M = 3*(q*M) := Nat.mul_assoc _ _ _
  have hb : (3*q+1)*M = 3*(q*M)+M := by
    rw [Nat.add_mul, Nat.one_mul, ha]
  unfold succ
  rcases e with e | e
  · split
    · exact ⟨3*q, .inl (by omega)⟩
    · split
      · exact ⟨3*q+1, .inr (by omega)⟩
      · exact ⟨3*q+1, .inl (by omega)⟩
  · have hq : q ≠ 0 := by
      intro hz
      rw [hz, Nat.zero_mul] at e
      omega
    have hc : (3*q-1)*M+M = 3*(q*M) := by
      rw [← Nat.succ_mul, show (3*q-1).succ = 3*q by omega, ha]
    split
    · exact ⟨3*q, .inr (by omega)⟩
    · split
      · exact ⟨3*q-1, .inl (by omega)⟩
      · exact ⟨3*q-1, .inr (by omega)⟩

private theorem same_iter {M : ℕ} (hM : Good M) (i : Fin (M / 2)) (n : ℕ) :
    Same M (3^n * (i.val + 1)) (((perm M hM)^[n] i).val + 1) := by
  induction n with
  | zero => exact ⟨0, .inl (by simp)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', perm_val, Nat.pow_succ, Nat.mul_comm (3^n), Nat.mul_assoc]
    exact same_step (by omega) ih

private theorem half_mul {M q x : ℕ} (hM : Good M) (e : 2*x = q*M) :
    ∃ k : ℕ, x = k*M := by
  have eq := congrArg (fun z : ℕ => z % 2) e
  change 2*x % 2 = q*M % 2 at eq
  rw [Nat.mul_mod q M, hM.1, Nat.mul_one] at eq
  have hq : q = 2*(q/2) := by omega
  refine ⟨q/2, ?_⟩
  rw [hq, Nat.mul_assoc] at e
  omega

private theorem period_fraction {M : ℕ} (hM : Good M) (i : Fin (M / 2))
    (hp : IsPeriod (perm M hM) i 5) :
    ∃ b k : ℕ, (b = 61 ∨ b = 121) ∧ (i.val+1)*b = k*M := by
  have same := same_iter hM i 5
  rw [hp.2.1, show 3^5 = (243 : ℕ) by decide] at same
  obtain ⟨q, h | h⟩ := same
  · obtain ⟨k, e⟩ := half_mul (q := q) (x := 121*(i.val+1)) hM (by omega)
    exact ⟨121, k, .inr rfl, by omega⟩
  · obtain ⟨k, e⟩ := half_mul (q := q) (x := 122*(i.val+1)) hM (by omega)
    obtain ⟨j, e'⟩ := half_mul (q := k) (x := 61*(i.val+1)) hM (by omega)
    exact ⟨61, j, .inl rfl, by omega⟩

private theorem lt_scale {x y d : ℕ} (hd : 0 < d) :
    x*d < y*d ↔ x < y :=
  ⟨fun h => lt_of_not_ge fun bad => (Nat.not_le_of_lt h) (Nat.mul_le_mul_right d bad),
   fun h => Nat.mul_lt_mul_of_pos_right h hd⟩

private theorem le_scale {x y d : ℕ} (hd : 0 < d) :
    x*d ≤ y*d ↔ x ≤ y := by
  rw [← not_lt, lt_scale hd, not_lt]

private theorem scale_step {M b k r : ℕ} (hM : 0 < M) (hb : 0 < b)
    (he : r*b = k*M) (T : ℕ) :
    tag M T r = tag b (T*b/M) k ∧ succ M r*b = succ b k*M := by
  have coeff (a : ℕ) : a*r*b = a*k*M := by
    rw [Nat.mul_assoc, he, Nat.mul_assoc]
  have test (a : ℕ) : a*r < M ↔ a*k < b := by
    rw [← lt_scale hb, coeff, Nat.mul_comm M b, lt_scale hM]
  have lo : 2*r ≤ T ↔ 2*k ≤ T*b/M := by
    rw [Nat.le_div_iff_mul_le hM, ← le_scale hb, coeff]
  have hi : M - 2*r ≤ T ↔ b - 2*k ≤ T*b/M := by
    rw [Nat.le_div_iff_mul_le hM, ← le_scale hb, Nat.sub_mul, Nat.sub_mul, coeff, Nat.mul_comm M b]
  constructor
  · simp only [tag, phase, lo, hi, test]
  · simp only [succ, test]
    split_ifs <;> simp only [Nat.sub_mul, coeff, Nat.mul_comm M b]

private theorem scale_tags {M b k : ℕ} (hM : Good M) (hb : 0 < b) (T : ℕ)
    (n : ℕ) (i : Fin (M/2)) (he : (i.val+1)*b = k*M) :
    tags (perm M hM) (digit M T) i n = tags (succ b) (tag b (T*b/M)) k n := by
  induction n generalizing i k with
  | zero => rfl
  | succ n ih =>
    have hm := hM.1
    obtain ⟨te, se⟩ := scale_step (by omega) hb he T
    rw [tags, tags, digit, te, ih (perm M hM i) (k := succ b k) (by rw [perm_val, se])]

private theorem interval_tags {b k l t r n : ℕ} (hl : l ≤ t) (hr : t ≤ r)
    (h : tags (succ b) (tag b l) k n = tags (succ b) (tag b r) k n) :
    tags (succ b) (tag b t) k n = tags (succ b) (tag b r) k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [tags, List.cons.injEq] at h ⊢
    refine ⟨?_, ih h.2⟩
    have mono (i j : ℕ) (le : i ≤ j) : tag b i k ≤ tag b j k := by
      unfold tag
      split_ifs <;> omega
    exact le_antisymm (mono t r hr) (h.1 ▸ mono l t hl)

private def cutoff (b t : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, n+1 =>
    let d := min (2*k) (b - 2*k)
    max (if d ≤ t then d else 0) (cutoff b t (succ b k) n)

private def allT (b k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, r =>
    let c := shortIndex b k r
    let l := cutoff b r k 5
    let w := tags (succ b) (tag b r) k 5
    (c / 5 < 80) && (turn^[c%5] (shortWord (c/5)) == w) &&
      (tags (succ b) (tag b l) k 5 == w) &&
      (l == 0 || allT b k n (l-1))

private theorem allT_sound {b k w n : ℕ} (small : ShortData) (h : allT b k n w = true)
    (t : ℕ) (ht : t ≤ w) : ∃ u, Path u (tags (succ b) (tag b t) k 5) u := by
  induction n generalizing w with
  | zero => simp [allT] at h
  | succ n ih =>
    rw [allT] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨bound, hw⟩, same⟩, rest⟩ := h
    by_cases low : cutoff b w k 5 ≤ t
    · rw [interval_tags low ht same, ← hw]
      exact turns_closed _ (small ⟨_, bound⟩)
    rcases rest with hzero | hrest
    · omega
    · exact ih hrest (by omega)

private def allK (b w : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => allK b w n && allT b (n+1) 6 w

private theorem allK_sound {b w n : ℕ} (h : allK b w n = true) (k : ℕ) (hk : k ≤ n)
    (hp : 0 < k) : allT b k 6 w = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allK, Bool.and_eq_true] at h
    by_cases hh : k = n+1
    · subst k
      exact h.2
    exact ih h.1 (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem table61 : allK 61 20 30 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem table121 : allK 121 40 60 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem period_five {M T : ℕ} (hM : Good M) (hs : 3*T < M)
    (h : ShortData) (i : Fin (M/2)) (hp : IsPeriod (perm M hM) i 5) :
    ∃ u, Path u (tags (perm M hM) (digit M T) i 5) u := by
  obtain ⟨b, k, casesB, he⟩ := period_fraction hM i hp
  have hb : 0 < b := by omega
  have hm : 0 < M := by omega
  have hk : 0 < k := by
    have pos : 0 < (i.val+1)*b := Nat.mul_pos (by omega) hb
    by_contra! hzero
    rw [show k = 0 by omega, Nat.zero_mul] at he
    omega
  have hkb : 2*k < b := by
    rw [← lt_scale hm, Nat.mul_assoc, ← he, Nat.mul_comm b M, ← Nat.mul_assoc,
      lt_scale hb]
    exact (rep_fin M hM i).2
  have ht : 3 * (T*b/M) < b := by
    have h := (lt_scale hb).mpr hs
    have l : (T*b/M)*M ≤ T*b := Nat.div_mul_le_self _ _
    rw [Nat.mul_assoc, Nat.mul_comm M b] at h
    rw [← lt_scale hm, Nat.mul_assoc]
    omega
  rw [scale_tags hM hb T 5 i he]
  rcases casesB with rfl | rfl
  · exact allT_sound h (allK_sound table61 k (by omega) hk) (T*61/M) (by omega)
  · exact allT_sound h (allK_sound table121 k (by omega) hk) (T*121/M) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem short_word {M T : ℕ} (hM : Good M) (hs : 3*T < M)
    (h : ShortData) (i : Fin (M/2)) (n : ℕ) (hn : n=2 ∨ n=5)
    (hp : IsPeriod (perm M hM) i n) :
    ∃ u, Path u (tags (perm M hM) (digit M T) i n) u := by
  rcases hn with rfl | rfl
  · exact period_two hM hs h i hp
  · exact period_five hM hs h i hp

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

variable {α : Type*} {f : α → α} {d : α → ℕ} {u v : State}

private theorem along_shift {i : α} {n : ℕ} :
    Along f (fun j => Edge (d j)) i n u v ↔ Path u (tags f d i n) v := by
  induction n generalizing i u with
  | zero => rw [Along, tags, Path]
  | succ n ih => simp only [Along, tags, Path, ih]

private theorem bridges (f : α → α) (d : α → ℕ) (hub : ℕ → State)
    (paths : ∀ i n, n=3 ∨ n=4 →
      Path (hub (d i)) (tags f d i n) (hub (d (f^[n] i))))
    (i : α) (n : ℕ) (hn : n=3 ∨ n=4 ∨ 6 ≤ n) :
    Path (hub (d i)) (tags f d i n) (hub (d (f^[n] i))) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases short : n=3 ∨ n=4
    · exact paths i n short
    let a := if n = 8 then 4 else 3
    have ha : a = 3 ∨ a = 4 := by unfold a; split <;> omega
    have hrest : n-a = 3 ∨ n-a = 4 ∨ 6 ≤ n-a := by unfold a; split <;> omega
    have head := paths i a ha
    have tail := ih (n-a) (by omega) (f^[a] i) hrest
    have h := head.append tail
    rw [← tags_add, ← Function.iterate_add_apply, Nat.add_sub_of_le (show a ≤ n by omega),
      Nat.sub_add_cancel (show a ≤ n by omega)] at h
    exact h

theorem of_orbits {M T : ℕ} (hM : Good M)
    (loops : ∀ i n, IsPeriod (perm M hM) i n →
      ∃ u, Path u (tags (perm M hM) (digit M T) i n) u) :
    ∃ a : ℕ → State, ∀ r, Rep M r → Edge (tag M T r) (a r) (a (succ M r)) := by
  let R := fun i => Edge (digit M T i)
  obtain ⟨a, ha⟩ := Fiber.assign (R := R) (perm_injective M hM)
    (by
      intro i n hp
      obtain ⟨u, hu⟩ := loops i n hp
      exact ⟨u, along_shift.mpr hu⟩)
  let σ : ℕ → State := fun r => if hr : r - 1 < M / 2 then a ⟨r-1, hr⟩ else 0
  have hs (i : Fin (M/2)) : σ (i.val+1) = a i := by
    simp [σ, i.isLt]
  refine ⟨σ, ?_⟩
  intro r hr
  unfold Rep at hr
  let i : Fin (M/2) := ⟨r-1, by omega⟩
  have he : r = i.val + 1 := by change r = (r-1)+1; omega
  rw [he, ← perm_val M hM i, hs, hs]
  exact ha i

theorem assign_shift {M T : ℕ} (hM : Good M) (hs : 3*T < M)
    (hub : ℕ → State) (small : ShortData)
    (paths : ∀ i n, n=3 ∨ n=4 →
      Path (hub (digit M T i)) (tags (perm M hM) (digit M T) i n)
        (hub (digit M T ((perm M hM)^[n] i)))) :
    ∃ a : ℕ → State, ∀ r, Rep M r → Edge (tag M T r) (a r) (a (succ M r)) := by
  apply of_orbits hM
  intro i n hp
  by_cases hshort : n = 2 ∨ n = 5
  · exact short_word hM hs small i n hshort hp
  have hn : n=3 ∨ n=4 ∨ 6 ≤ n := by
    have h1 : n ≠ 1 := fun e => no_one hM i (e ▸ hp)
    have := hp.1
    omega
  have closed := bridges _ _ hub paths i n hn
  rw [hp.2.1] at closed
  exact ⟨_, closed⟩

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

abbrev Letter (a : ℕ) := a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 8
abbrev Terminal (a : ℕ) := a = 0 ∨ a = 3 ∨ a = 8
abbrev OK (a b : ℕ) := (a = 0 → b ≠ 3) ∧ (a = 2 → b ≠ 8)

abbrev BridgeData (hub : ℕ → State) :=
  ∀ a b c z : ℕ, Letter a → Letter b → Letter c → Terminal z →
    OK a b → OK b c → OK c z → Path (hub a) [a,b,c] (hub z)

abbrev BridgeData4 (hub : ℕ → State) :=
  ∀ a b c d z : ℕ, Letter a → Letter b → Letter c → Letter d → Terminal z →
    OK a b → OK b c → OK c d → OK d z → Path (hub a) [a,b,c,d] (hub z)

private theorem tag_info {M T : ℕ} (hT : 3*T < M) (r : ℕ) :
    Letter (tag M T r) ∧
    (tag M T r = 0 → 6*r < M ∧ T < 2*r) ∧
    (tag M T r = 2 → M ≤ 3*r ∧ T < M-2*r) ∧
    (tag M T r = 3 → 2*r ≤ T) ∧
    (tag M T r = 8 → M-2*r ≤ T) := by
  unfold Letter tag phase
  split_ifs <;> simp <;> omega

theorem digit_letter {M T : ℕ} (hT : 3*T < M) (i : Fin (M/2)) :
    Letter (digit M T i) :=
  (tag_info hT (i.val+1)).1

theorem digit_ok {M T : ℕ} (hM : Good M) (hT : 3*T < M) (i : Fin (M/2)) :
    OK (digit M T i) (digit M T (perm M hM i)) := by
  unfold digit
  rw [perm_val]
  obtain ⟨_, h₀, h₂, _⟩ := tag_info hT (i.val+1)
  obtain ⟨_, _, _, h₃, h₈⟩ := tag_info hT (succ M (i.val+1))
  constructor
  · intro ha hb
    obtain ⟨h, h'⟩ := h₀ ha
    have hx := h₃ hb
    rw [succ, if_pos h] at hx
    omega
  · intro ha hb
    obtain ⟨h, h'⟩ := h₂ ha
    have hx := h₈ hb
    unfold succ at hx
    split_ifs at hx <;> omega

private theorem terminalize {hub : ℕ → State} (h₁ : hub 0 = hub 1) (h₂ : hub 0 = hub 2)
    {a b : ℕ} (h : Letter b) (hp : OK a b) :
    ∃ z, Terminal z ∧ OK a z ∧ hub z = hub b := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, hp, rfl⟩
  · exact ⟨0, by decide, by unfold OK; omega, h₁⟩
  · exact ⟨0, by decide, by unfold OK; omega, h₂⟩
  · exact ⟨3, by decide, hp, rfl⟩
  · exact ⟨8, by decide, hp, rfl⟩

theorem long_bridge {M T : ℕ} (hM : Good M) (hT : 3*T < M)
    {hub : ℕ → State} (h₁ : hub 0 = hub 1) (h₂ : hub 0 = hub 2)
    (d3 : BridgeData hub) (d4 : BridgeData4 hub)
    (i : Fin (M/2)) (n : ℕ) (hn : n = 3 ∨ n = 4) :
    Path (hub (digit M T i)) (tags (perm M hM) (digit M T) i n)
      (hub (digit M T ((perm M hM)^[n] i))) := by
  let j := perm M hM i
  let k := perm M hM j
  let l := perm M hM k
  let m := perm M hM l
  have ha := digit_letter hT i
  have hb := digit_letter hT j
  have hc := digit_letter hT k
  have hd := digit_letter hT l
  have ab := digit_ok hM hT i
  have bc := digit_ok hM hT j
  have cd := digit_ok hM hT k
  rcases hn with rfl | rfl
  · obtain ⟨z, hz, cz, he⟩ := terminalize h₁ h₂ hd cd
    have walk := d3 _ _ _ z ha hb hc hz ab bc cz
    rw [he] at walk
    exact walk
  · obtain ⟨z, hz, dz, he⟩ := terminalize h₁ h₂ (digit_letter hT m) (digit_ok hM hT l)
    have walk := d4 _ _ _ _ z ha hb hc hd hz ab bc cd dz
    rw [he] at walk
    exact walk

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace Packing

def signedIndex (t n : ℕ) : ℕ :=
  if n == 9 && t / 3 % 2 == 1 then 19
  else if n == 8 && 6 ≤ t then 0
  else n + 1

def second (t n a : ℕ) : ℕ := (a % 32 + 10 - signedIndex t n) % 32

def row (t n a : ℕ) : Triple :=
  ((a % 32 : ℕ), (second t n a : ℕ), (a >>> 5) % 2 == 1)

def rows (t code : ℕ) : ℕ → List Triple
  | 0 => []
  | n+1 => row t n (code >>> (6*n)) :: rows t code n

def bit (k : ℕ) : ℕ := 1 <<< k

def destination (t i j : ℕ) (b : Bool) : ℕ :=
  let base := if (if t % 3 == 1 then !b else b) then 128 else 256
  let carry := if t % 3 == 0 then 0 else 1
  if b then base + 2*i + carry - j else base + 2*j - (i + carry)

def emit (t n a : ℕ) : ℕ :=
  let i := a % 32
  let j := second t n a
  let b := (a >>> 5) % 2 == 1
  (if i + 10 == j + signedIndex t n then 0 else bit 64) |||
    bit i ||| bit (32 + j) ||| bit (destination t i j b)

def scan (t code : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => emit t n (code >>> (6*n)) ||| scan t code n

def mask : ℕ := 0x7ffffff

def validate (z u v : ℕ) : Bool :=
  let vp := v &&& mask
  let vm := v >>> 27
  !z.testBit 64 &&
    ((z ||| u) &&& mask == mask) &&
    (((z >>> 33) ||| (u >>> 27)) &&& mask == mask) &&
    ((z >>> 128) &&& vp == vp) &&
    ((z >>> 257) &&& vm == vm)

private theorem bit_iff (i k : ℕ) : (bit i).testBit k = true ↔ i = k := by
  rw [bit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]

private theorem signedIndex_inj {t i j : ℕ} (hi : i < 18) (hj : j < 18)
    (h : signedIndex t i = signedIndex t j) : i = j := by
  simp only [signedIndex, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  repeat' split at h
  all_goals omega

private theorem signedIndex_allowed {t n : ℕ} (hn : n < 18) {d : ℤ}
    (h : d + 10 = (signedIndex t n : ℤ)) : Allowed t d := by
  simp only [signedIndex, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold Allowed
  repeat' split at h
  all_goals split <;> split <;> omega

private theorem emit_delta {t n a : ℕ} (h : (emit t n a).testBit 64 = false) :
    delta (row t n a) + 10 = (signedIndex t n : ℤ) := by
  have he : a % 32 + 10 = second t n a + signedIndex t n := by
    apply Classical.byContradiction
    intro bad
    simp only [emit, beq_iff_eq, if_neg bad, Nat.testBit_or] at h
    rw [(bit_iff 64 64).mpr rfl] at h
    simp at h
  simp only [row, delta]
  omega

private theorem distinct (t code n : ℕ) (hn : n ≤ 18)
    (h : (scan t code n).testBit 64 = false) :
    (rows t code n).Pairwise (fun x y => delta x ≠ delta y) ∧
    ∀ w ∈ rows t code n, ∃ m < n, delta w + 10 = (signedIndex t m : ℤ) := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [scan, Nat.testBit_or, Bool.or_eq_false_iff] at h
    have he := emit_delta h.1
    obtain ⟨h1, h2⟩ := ih (by omega) h.2
    rw [rows, List.pairwise_cons]
    refine ⟨⟨?_, h1⟩, ?_⟩
    · intro w hw eq
      obtain ⟨m, hm, hem⟩ := h2 w hw
      rw [eq, hem] at he
      have : m = n := signedIndex_inj (t := t) (by omega) (by omega) (by omega)
      omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨n, Nat.lt_succ_self _, he⟩
      · obtain ⟨m, hm, hem⟩ := h2 w hw
        exact ⟨m, by omega, hem⟩

private def Marks (t k : ℕ) (w : Triple) : Prop :=
  (k < 32 ∧ w.1 = (k : ℤ)) ∨
  (32 ≤ k ∧ k < 64 ∧ w.2.1 = (k : ℤ) - 32) ∨
  (96 ≤ k ∧ k < 192 ∧ output t w = (true, (k : ℤ) - 128)) ∨
  (224 ≤ k ∧ k < 320 ∧ output t w = (false, (k : ℤ) - 256))

private theorem marks_output (t i j : ℕ) (b : Bool) (hi : i < 32) (hj : j < 32) :
    Marks t (destination t i j b) (i, j, b) := by
  unfold Marks
  right
  right
  have h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases h with h | h | h <;> cases b <;>
    simp [destination, output, Fiber.output, delta, h] <;> omega

private theorem emit_marks {t n a k : ℕ} (hk : k ≠ 64) (h : (emit t n a).testBit k = true) :
    Marks t k (row t n a) := by
  simp only [emit, Nat.testBit_or, Bool.or_eq_true, bit_iff] at h
  rcases h with ((h | h) | h) | h
  · split at h
    · simp at h
    · exact (hk ((bit_iff _ _).mp h).symm).elim
  · subst k
    exact .inl ⟨by omega, rfl⟩
  · subst k
    right
    left
    simp only [row, second]
    omega
  · subst k
    exact marks_output _ _ _ _ (by omega) (by unfold second; omega)

private theorem scan_marks {t code n k : ℕ} (hk : k ≠ 64)
    (h : (scan t code n).testBit k = true) :
    ∃ w ∈ rows t code n, Marks t k w := by
  induction n with
  | zero => simp [scan] at h
  | succ n ih =>
    rw [scan, Nat.testBit_or, Bool.or_eq_true] at h
    rw [rows]
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self, emit_marks hk h⟩
    · obtain ⟨w, hw, hm⟩ := ih h
      exact ⟨w, List.mem_cons_of_mem _ hw, hm⟩

private theorem masked (k : Fin 27) : mask.testBit k.val = true := by
  change (2^27 - 1 : ℕ).testBit k.val = true
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact k.isLt

theorem sound {t u v code : ℕ} (h : validate (scan t code 18) u v = true) :
    Check t u v (rows t code 18) := by
  simp only [validate, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨he, hi⟩, hj⟩, hp⟩, hm⟩ := h
  obtain ⟨hne, hall⟩ := distinct t code 18 (by omega) he
  refine ⟨?_, hne, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨m, hlt, heq⟩ := hall w hw
    exact signedIndex_allowed hlt heq
  · intro hk
    have hz := congrArg (fun z : ℕ => z.testBit k.val) hi
    simp only [Nat.testBit_and, Nat.testBit_or, masked, hk, Bool.or_false,
      Bool.and_true] at hz
    obtain ⟨w, hw, H⟩ := scan_marks (by omega) hz
    refine ⟨w, hw, ?_⟩
    unfold Marks at H
    omega
  · intro hk
    have hz := congrArg (fun z : ℕ => z.testBit k.val) hj
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, masked,
      hk, Bool.or_false, Bool.and_true] at hz
    obtain ⟨w, hw, H⟩ := scan_marks (by omega) hz
    refine ⟨w, hw, ?_⟩
    unfold Marks at H
    omega
  · intro hk
    have hz := congrArg (fun z : ℕ => z.testBit k.val) hp
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, masked, hk, Bool.and_true] at hz
    obtain ⟨w, hw, H⟩ := scan_marks (by omega) hz
    refine ⟨w, hw, ?_⟩
    rcases H with h | h | ⟨_, _, ho⟩ | h
    · omega
    · omega
    · rw [ho]; congr 1; omega
    · omega
  · intro hk
    have hz := congrArg (fun z : ℕ => z.testBit k.val) hm
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, hk, Bool.and_true] at hz
    obtain ⟨w, hw, H⟩ := scan_marks (by omega) hz
    refine ⟨w, hw, ?_⟩
    rcases H with h | h | h | ⟨_, _, ho⟩
    · omega
    · omega
    · omega
    · rw [ho]; congr 1; omega

end Packing

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

open Packing

def nextState (z : ℕ) : State :=
  ((z >>> 128) &&& mask) ||| (((z >>> 257) &&& mask) <<< 27)

def walkValid (u : State) (tags : List ℕ) (v : State) (code : ℕ) : Bool :=
  match tags with
  | [] => u == v
  | t :: ts =>
    let z := scan t code 18
    let w := nextState z
    validate z u w && walkValid w ts v (code >>> 108)

theorem walkCert {u : State} {tags : List ℕ} {v : State} {code : ℕ}
    (h : walkValid u tags v code = true) : Path u tags v := by
  induction tags generalizing u code with
  | nil =>
    rw [walkValid, beq_iff_eq] at h
    rw [Path]
    exact h
  | cons t ts ih =>
    let w := nextState (scan t code 18)
    have hs : validate (scan t code 18) u w = true ∧
        walkValid w ts v (code >>> 108) = true := by
      rw [walkValid] at h
      exact Bool.and_eq_true_iff.mp h
    rw [Path]
    exact ⟨w, ⟨rows t code 18, sound hs.1⟩, ih (u := w) (code := code >>> 108) hs.2⟩

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

def hub (a : ℕ) : State :=
  if a = 3 then 10566326627222150 else if a = 8 then 849478799343789
  else 10819332279632708

abbrev Block (a : ℕ) (pre : List ℕ) (last : ℕ) : Prop :=
  ∀ d z, Letter d → Terminal z → OK last d → OK d z →
    Path (hub a) (pre ++ [d]) (hub z)

private def compatible (a b : ℕ) : Bool :=
  !(a == 0 && b == 3 || a == 2 && b == 8)

private theorem compatible_of {a b : ℕ} (h : OK a b) : compatible a b = true := by
  unfold OK at h
  simp [compatible]
  omega

private def options (last : ℕ) : List (ℕ × ℕ) :=
  ([0,1,2,3,8].filter (compatible last)).flatMap fun d =>
    ([0,3,8].filter (compatible d)).map fun z => (d,z)

private theorem option_mem {d z last : ℕ} (hd : Letter d) (hz : Terminal z)
    (h : OK last d) (h' : OK d z) : (d,z) ∈ options last := by
  have hd' : d ∈ [0,1,2,3,8] := by simpa [Letter] using hd
  have hz' : z ∈ [0,3,8] := by simpa [Terminal] using hz
  exact List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨hd', compatible_of h⟩,
    List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz', compatible_of h'⟩, rfl⟩⟩

private def inspectBlock (a : ℕ) (pre : List ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (d,z) :: l, code =>
    let bits := 108 * (pre.length + 1)
    walkValid (hub a) (pre ++ [d]) (hub z) (code % (1 <<< bits)) &&
      inspectBlock a pre l (code >>> bits)

private theorem inspect_sound {a : ℕ} {pre : List ℕ} {l : List (ℕ × ℕ)} {code d z : ℕ}
    (h : inspectBlock a pre l code = true) (hm : (d,z) ∈ l) :
    Path (hub a) (pre ++ [d]) (hub z) := by
  induction l generalizing code with
  | nil => simp at hm
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    rw [inspectBlock, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | ht
    · cases he
      exact walkCert h.1
    · exact ih h.2 ht

theorem certifyBlock {a last : ℕ} {pre : List ℕ} (code : ℕ)
    (h : inspectBlock a pre (options last) code = true) : Block a pre last :=
  fun _ _ hd hz hl he => inspect_sound h (option_mem hd hz hl he)

theorem prepend_one {a b c : ℕ} (h : Path (hub a) [a] (hub b))
    (hb : Letter b) (hc : Letter c) (hbc : OK b c) (data : BridgeData hub) :
    Block a [a,b,c] c :=
  fun d z hd hz hcd hdz => h.append (data b c d z hb hc hd hz hbc hcd hdz)

def closedValid (i code : ℕ) : Bool :=
  let u := code % (1 <<< 54)
  walkValid u (shortWord i) u (code >>> 54)

theorem certifyClosed (data : List ℕ)
    (h : ∀ i : Fin 80, closedValid i.val (data[i.val]?.getD 0) = true) : ShortData :=
  fun i => ⟨_, walkCert (h i)⟩

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

namespace OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

private theorem step3 : Path (hub 3) [3] (hub 0) :=
  walkCert (code := 0xa99c8c97099a4f69373eb20d0c0) (by decide +kernel)

private theorem step8 : Path (hub 8) [8] (hub 0) :=
  walkCert (code := 0xbdab0dc24195601cd6dea20ba71) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p00 : Block 0 [0,0] 0 :=
  certifyBlock 0x692acd6543f7984d408e7cc9b2a6a934e46bd84863e14d453ecc06bec5da38b950e63aadd9102704466c9eb68ad735f0096465ba8004a9955ad2c1c4856bf719102daf25ec416a91b9a8f9ae500406fb474aa62e2dad71a048f750f245b70c54c172879068593760cccaea2baf1bd64191eeea35ec901280b45becaa8396c9866700350d984a71be9666c47350e938d5dcca0112ebb159a2ef2a4663b7704cc27140a91b8ccf08da52262b376005bc7b70cd594b65a914003d89ba80af5f1aed6a73f60d9ba4a8c00507058fc0e2f25d186a91402dd73b034d0d17d6499a8b90692cf283b725aac1136b5da979ba302c06f1c44d6bab4b7d63640c383451a9bc4caa5512e96468835b796dc2e204b315cb41996eead8f690a3c00475f3c2e99ad45c62d0404f2870e9ab2668d0c99a077b429113b3243bb15aa68c96f359dc1930ac01c369764fc241b80e1975a4cd021eba996aeca731716f540936cc82f15cfa96c119dab7990094b043bac46bb73688919d12de5b013f00c64dabe9ca6a03e1935490006e0abbb0ad668796fb19ded46a043004 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p01 : Block 0 [0,1] 1 :=
  certifyBlock 0xad23d8d1739a870085c76a261ed6925cfb4793694be33329388c6ab163cbc4dddac198c092706ab856694a868ad735c58f652bba70045f368c5499e2e61d8b44812fcaeb1641a46a1ef8f95ed901ac5b80a50b0dbd29b66718f750b1ca12e4aeb1325ac45599ac0d66374aafbd639a46d1579398eb32702a0706723e9293398ae4051da5a2c030a6e418a312f6e815c29332ad146b6b3d66b1deeb199409012831f0571a0d424c93b198f41ee24a1abc333da2b2d436560b7b28acdb855d15acc0b15a9398eab413e7b80b19bcbd189c4a955e5d8e22dc01452c2b998a790ed5c1300d05baab9636a67094fea3de7b112c1100b129d36a5bb6644623dcd2a802f5dac272c86714a3ab60b5bed044ad65cdc07b1a979ba3a91bc0044a91632c199848539f4dec34e202bdaa343879465f9329091cebb44c2e5eb46f15ad998ed00a12706c4d6499a2c146577938b699ef281ba841927590547a5ccd82987beaad73edc2a45a5b98ee00112716c4add302d83978b1e6a0330c8b075b2b316102448b95c1d252c8bed65636ec67b17ea40632ab3c503066c4d4bb7a360e1e24d4b345182b6fd0b6a5395dd91ca036a43a305f1acd67015ab233e4d81a87b804d0a1abb6ca2155183a4c067bebbf1a0bd5864de8c0539f63b2a86bd640b459b9a963077b44aa702cc2c5cb97299a0b3d8d3e7204b8946fd0ca25dd8642da9341384ab246c58f9d9ba5e8dde3ad006a004 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p02 : Block 0 [0,2] 2 :=
  certifyBlock 0x6ad674ba41985c1171a672c2a2ca9a4afc66b591205e5076d0b3085acbda46bb978f9901b452801f0c13a192e4c986a2dd5276bc7a86ad59d4b1a24e8845d1bc1973a2dbb1a9632fdda8d934406bc2714046c5f0d1999aac0929d8abcd085b2a9d846f21a517e429ab42e0e9b97bd166ac0468c8f6025ac11edae9b9068fd58117a23c6d9c230562bb736b29c41a05ca5363ac069c6a58c66d42e6a4de5001aef1c3b1162dbc88e74d7e7494b42e106a52bd8c15dc56a210c4cbba7c68b16c1128bdda8d9bed940067b8462f42a2d59970769009693b30f24e9b66696deb3b98d414fb081305aeada32f4770d992d0259ca070b33bd4a98684dc19821f5369170b6a399991ad7e1a90c0351c9be85ecbb169016f6631e4d8b02ab41ad7b11cb4656e81884d4fc080ea694558ba992cdc08560cfac5c2d656aee32fde76a306da911001705583edab66a408b977046a2e1e9ae85cc36fd996b1922d52147cc6b1641a2abb978f93ed940067c44b59b8cd18c034d6a15de72efc42a553945a623815988a9e4aefb03bec5abb59c04eae5c14659ca003 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p08 : Block 0 [0,8] 8 :=
  certifyBlock 0xc199d4bc949a12e4c08f6a2d06ab296902f4459944e2da013f20aa46cc0d68f976b99de302b06a1c466da90325536843613df29880af696cef6672979ad022b350f4108c115ebb5915abac8c1daabc0107bea60dc1a8e6084d16dcbba82415696339ef68c9000f74760ad2e8c5735ac27b2f6458c0daa2c1b846974692a41cfc354e5d8c982aeebd2ae7d246453ac6364419822a8af058dc599efeae5e300504a12ca563d9ab5ca85e253898c16e2c3a9746bd4c1e2685852c34980b89bb15aa330dda8d9beb0040451ed46b3b3c259d4a953f8981b0d202a52bf3d6569066de2201110c22b5ed3f16a7336b998c012b06a170ae9550634219b5a8f7465b2f180a57b28c4b1966843429e5070baac2bbcc6b1dee8d937606500a107b106322e4c5765a8f4d89b8ab42a9564e45aca60ef369901d0bb28bf15ceb3015ad99901ac02a7b435a8bd22d915193702c990bb3a43c55b6794fc9a9abe4010a40c0e9bedc0e66b4776a3076b009ca105bf358d6b2b18640137d290ee16b59a3eb95926e1008f752a1ada30b715cc6afab00d993600b9ee045a97c142dae09872e7634f9b10c4695b999cc265871022db23c80edbf159a9f0ba5644b372c300a06dab2593c0b5190c0931a65048becb2f9f2d5a2599485c00901b3baab2f59a291af08f95ee0459c012daf1b8c2593f49a35d2dad2301c0a9accc649ca2dee60734f9a8c40b1643168b1ef8d9dee941a80b44 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p10 : Block 1 [1,0] 0 :=
  certifyBlock 0x4eacae3173da8690841aba341edbb1cd0b578d9096078935187ac8b4f59aaf1b309395c01411eab83ae99f23186b35ea096046368bb15ed610c7648b8d99b3200d6706eb3059a2edc4f1795c09019eab834b0b162f19956088f4dea36e1424cfd1a42c1b85a18eadc236bc48bec58b399ded6b006502a0e7c44ae99d044a9925b88f790fb0e085b1a4b4beae19d565c39051c2a715ea38b66c411ea3bf60659c012dbeb60dc258c4c52556de626e20166d4b498b958ea35afdc4067202aee5ef687c16b39363140a81c44b963d02655d1842af89b4c87b085f3b56c58ad98fa00292928cc81b97adac4d2a43f997600cc27043b105b2a98cd7e81982d05348beba51cd66a62c3b998b89c1340b305b0af19d9b1abc3177341aae00466ab0ddb32d7878d44449988c826a944cc13639b825e3ae8d4ab415af35abb02d7e6406302ca851f1651b294938c417ad8a9cd988bebb705733eb198662137d251cca83b1736bc59384eb08f6aa53c11c0b31bcb4e66328805e9d8e1c4c05b324f5a4b5168d913836f1a8c05b565f1287c1a0f9ae4b253c1b80 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p11 : Block 1 [1,1] 1 :=
  certifyBlock 0x6915f364cbc6630876a320a91ea52c3595928c7ea10b894bc2a1afb9736f6a7c16b39065ac00cac445299dacf1298670883de62ef30065046ace6498b250b53f61c1babc2a58b371dda119bec0659c0b83aad3cc52e955844e76452ac6c0368f529bb2de68c1155a3634ac42c6cc1664b16e6adde302a06f10765359abb1198c01a63168d2c1eba4fd15cd66858b907842c9800edb97ad6431a9a93906c0c51efb40b53bac955677681912266d082f0459b6a6b72368c156c027134c055f1a9a2ec94ee6d3e3d80c01107a90b55258da7b23a374ce2c5c425ead32264ac7099c3837198c001bedc1a327c6e5b95c006b0ea105af04af46a5a765a033906b08a45b12a712b41e2e6154fd8e0c01ad5b0b6f66b96ee835ec07100a107a90bb2bc995a557634b02ae81015cfb4ea5acf98ccd27036984285af1b8c68fdc56708cddaa0270444e8c0e5f2283b255823499efc6bc953b126c6b89a30779f63cb148b715cb66cc056af07690a9c0b83696c6bc089795419b8c8f0e9084459ceb41ad8f8e1e353450b4b864565efae7c1a379043900a85bacbac54d990639de2cc1d8f2870e9a94353da8ba5e1904c90b02f0f2ad6bb16adc051f95e3b00bca044b133d76366b1880a44065d2a1eeb526b566a2f7898d8312c1f31ae5ab3ac650157eafb6306712ac40459b8cd30ce78965f53ca1ad0f2597b8ca52cc367a0550a89b0aadc56b4b6a7c0e644077b25bea003 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p12 : Block 1 [1,2] 2 :=
  certifyBlock 0xaad55a4b68c55240473b3989bebbd8531b359596a03b204440dcea5ef58e427b1a0f9ae407102ab45a56a33666c98543de41d1b4a16b5d8b68aac3cbe60095926405cc7bab42c6b1dc4b593f6940a811c34abbb3265634a9990d0c83301efb29cf050a4586b7856940ae70835edbecb99951e832b6050ae7004b129ebcd86882625763e542d0315ac9cdd174e489ae23148a40c41b2fad19d9c3668eded0c502a044b11af22af8d661ad4d942b87270a9ac933098d99e4e0edd1942a015efadac07b0e8f993637128004559134e9699a3d53e022f49c1a88baacd7d1262d6560229f0d433055f0b166ad384e4396a06b3e7031633bb05c96af0a3e4446cd2b140b5239a4e99486219f7ab62ccc435eec0b66cbc56a4076b712a7003b97b5199ac390f8ccf9009c824156abd495a429099da7de62f2303b5738b6b1be5670067daa0c012c5573e96319590bad07900ac8aac62a656c488c98ad5f5ce53b4106c5635ac27bc4959dcbb0302ab81a90b95259ce7e16a0cdcd3c6c6b4ac45741a20ee629559360e99edad035ab313d7e6e8c1da502a107 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p13 : Block 1 [1,3] 3 :=
  certifyBlock 0x5ac68e2f5bcd8705250b2a831e8a593f3326c7653a895a0b34ab81b9634f330dda9398c0ab1ac50475ac9f2c1820b5c58b35262ad0316513b56a6b62c170f84e9d0506ab1735a40bbe4bb98f617102a1c1b11632b5995a081d64d8aacec075ac60b366ca26a1e55cca1c0bb1597b2f9cbc5a13994ab40c2e043551a142a4358c338b7167ac902cba846dd9991857a5d2973a40087ad05da32a46fe64b81da700316db2e459d241d7696ae5d733c31aa66960d6afd9152e8c04e5a0cc32c565ccc0b1da8f9b81aa502fb4446bbb04e55c4ab95153e7b060b2bb39dad256195cc0c0926a4b072c57c1ab2f9c58f93762812c0b84b149cece56af5e263606b344029aaead6b1062567a4804eda71043b163d1baadda979043b4bc27004a5ac4dc199a40b38d6dca32e147c14a665af35a6758f80a52cc071670b4fa9115adae8f702b1c112c591352a26d173e5038cd0ba90eab7254f669e036a25aa10ea2bcc75acc11287dda8f936e92b06f14062dab22c83b98b6a50445d07b006333cbc576a2b99d722a6b0126dc1634e66fb17e8390006b9eac4566f4ee2f768c5788b4d89c281076909cdb991485e18e94f6ac4cac5f036a6afb058f9bb6441ac70044d0a2f636959343d0404ca67aae5aab26412d794e35f846b382169c56c1a28b16f919ded06c9c0b8346c3af6a5d99ca35f8a811f0202ad53e65d9ca34ee8b8107b30148c6c3af6901769395eda81ac01c3 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p18 : Block 1 [1,8] 8 :=
  certifyBlock 0xa5869538ac770f0922a26334045551b2999adb06425380449732af65636a32f95ac232f7c44027b81b129eb4656b6670d4090d182a4ababa15cd6319441600df20e7ab05ad3da9d0c6b159dc192ca80b83ada3ed2b19b6840613d6c24522e62f6b33896728b0c465369cb0ec5905cfc6b15a939b63067280bac56b64d631684c21a43980d2a1eea6bc179c86a3d713d60a6d0c045b8f5eac59b256ad076af00c0107a6e44dd1795aad990f0330f01aab6ab9a591d485c262316b9c4cf05f0a8bc593846af8f6b6504702ca99373bc8c96b2791542e2c50b1558b742b38d9dc48961a794c031b2ead6650c44e8d5c3967aaf001aed48e6349ac5da153ab59c80a94f13a96726086ad843d0fd67a845d1b16ac7b9a3798c0930aaf0454acc6dc2561a0d79cf2f602ea4a56c5192af95ae2b8b79d124006e5eb42ab59b96e8f04392c9c0c45612bf12d55c3a300ac9a93b316a5eccd0d291a26440388e52ce2afb573b16b096ae6312bd8c3c01c1b583ebcce979880c37448281b03ad3bec5f1916e6d628001b89286bd642bc599c5ead5c090caae043baa4edd99685278544dcb9a8c825ac5cdad8644880c231f52a6cefb6b58c68fc67bb95c09300ea141a983ccc136a2e55043a65d2e02bb53627c99bda9b1940d0a10132ec6b58d64ab9a8f0b3706502f1c4aed5ccc65d9a067d153caa300c0599b32a4b5778ef63416628dc01656a8f2f116dea45e33309c1b80 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p20 : Block 2 [2,0] 0 :=
  certifyBlock 0xad9c8d39090662cbd1d691409eab3035adb3219898d40066a6f2c3ad73b16ad9f0919bd6a810c016c529b9abccd655ea62406dcc80874696ad3b6be20cbe15a8c172a065afb51bac5da17986302b42a1c4bdaaedc245c508157652a306a71a914b361a950e478a6dc0d2f2c4b563916aa96b6633f7b30027044bd49eec1890b5c2c96b263480295b2b4e9978c7ea22b8d51a4c204597b6abab3da93906344cc059c0b1060dcef8e6652d64536b8a141a514b59c86b63988ac0c6b6f16bb97b516acc058f9ad69003ca9c15283703b36553c19ab0319ccab2caf5503498f78b858ba2e32a1475b1b4eb2fdda95906300b42a9c44aea94409e368af9b71ccb4b140ad3becd5ae050598e7468089c065eac2ec599c56adbd68cb00112c5f0b359ae68b0d3e3690020526ac6b66cc186970420ea9b2d4da45ad7b16c591ed6ae941aa43c30304d864c36f9625fad839aad270044aeb2960b6aa642433b761a8171590b7166b1da3e387732502ab8446c3afd19ce58965f50ed2041f2473aa62dad973588c012eb27c815d1b5ac2b96e9398d628c02f047 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p21 : Block 2 [2,1] 1 :=
  certifyBlock 0xa58b4e5915770eb0a5432aa61ef67238b9a88f7e980473293f016aaee59ab2f44766d8f702442a141bed55a325b995b0880dc8ccba4a515b526ac9a3140e0f92ecf12415ef42ac6795a5b9324b6b00e043b1aacdbf4604cb155696ab872015184e6276a9a0f5e4b3253a8b6f5ef5aa2ed41ac590630249c5bac651b174b6684ac34e59ead02a305ec35a9d0939d80578a050b31a95ec5ab66abed6a304e125c07c40b13a0dd329d869990b4360ee16a4eeada4b5158880e41908c0ac6f5eec1a9d1aa5359936300aef043aee5f3c199835169353083ed1f2459ccd6a5c0ce000a3d4faae2f2b565f13b095a1199e32ab06f02cad4c6f32a91259a3a3075368c056b1352c286220f7d41936b8c246af13d6667c2d6855ec8c0a81b844d0af2bb16649d753632d005a4a650b6fda46b80c5013226d272ecb97aac671ad0684056b659ef003b9640d5e66436910b8a34cafa6b6133a855a9ab044d900f4b27cad5ef59aaad1ce93986b94c400c43cadbe95ce5a60c0e44d0ca2b147b313f0664a780b78ce281d082c7b2a42dc59dcf6a5b96064ac01c3aacd0d3d0696df2e03b8b9a82414f1bd2da5687058880dca1a9bac597b6ac2731a8f990eaf13c1140b1064da8f8d88ba044d86a6ea05b6952e6b5bd8053e67302c85c46b57c0e68b956bd9b018e702ac44ad0373c58999d2a5c5d8eb291015293f0c99158e8e127073acda2ab57bb129932f6a3056970ac09c4 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p22 : Block 2 [2,2] 2 :=
  certifyBlock 0xb32654b8f1d85c0963a732c2ab052ece7b176620dada80653c91b05f0bab6a7bd6b1904d8c012ac4556ec99b641daae2465033bc3189b9aa729682d9d4f60cdd198a030b515ee419a9a3e3064dab02716caee5ed2b59144d9d91b272300c6a7044cd6b6a338461408d9af9eab6bc0e651bf76a505692c2809c3ad7b9acca9186710b05089afa45a5a5902b164d1ec8785253f3bab597bb12d9bc76a384c94012ab70af0b0d52e8da093daa45222fa41bb04af61a462979056009b262edad6c0d68f9f1663977aac00e044511a4bca55c8693bb80260f0aadb174b39c85a2d58c2394a10026faf13d6b27ddab59ba306a4001056add0c5f2ba60f856703328416b4e8a8c6b595926f8f8092ba72c4b97bea6ad445b198760d0ae70044eab14c9ad795870e4def98b141bd89cd665684b03c94ad1d660aab6b5b166a42e6855c092c0ef9c169744cc36958b818b5a4312a1ebc18ae93af8d9085854dd1b73304c6a5af4199e568edcb8ec001b4446e5f3c1a927600d362cd3e90b266d6b394c606563068902ab2bc9bac5dac6dac5bd9856a83c00107 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p23 : Block 2 [2,3] 3 :=
  certifyBlock 0xc12ad8651385883500de4ce8b2f5af4da987e19b2a3699403b40b05efacc6b1b968d992d0251ca070af056f6256868430b3472b04a0a5f2531a8c94eaf85b0b4f083a095b1b8c36fdda95986302b42a1c4bd162d2a465aceb9f7b364052424eb399c14b1a5c28f816da46a2f5d0bacc6d1da59986302bbea105a9364d4a46b852f1779a8ac21e9b94ae9b0a6a25c1478c253e8107b6b58e6b1be4b395e58d000a1c156ab992e4b17bf68d2027148c4966c3a8d16e1aaf12a49901cd06f5ebc162b1bda159864b270ce02d4aeb15258d9aaa7af74cda05c024e8b9928f5d8c028d5276b27aedc6a58f670b856a45cc8c1ae702db17428be5692844e63ab534e1c0a56633c1a919b540e5dee0720875ed58e6a7b2f95986a1302c0c43a5a3afcf05e66419e4dad20a303a713d09cacd9ad4325d8198d22ebedaf1399dd06a30563249ea005592be72d94ee07791402daa8c4356e3e7d2d6396935e9090a2c0f259740cc67b9a9590632e4bea02d690a0dcf1e146762c29b52aeb035193cb957b766210f54e99ec230c5742c68bba4b598d6001bea9c5aac4d42dae36c77483ba6347a01511ab096cdc369891504236ba2ec17adac6fb2711985636a0c0b85a904694935380d597706c988b6b473592d59b23b57240934a2e2c6bd6391aacdda9198c0b6b427141b31b4b4e66348805e9d88b8a0c5aaea52b245b95fa4434e62c222db305ea39946d6a50768eb3e7004 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p30 : Block 3 [3,0] 0 :=
  certifyBlock 0xad9c8d3aa546c705080a49e9b055283b5cf0177656e113660e72ec590b0f977b5a6630044c89abcaa669b50cd66a712a8f7452b3408545765a9f2405e21a82ce6d2d2446a8350ca5b2a6765e300f1b3ac4a9a3b22e4c5562f8f7b364072425325563b01e586647708dcefa00c906a62f6663bea5ed028333105b129eecd8508c1a5690652ef1aab969f22c8dcf6a3500d6536ab0249acebb4f5a3ab95e4006b30205ad16322a5c15666537336b4ea4356c519d8735a8429b20e52e9bf15b0a0c5cf99aab9cad4e502b0c45ae3d943314656a9272f4c8ca71c3336868e199de402314c9e92f1b286b04b3643beb5e4d85346a80496be92d5bb98b81b746c28416d551b90259962ea1cb632d3c01eab304a6bd791a5b92034eda80ac5a98c6e2f35c9e928b404fc281836ae674c9816c1815ea90faf322d693aacca4343599de63e503022b56b6546083620fa9f73b39a9bc5b90ad29ad54c1d4880db1aa8243cb0ccb59ab63ab95e400f1ac205aac3b09473d59b9d924eda09100bd8b99d0d562e81913976c480c94f0666a0a91a5cccadda500bbc3 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p31 : Block 3 [3,1] 1 :=
  certifyBlock 0x5119d8b50d9a8ab980dc1149ba852a9f24cb6a5e64e313100420ed5a86b22a5b13b59dc43eb9b00c066d4a8325d6f870893dc628e1c0c1aaeec98225dd504434fab3c496b264cc243c3b565e6a85033a2b4ebb5629a8e6d05e4fd499ce2314533a6665d5a0ea938d89068bc7beb666c2d59a5c8023332173a844d7b1a376444ad58a5a40d2a1b0a563b15f0368eb802348fb02cc14edbe659765ac0302aa2b12cc855713ecaa4653ad45f802ea01a46ae840d64cce3dfa902bd11c0c85b1a41997392dbd6dca0e620bc80c19bcc258ca7aa3a15d8e2c5c42b95358c4866beb4065ca6cca109bd7a99c9ab435809262253332f0b174aba4ac76655610948ba702f5d23f19ad628e800634f6087a6bb3266b98a8da5f6c0da0f133140aacc4dc2419751a9ebd4e028241b94ae7319de50f8d91cc6369108aa868bd9036f663de44c598cc8060f48ec665f59018eb1f4273a88b943f5647ce4dd8a2cd839802c5c99a8c95abc35eb910da6ccd200b105b22f76668b1138285d0826dbd641a2b1969079d0e4e70f2a04bd9ca629a92c583dcd425a332c0a58b322f3355e970f63a5c0712ab90551256cb90d896a366d2f0abcb068cbe46435a55eb00d1b3a2a551ba948f9590ba9e3d86048aac56faae252cf762540bdb4340a03c9958bb5a905c005ea3e6a33b03c19b6f2729945c0915dab1cac4266d4a6c55ac4ea30364cf068c02693a3295666bbe6b3700428d0f0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p32 : Block 3 [3,2] 2 :=
  certifyBlock 0x4d76542b1b24c034a6da72ee029bedcd0588b190e1614971aae246bd2b26d9a4234d9dea004345a2b551a30957c986b9524af63c1a83a9458e5cb9a468556f8f0ceda426abc99364bc3c165c8b250331aa46c3b396f994ad9a384011c9a82baa5276b6cd91184b74689690066a8ab034f58366c5e49b2033ac5b29b72696298642bc396b98e1f1ada3904f15e2da16353740e6bc75abccf95a22364a5c4c2d9acc80a6cc6f2e519a4e263536a02e107c285ae4725d9893e09d65300bca4ed6a6d8c3e55d9024a32283af050fc1994c5e70f6464029d73a88bdaad05978c5e6232d4729b31c869067394fb08ad6de3026a8dc84496bcd5f1663eb8c04d082ae26b59a46d5482f38426298e5ab21eebf266ba0c91a580437ce5a8d183a6c3d4c9ae3667314138b9b10ea66da713241d049a5c10e8973baa4a8593c1a92ab79de33c630016b66d3dab8b9780a3c119c006ca04aadaf05f39a4680d6c21104e245ab2597c2431ab79943ccfa062c0b10373c5a9194a9d05dee3ca0eb52d64c3d78f66a10b84eb126a704eba19424bda5f61631ad2acc80 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p33 : Block 3 [3,3] 3 :=
  certifyBlock 0xa58c8d64cc65383022981ceb22ab19a713e4e16b81dd4435a882c55b3b173d091aa99166032b43a2bbec41a465b948480b79322ed1874f156e976d08b178894013eac844b36a635692cc395e302828bbc54b062dbda8c5d31aa4d4b1ce24656cc272f4dc462358d94e0af1a9c99cd0b5a983aab5e4d8f00ca05498653aa41f1c150773a8982b6b5163af96ce19b645521c1af3a094f0aacd9a90f6405e31a8345cab62ecafaa41da5d446c4f6141a6b6729ceb18684556de39a806d2b1b106abbd68e85d900dcc59b2a84a99caf266c6551593830e1cdc00b96d266704974f80e49cf2ccab1c9a3d32a58ec599de400d9b022bbec56bc25299482a16c46367a44bf356e31a162af95e3c901091aab13c17b6459abd902b0f2146a2ab10b56ba4d57641ceb52a9c5202a7346abb55856a15c04ab2301ec5a8cd7c0d91abd9166032a8c0eb4e83713199b4898100c05a87a72be85706ab4f95e4e0794ec49283aad650c9aac55805e498fb33a03c96a0dc341989f1dd30a90c416bb683cbd6765ac4e064c25d0c0c9bd0c979b365aaa3308da502d2c4ad8c53bb7d096418a43361c8c83568350a59b98c53dc3aa52ecc86c973ccc2459ab59023cc6a2b16a4ab3d45642588bac370689ac005a593da3ab978b574769ccc34106a93b5059a98f640de396810ccab4ac5cbd3191a4e3ab8d88bcd1c2656ceb3c78d8b01a24c8e989c40bd3ab05b78daad912d9b220c140 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p38 : Block 3 [3,8] 8 :=
  certifyBlock 0xa526b32f090d1ae865c403031eaaed469d32d66d835c494730e088c90ceb59ab43ab95e402f98c205bed41360c9b25c58d6c75284ba9ad13b3567486e70163524368bc2cb064c95ad83b6b5cf2a6033a04ad162c2af8da501e77949b4ec075abbd84498d942d077d6632e0a8b1ab59daf2e35c01284e5286cb049366d4498f8aef884386a2a1f05accce9f26b56419b70a54092e8b1a40bb6ada36405cfce8984c85a71bb02d56666a306c947d0d204baabcd5dac36642ac18e6d093086ab3702a4be35f94b64c59ac200c2b36e95a933519ab83c11e908652daf05e4298d8584f9b5389cc0ab242c5b799a64090b168373bc3529b68398d655dada304f9c21b1c17626ba75446833322f696ac405a8cccbe5ada6434b798d03012aaed3b2524645c5a9d3d89328c024d9a2f55a8f61aae2202724cc444f0a2b5af8da66c17703210d1aa511bea5ce643d989002ed9f3b3261356a6b698486e4b72650cbb705b26aca253ca640937ccd9832f0ca93cc68e973de3478a00d01187c15be7298662685dad3b4100a72bd9426b5a9055cb4b6b280330eaa70d0d3e75f2db354330098816abd19f330e5f88c6896d01368c89493aa6d9a363c19dcb16f02ca045513a96243738ba9e3d80048ac5af1a176738c6682b7442ed44245aa8417c8cd9a66b163026373bc4b4f5ee9716049b9ab54c83090ebb535152ecbd6e70863dc6388a4aa9258cb778da4f99100089abbc5 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p80 : Block 8 [8,0] 0 :=
  certifyBlock 0xa586b338a3d90f0922df232806db96615b4ace6ac08b744912c16fc28b53549dda101611af698caafad749a32dd65648da32a6bb41c4568b4bb176842798c14b69b0a85beb61ab0954d8705b1dcacc41a8a50b0dcf19a4501612dc21cbbeab6f45ad77427600884ca828b06e4eb5e6335c566af93822904dc0aaed550b0a912dda891948cef18756f629d19dda062d8c3403a7af24da5eb42446862f181da9d4daacaf0bac5088c5611a93d92b47a425aec59293e2387a5729002462ef6935e6329b55931e362900682ef5283d23951678b79b8b502730eabb2ad1316619ead06418fa88ce94d8b7158b19a869937290d48b2f4d0ba94b73368a52f8375188bc75f2acfc07e1a8c19a4389371a00c2d691bd81a8844dd5d8c26bccaad8b323dad3924188d476c28183b5846e99ad4906f5a302a1cbb30a56b3354a68d908e11de63c1af04eda3448f68415588adac069aeea57ceb49a176e1944290f1aabb0b1845a2e4415229b56dc19b3aafa9036fc665e5e19536b012041eb55a530ba65f906f9769072cda805d3c5ab09988844635bf62cdab0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p81 : Block 8 [8,1] 1 :=
  certifyBlock 0x4d45ee33549a92b8700b6a031ef5af6b4c4790ccc90ee95018ba2d5edc7340a19a869e15936bcb3085a9568bd8c86dc389394c12dc0a4aa373d8e92633a5e3bd0ac1140c13a8c624d5a981d8bdcd3e827149aacdc34997671d64daa1ce2024589d7bcad449690933369a802bc28b58d496ac3c45c14769b32abb11674a906845d5166da7aee029b976b3308539901d722e5c0626a696c6b54a1ad8695f8110a3332f4f1bac6729ed5e291000b0cabc9c6cd30ccd19887914090fc892c3b2f691d495e88705b8acdcc418a46d5f3bd991ab00415da7b890b2b1aa1044a2c4677ba7d81a6dbc3a6b5502b16b64ef624dcd181b28ad2b9a46d90887857050c1af1e9c4f9f5ada9990c4036401a6c2ada5ac6d5aa4cf92be15dc11883304dabb2b599b19c063642a20ba43b133d05488f6eb7ae498e28702da55a8dcd621ae013e4dd09ab33160fc2ac599880cd014967273b32bd1a993488dae21d37bb60092c4a6d55760a41a92bc68d8c181cefcaec692a45b3641182d270c816d4699eac33e0fe63495d8214b0065efb66d586ac131296401233ae9aacd0d3da3b54f888397624bc84457bb26ad5449960f8034be72abc1661aac918f86a5f5a2c344cf16533d7b961b88b5951ac0d27b446705b3297e249cb0059b43f10e95ad68ca0bdf0871615bc6cca129aac3b06b15e50799150ed2c6232a96cae2e6d270574f1bc0129142bd3566a36b5ae319372902c1309 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p82 : Block 8 [8,2] 2 :=
  certifyBlock 0x651b173568c4afa8a59c0d091b0ab06af56b957646ce322e3341c4593c6c5e919a86a3781353cbc28c2da122e4cd85e252cd453e90435939f0d26625e57c8f8ea00e2c15ada982cfdda848195c2ca44cf1af1b1595a5c3519db83eda0ab80a57458acc9128f358702d9a816eb285733f66ad1aa624dd02c1c49bd2b93a6d518655880deb1a8c0ac555982e8cd78c098cd253eda845e8473d4999a32b63093604d2afa91b8cb749a455a8f6acf005202c2868cb6fd366215d3a852c60f15ed45a33598886960b436cea12f516370a2c5e70c4e0f9a9381c6aa6b398d171e3e5ada444d94ac80b155daae421062f271d8d981cea496c692d04e3eb5dcfd2736e180bd45519c867761a02692e16ba70a555cca0b6933c1938db098dc6a670b3198d605e97cf63802670ea65268cab1953621d6d0369ceac35a857162b18c6af4e4dc1b6ac09697b8f2a4c38341968c8c9821eb552b6bba5db36a3dc03243c824a5a8c6b54f19ae304e4dea341329b0f5f095ac448b9535aad1c92c0b555e8ce46b11b29d402504ea83be85735899ad6815f81302f132a (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p83 : Block 8 [8,3] 3 :=
  certifyBlock 0xad4c8e65190562c8f00b6a801e8b73c4b9709196a21b20cf234280b2f466cea5566845f82012edc29654b9acca92cc088d1de536f180b5a3f1324d8362ad2e9909cb2055ed47340a99a869e359363cb3084aab0d525d5a848d93dc9ac6bc366a46b4d5da6c2f00192720c16d6afc6c2b698d844615dd0cc826bb3264f608962554183db32e7aaea50aa8db44586572e406e3e702d4dab26c11dc992f6153760682aba71a302e6c9a5d43424ec9c1a83c6ea13d19686b655c042ad4c129bda569298ccd8705c89363311ab46cbb04da995bc05e9d8da0a0b24d0c9760d8e6afa524bc9a8816c5eda9333525a8705b8c4f9842e8b12b6b60f6b66618c0a884341f166e53269716daa39a82c0109c6f6adc662efcd66305c1909d4832a4acc6d2da8e76753c653626e22a4e963231a444ab95a3967ac00ad5ad469ae469356fe30dca981308628371395646901dec950caf0ebbb368d5665c8aa1d94011169cb0bd86a95f528d8709162c6231cecbd1a92c2b9790b690c3800c726dad9375c34916bd78f84c6b8c141a5356b63618c6b15e4a8dbc1c28a57d2e99a1f6c93e010a53680c4b6a52ba366ae6415d210fc03ce9b16c5729841a869984235acdcef672b946088c5355050db39a9becbd54a629094bc615c8bb6369b00beb47363629a870915dcd18826cb19cad6b01684c05f89abb8a1c24aa45396c65aaf70b83e8380a6db28551bd66931b05f890906ab6b (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p88 : Block 8 [8,8] 8 :=
  certifyBlock 0x592ae8654385e30d649813099edaaf694d49344846c338e720e1725afaa6cf524c6ab5f8401371128ad4a8e6a5cacdc262304d12826f668beb5f56310b0d9402a94e183a6b558311dc8681116c2d9aacefaacbb25091a4600cd694fb470f1b3252a9b55849ebe2314e409001c2b68c569def871e16233344286b11a2dd509595c0263067282aeebea529bb68f25465f89cd405004c18a912e4dda181315daf368ce9556ca966e6a6b01937b510c722aad93b2aac35a8463c2da94319c3beb44d4246b3569e16dc122ab06a99c8cc5a9e54f59362ce3c9c00af0399692d26b010034e59e9b4abd646bc241b56885f82b3341a6cbd79da3315a5cd5600d2d9a82444f15ec9922ee6848c00a7bf4a0abe857328b5da901db8c0d98c2714b0b162ee99a97560fdc9b68107c123eb5a66b10acd6406534a9c3c2b6b12a42763c1615dedccc1a8b9642a2d55c3a130b8967c8cc6d49ace9655d8662f86bdd10aaa005e860dbd619ab30115c6906aceb4963eb5f1cf99f8565380d04b0357242a9496a40abb963ec980071bd3b1aa24375e30456dc92c1a86a95c0dbf76366621743801f1a03a90ad46b62678ef601ba5c4d002c2d6b15e4193aef6352b604826c56d6542ef1a48baa510732a702ca593b2af395a92cbf809018d1c16ada902e4cd6329e15dcfa01c46a90c8b971995cd9dce0c83291efbec60ed513595abdc04289b39caa5354d3f619a46a624dc1a2bc2c (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem all3 : ∀ a b, Letter a → Letter b → OK a b → Block a [a,b] b := by
  intro a b ha hb ab
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact p00
  · exact p01
  · exact p02
  · exact (ab.1 rfl rfl).elim
  · exact p08
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p18
  · exact p20
  · exact p21
  · exact p22
  · exact p23
  · exact (ab.2 rfl rfl).elim
  · exact p30
  · exact p31
  · exact p32
  · exact p33
  · exact p38
  · exact p80
  · exact p81
  · exact p82
  · exact p83
  · exact p88

theorem data3 : BridgeData hub :=
  fun a b c z ha hb hc hz ab bc cz => all3 a b ha hb ab c z hc hz bc cz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p000 : Block 0 [0,0,0] 0 :=
  certifyBlock 0x5ac40d6543b78831e4d7296b22fcac34e5f56299818804f69c5c48c59a4bb27623ea4d8a345380cc6b705dab3116e6632a4d8b02f1c1bd2ba84569191ab633ded2a7240b1360bc77aa26520049b50e8b45568a8dc339d9ea25f10cc12e0465abbb16ac3c49795e3b702801c14b0acdbd9971848577a42b87106c33b4e2a7662d21e00251c8b0c6be84676509a4eb72b84cb342b015aeb316ab9d064f0770250eab44b129eb3a5c595b85640489ad00abecd186a6b45887cb74d012a043b6acd93a5a5a0778ac203d042c75aac2d6acba5479de304b3c01c44ad3eccf08e665663510bb85a42a5268ddb1a049f83952cc9af16ab135b2bed6460ba5c3950a2a1e95ed3ecc6b15a5b98ee010aa71015a8c0d24a4d7d6291402ec85b31c17d262959386498f222c04dac0c99b6a5e4bc5d98015403d291ae5aa5ee64f1ebea3b64b11001170696a32c376540c09381f52ae26d6975273288f0605076984d6d26aa59a2a3f045713a4d4da50321abb573d642a95abb99012f19c302cbaa58dcf0e0b6510f594c987c82b0f4ceda66155c0e63374aa82f15d9a983483a3e96d24a6c007c6b46c59a2edc24bd9de50019cab83651b2937650f0b59689002ae1ebc33a8bbd29220d8e7544e04da45b93d276a4998348e770652cc02fbaa5dac4d1ef66396cd8bc01100b0fc9595ac590b35f89ad1cab80b945d8b0d1d5843da6a3026f2b2a51cd59c8e236b430190f2c0aaebebc16b11ddab5990006a0c5b87 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p001 : Block 0 [0,0,1] 1 :=
  certifyBlock 0x5199f33b09055e98d20b6a8006bbe9cd15b2a18bb95c706c34402b46dd302d68d85425f3068329cafc5640c66794eeaf5e3a80ac112dbd79ebc0c692103d562a5368bb15ea3cbdb11a3858d65340c2e107ad9bb4a10e276960f598904dc42bec39a45916b9305eddaa02704349abaccef64587163642dac60c7b2e54d2516635b80520a7af4c2a6b05cbbd88f936116720ad4cbb1b963da3309f1663077aa52c012d6b2a0c46f1e25d4da316a2e9030af2d192b3689883978d84346c48bd8a0b6a466e303dd1975c811a9b2f5da36ab910d9936ac0c27141b31a0d64e4e65e2538d672702c452a5cc387b784e1e76a6b3c2c05b56b106b7265058cce9280eb1b1b5059a2ef96ee63b3791100a1c1c2dbd5266c595235ebd88b0a10146bd12c09cd5661e00dc53e8b82b9647525995a5e7bc1c2812bc805ec396c07ada8f992dab13c0141aed49368a9b65e18f0535b0800755849abf79a80f9bb3905371280b1439936816bd972a44f5be91f05b1acc66f150ea35cd9019eab80ab0b6f5091a44da8d2d6c20b171b51a2e2b4959046e121cfc0cce9b526719d5423eb810a98f2c0a2cbd742eab115ad998ec0272c1b444ef34e5d99e3b3610098bd682b1b293e8290562e04e763519b30c7beb6915cee24848da334ad32085c56a8f6b09c4b19de336b06e0056ad3e9ccee23540dd0d2ca0108756c4a73f6a795e3e062c1aad0884ec6ab407e23ba64779363c8240b11bcb690de466e8edda704a0054efb2e98d5f95385440762a7a43a9aacdd4c162b99dc3267c84a015e8bacbf5656121e29d052cd1805ac3ebb99970e835ed46706a0046933f4296c198b5971043aeea04c3335898e5f5e56901140a4ba324ed5a7257be2ea3532b8404c1b0b715ac427dda0d92ee92a02f045c2e5ef958183cd592bd8a1ed2094d0366ca7d94e98e55a0326fa81a5065aa0b1d3de190036ad32b05b6f59aad1b308f95c116700ab84 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p002 : Block 0 [0,0,2] 2 :=
  certifyBlock 0x66dccc48b9715648873c6d08aaeb983f4c6567668085390dd6918a5e9c6635a3e7302b93d80a0aaf0c16b2fc4adda8d9381940ac712d62e44daa44d7af98f4427bc8049b2e4594d4238697867a7643212a46868c4183478e1deea4b134aafb6fb0e419dd16a3076aa5ac01c44abb95958c43b399294cd1cac02aeea344336561989ea3c0941329b6a68bb90e369190149ccce9046bd6ad1687c2e8d9de5b0400ab41aedc5368aba55c4630b0f9c8029b583ecd118c46754a5dd09a808acac5ce693a75096ac03e6d272b05b1ace407dda8d9be4b2a00116d4daaf22af624d17d5696d26e201c285193491a48b15cc06b94eceaaaea736776a2348e011252ccbc6b6ac1668cbb1643977ac13e7004614370a194e70f700f969d4cc6ba5739063668dd598a4168af4c465a868dbd83b10a406a94cc331e95b0b2fc4adda8d9b419002c5b874edbd46b7304ba3e494752ab170591bd2688970520e43926b0ab47beca0e94d1b76625b8109c4a1ebaeda963993f1ea4dcc950067003673b0dbe72d5dd2e044762a81695199ccbc94f88978c04aad66a0562ad29319ae36b7c840703681425aa3716b0b25bd9de31002ee0476723973718c55a1935200d09bec62841ace63d7e678d4d84af1302b6b60c3e6295859023c84cf10aebb0a966719e4e8c5cdac506f003aedc8cc59983610a05dae3c9a82babb6f6364cc09a500a90a66a03c5753268b9439335b8d6634a1ee5cf5aa68cbabe63064b50027171 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p008 : Block 0 [0,0,8] 8 :=
  certifyBlock 0xc194ae2d4906b6ccd10a994322ab70bb1296dda1050554abd273286a8c952b69c33594c1de5a44babc16a9166cbda0ed9370652c0b87bd442e6b19125ebaa3075cc8307b5254ca348f74ee05694f026131c585356a7ba60b95c8bcd27002b5ef58bbb01da919b0097106ab434ab60dcd9bda971d77b2620e243b514ee41a1978eb02c0b496726fc15cf16a7163846dcdd8ab822c8c2d5aa3afdda91906c0f12e7140b18457b88962c019c33f39a9004a71bf4a26673602b361d02cd00ab5049accbe0f9055f1da828ca6eb4f58cc11dda0d9901ae59eab8056e3f3664317ae24a51f6d0ac49be84d738b578671863327c82b46b996b5b278c6098077265bc812db2a5ebb8fc5ad990ed9301c0045c19b2f2656325364d52cea2dc40610ccf64a47586d5e35270acbb25115cc5a68f9161e2b250ab2b80b5642ead93e7ea35c0c6ca81105bed9d0458b92a028d3de5b0918aaf1bcdc365076418958c038acacbec68b566e250b95d0a2d1011eeb2a5cbbb045ad9996d044be7003af03af5251da857ce8d89b46303c2a4cf6319d9de95160351a80ec6549cc3eb583ea2375a11132aae5b0a9a30fc641795e3b4b9c0b814d6c0bc59988682b8fb67d41b2ab91acc4a56b692d500dcf0e92a862ca8bd6440d8b9dd44450680efad6c2d4599c5eaf5e3a8c06e100ca9399ab46b30c6578ac0a0416db905a9b28cd83400644b41672efc5ad2c9881764a35f89cb38112fc6c58b66ab8f6a3dc0b65c011c4cafb5399a5c58780f50b624ba046b19ee558b681305e2d0b006cc54efa675c8c1987aace002285cac5adc2c68fae58f9dce440a811c46723af2e44475b38a6200d29b45bf2b989731da12cb63510d46241a5ac532e7dd0095e239ad3b2100b963eac27dda359064b31ac3005ab1b8c2726199901f64edbc522b52cc193521b83888779119e9ac25ac3b13e7174ea15d324bd6ab465ab351b10dda8f990e065aaf1c0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p010 : Block 0 [0,1,0] 0 :=
  certifyBlock 0xad8c906493e55ec027d640b422a5ef9e9355179cd88f4428180b82b139d62993f8ea23a8d03d4dc456703ab68d5e53ec064d80aa7c43aedc5368c906843630d25b880075e8b30d739f666300f24218dc85aaf6305c8976e8356b98124dc405ec35ac2b94fe63ba7d9100a0444f062cb99196d2f8ebdd2b4a14746a6122e51b9684de342ea01a6db0fc1a2f7619ba1242b74c48c8358fc1a2e7c64359de306ca85b80bec550625bb3642a23c529c918062d431ce75c3e969a4bcc3b4049bd1550a59163e2ddc690128ccabbac41667116dea35ea90b06f1c0ad0bac5251f6653635a6620abc151aaedd8c1623d0e559b2aa70c44ad5736873a4e742f894fb2a2025cfc0cb59bb66a406302b9cac4552e3d9a26327044e25cd026b0eacab9f1b746846613384c3140a86a91a6ea0f6b3e56378086ac1b055eb36fc59bb66a406314ca87030b333b25c996f646c38340a880aba6ec354f11580a859204d9eab03c5ad3098d2640795f520b38abec5acc0e68b9713f95e302706ab44c97b2ecd06950ebe01936347a424a8bb43671585660d3ab62c4c29aa8ccb55819a0f9b64dd1c8c02e66f5ab6919ee32307794a100b70551a142938f8ca41773cc9ae02bc996b1326dc5b569130752a82f0511a99d90ac3878542b06267caf5b0b5166b1e4eae5e300caaf141aed5cc6af9340794d5989bb020262bc999aed0724254c91106ab70597434a47aa8ea1e754ce2c212dc115cb6acbe5664b80d8a067b43 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p011 : Block 0 [0,1,1] 1 :=
  certifyBlock 0x5b19ee2d04a312c4e2d4116da46ab0353dae3f86b752546c1322c3650a4b48d1e2ea19b60333aca84b70b9aad1be45b95c1b0502a1c3be955a331ad48430b63929adc075935f5b32a0367a9d404ebc6aad4d8b4f697d43e448a5aa8030c87b97ad6c07b1a0d9b64ab1bc1140b2a3f2b998e608443650b028271aadc18d8c6849d9542def232b86692356b2962a8c00b7cef1a7170b505acab1dda91906e2c59ef003b13a14449959c004a6d83127aaeb1aa752c8b90cb95f846f10a1ad6123cc987676a378c0a652f31305aeaefa99150ea35edc4c9c1100a51b99d26cd85e3115c87328170a916352543e5e40b374e6b821edb13c4e297e2489923506b1f2bc5b16c1166a16fea45e3b4b1c1b804ac370d1a999ad15e5d81bcab80ad6b0f4771d8108ba5cb09b4242c2b6b2251dc459903494accca2f5ee58b691b25b798c01273ea070ad4c6f6969068474a3b35cce245bb35662d415ade41f1b363432afb173f4299169b768c44473b3af0b7158c66f150ea35eb9019cab804ab60dc19d5a866a74dcf20e171be864b35ab860d5c0502a9e9b31c93a8c97465ae018f7c49c0b1c2b96bda2d9b25b705c0043aa71314564aa2e9cf59220141eea2f141b33a57d6e236e190ea4a5340046bac62864b5b7e81a5503412716a66a35ab30ad1be45c1da7003b854d0ab56a432dde5db84402411aba6b3f442dd915580250461f3baa557aacc898f6e91014167ccdb86c16a8fad1dda0d992eb009c506dab0af5c8d38567444392f1c8a4246e67228dd38ea78934363e9105457a0c3d2d9a342e63d27c2b1aab4f58e670b376a506402a2e7c434ad3d7d502588f38a8067d2e005c2ba153f2e365d906417400c0a9be9515d9a4eb12e0c8dd19b2b005b13cbb19de46ae8ed02704a1704ab373c263e78b6515dcab090c0c17ceb3711b29d8540d853c4b294d9a32b8fe06680dd53700e7b2a5ed41a2ccbe4d998ee027a81c45 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p012 : Block 0 [0,1,2] 2 :=
  certifyBlock 0x56d3d7488959c078b1d8c129aee4da3b262f9e4e60d6350c069285c9aa342cfcd98560f726d084c6c591bda32796dc395e304aac0b844eea2fd179d86839129762412f04ad6675a8bb71268552cf0f0a45b33a572e4d8367ab853483e7c82b2e5ab34f5dac798c0aa5c011c4c19b2e688ca54d6ab8b493c61eb4acbb151a2220e15930353e6a6ba93d2966e31ae045700eb0afc88b973ec687476b598c0aa5ac1130ad49cec18d6f5978a4052b09031c1a3d1ba49d2e635a828127332dcaa4d6c0965a044e2f466d48babbd641129995ab63bb7044ae702ca5abb2bd91f1093aa452c20bb465edc4f4accda902e140e7426a09ada372b91e233c00b794c9892b0b16c2ec4bdda9d98c0341aaf105ba840d24c651906deb4a7bf30ea530cef6b21d59213368cb08e26aa4f4f19b4de4e9808c06534022b5abbf1aaddda8d938506cc001c46b35302e41918b8da7cb534814066f4d096ada762300cc8bc4e1a966bca63771c48ba52c3a93c0171b56ab13b05da8f9b049412ef007aafc54b776851e2576049c06a034aab26d116a9dee3c18e840d100ab2acdd0ce166622370293b11c458fb6ac59ba4e905c196b0031ec55766faa41980fad259c02c2b69b6a3e6556c2c9d9133474381169b9156a96b5c3e82e46be830da47aed5ceb2f41adb98c1465a801c4b0f5eec66d9a092d294eda041c1b163aa6742c8e1a8674cfc29c44515ae8387a50e413e3da6331b44bf1b2e419156ea35ed06a2e7004 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p013 : Block 0 [0,1,3] 3 :=
  certifyBlock 0x591acebf5919b6c845087a80a46bd2b35c1a177a99466d09b8b1c8552367d09e198c02b796e20bb30ad643166cbc7ea35e4340a81b8566c4326316a78450963f51b4ba95d93da467323538d7090bbaacc56973b224d8c5e559382f0980b2fb97acd6713c46a3ab696cc001c14eab32c251976319f610f20ea41b4fce6c162f95d590cc453aa0e9b96d0dac7644e3a5d3068b290ea46b58c66dbe46b0de504a027b83b3259760bc045541639b3b6a1eec6866cd8b1984e2915050ba7272b52a264cc1783b95ef40bd7102ab2f58e64d417ea58c0ae706ac446313d9972557ae30644f6d0a1b05739d7a1165a621125b42d2ec00a99a563d05c6ea3d7822e0711ed58fb1a9d0c4a663bb7065ac012d46ecaf4e519aa9590dd88b302c2bf1cd8366ca255952300a147a70ad062f5f3347e96e6ad51068b0545640c66f9daba307792b02a16dad456f62ab865e7e5694c344c2946b49a5a5e30502d633683a91aa572d0b94891adf958e003b42b29ad159ab67bb7bd90e4a8c001170b2a62dbf41da0a645395222ec01bd4670628162b7a5a74ca001c69b1a44e9d9dcfb458f8cf5281c065edc0c6af156663aee100aa707146f4a72ce4d51225b8b34a3016dc53359990e22ba758028bbe80e9bb1d10948695e66073d8324a2ecbeb4166ac444b795e3067aae005c96a8c689ced5789b71c0a0bbc44d73aca96178af18d5427a46b41c11ce824f987ea15f8d0b3820ecb4fc116a75e4e6e2e3d8ca80045bd8d2e9b364b0c54b54761e8129556368b115f9ba30104af9b3a47a51cb5365197644e2c0ef0272eead6bb166d1cfea35e4b01c0a140650ccd62fca25c3907ac0d2c1a94d0af198d8f9b145e4c81b8a1476725acab71c3b54e35211a4bbc56563eb33016dea35e4440aa7b81b105cbba66348b9ab64cd1c422fa56370b959f95d3281951ac6a2cc2b374609646eb706a951a2c0c7bab3566b0b04bd9de5440aa7043 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p018 : Block 0 [0,1,8] 8 :=
  certifyBlock 0xc114ae5aa3da12c8f40a916d1e8ab0b8c6496b7105e164efae6a02a90358d8e697902ae3d721a9cc1c56baa647bd76ad063b05ac0130bd4b936ad90666b611df2282c2955264c51acc98b1da3a3012d9c0b5a4ac2b53f88d75011e9cc2a2bc56c2c647b846af5e3a80ac116daed3f2ba51964f18e8d4224a307bf2a6e5d9d9a0ade1504398b1e85ad667a4b157e8f8a60cad44c6eaf1b1664739ac2d8f790a06f140b10a1744b95957ad239c01291ae62bc67b56684b80de34d01a8172ad8bd72ad90557a5b40e9988030c6b5cfa991706ad8f632706e0044eea2fb66d915d48e500724a2f0c32ad15b41998c4b774cf1cea2a4cf48cd268d8ea1deb140368b895aabf1327ddac1990eac004316d4abbb025ad94a994cd0e7b2fc46bed691498d220ee013ae49c1a0aba9cd09772da9393543c00711acb56c1a2e73b18f95e52ac02f044bd748eb306a5d1562bc463680a9b553d0318db10889148e5a4abb25dacedd0816b621e660113b2a8258fc2b66c94e6a4dc1b71a801c34aac4dc24995956d0fdc220ea47bebcd898d3b70c7562310a32029494c7598b664bba8b60cd3ccc005b0b4f6479776ab8ceb2a001c4462f40b5ec1e36b60a4371b85ab2c2d6ae5164c46420354aa967bf16555a7c0ae1a3408b412ea4bb2f6705acb8bc456a45c0a819efb434e9bf2a88651e94d8402736b0b0bd29dac286540aee039aa2c1329b6848bd1ae1988394cc04cca1b1bb05aa6ab44d0d9de402cbe7141a91b75cee6495373c394098bc84b68c5933624468242a9522e7cefb12bd1a881576392e43b4a70b47b6f58b419c44ea35ceaa59c006c4d0a0f496462e63d3706c989b44b174323e6a3856e5022e4ced24aa4fd0ed681996a1100af2b0d0aabecc1ab51ba45b95c1ac302a147c19b2f2665b40a34d5deb1ca1314b062cd563a36aa2e2031cc9bc6556ba82948d7eb80ad050327bebad05ac46fdda9190c5b6a027b81 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p020 : Block 0 [0,2,0] 0 :=
  certifyBlock 0x6b15ee309550843cc0aa797422db904f49da906e03c52d8fa092adb1a5579d1d8a0abe1490894ea6d5ab351b30ddabd906394012ab87ad4c53c2a686a058963f512da40590ceda186b7062e719ec1092c3ad1b90959bed6960d502acc2b285b0b9a2af9779190cc36b9c0c41b2a3d6cc88e7c80524dc934e170a726332b7319d56b650eb9c21084d4a0fa6cbb86824368d12e7b4abd6b0ec47dda4198c0aa5ac112dad7bb260a694844896c75b2f245654a954b692c8c04c6de5b81bc9614a579a4bb667a8c1c112cc02f66c591baa3e76a3dc0ac4c01b454f0b9629a8f19f262bdcf328141b133a8c4a1d78ba552b6502b1afadacb064862ede358f0a5a4d0315ed39ac4f16b9198f6aacc0004746e4125c99b5b045a5ccbbe80ed4f16b42641b9898577b883e706aa56653c6c22b5da3818ef172aadb563cc671bb76a306792b00a1704f0b99d986842a5dc2cb5369bc3b15ace29494334fa241f19b2c09b6fb1a4741b7e6161540b94812a5ef5ae687c2d0d992a0652c0c6c66cc54b9ae090f7ccd94f987c845d2c0c999b9407609590f9e9cf15924e76a6dd83e5e4d8c03b1ab065640b9f1a8e6a3de4b00bc506db115572968f8161d049f32e91b0c56a17b894395188a5072d6f2c3c6b416688a988d912ca47940cefb7039aab1157663bccdab9c0101b19370d189325c0a95d8ea06c41597a4f4288c5eb49264ccb41c42bd6b9a9899d7e11848d6b374305c5742b66f14e6a3b3690006a1ed (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p021 : Block 0 [0,2,1] 1 :=
  certifyBlock 0x5119f364cbd08ae1b68c12ed22aa73354c8b6b8919dc09a8c0a0c75e9be62d96b3b920969009f4b035b1aac6501e46aeded9412ef003bd4a9a325c736426300662eda0062f472959224e8ddf038098a1eba99530349c9a86356edc09883315ec3f1ad095a5b992e003a87b41ad1632c2419a4c58f537622f32e6ad3d5ac817886752a010bacc83b6bc966b38ef6416051e8382c2a5edbec6901f6919b80aa52c1c43653b2f496684c018aa9c3d09b6b454c99aa5cc9eb7550076304a2d5529d998830ddd88643aad2902f5af42bb59c64ea35ee04728016ca6ea0f5e6c985798e5011307070b304569ad6390d32afdc1d092eea726934085119980b78cc9eeaedb905aac4fdda0d9b24025ac11ed4abbd5258d99aa75374eda05c42a924cc647e0f171915c2bd01a6eb5940c493de4863e162313a6bc2597b8cc599e4eabb630053ca070bed9d0b2551911a4b606b9a8240bab3d9a76c98d57005b71204a86ad0692328dcd899d16ce60672af5ae41aa87bd18f95ec900ac506da9ab6fcc91959686123369cbc034ae468258d858b752d9350c72b04ab4d855a8f7e613a2230d313065af5d16a7aee0d912c065a80b704d6c19acc5c3682938a2dc87c6a5d036b496d2ed649801e52b3bc3569ca6cc86540fa89694f2ee2b1bd65eb39095ab398c1c442a702db70b8c4a4e140f1549033a8816bc3252f2a6e1a5c10e42353b1b49b6b398697263ab9856086c6812f66cbab68746442ddeada53c00434d5b2e9b76b0d92e440651cba43b316aa2f31788971c33681ae029a6da2ed121996a4dca4e5d41302b91ad66ac5ef8f9b419072801705583edc138c45ba971046a2e1e9c19b312d3de40785069c93a8172b544556a9b05e624374cfa0a9f2456c0c9cf5dabb98c192b02a16da993b3bd89f4063a373112c5c064efd183709835b95d10abc85aaeb164152a5526e5a4808c8c67aefaf035664fb376ae8e5001a87c44 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p022 : Block 0 [0,2,2] 2 :=
  certifyBlock 0x6533e9488dd8aced119e506cab0c556a728f8f4119da299216826cbe8692667371b370232e4434285b96bcd670b376a3064a802c5c475563ecd1765aaea8f8ca7b411895294e82916a21705e4d8fb6b9c0a705736683da5a307790d03432e5f139a9d9bcd963b04dab00a070b4f5cc6b0da5ad9ab598e2090f2bd5414b166b18c0892de61ed2a8ab19cdcd099a5d90c04af06ba2cb17c16c6b9da3b99000ea3c506dbd456ec2521985a3334722ad0a9b5763138ad65899054a6f2049eca973ac690a34e60581992d4bb45c173ec6519ee6a3076ac502a12da9a3afcd91f286856b536306b4352847264d9afd9884294b02ab09a97c34af16220da912006ccd26fb97bd668bb24e6d8ea0100451f1591bd2ad91466b792cc2da81a43b1a9ee28b971601e568d022da44b2fa17619c5a18a8750f69c92ee457b2f66ab906a3076100ae716d62eaafdb41cc880550af318116dc32aac5cdd068d95ab0a724ebc4a90c6fb0959793a60b8c09ae1c8b11bcb6b0de466e8cdda704a005c98b2e2d9d368470d0d4f9b1142511cd9a25c1ad8f06c9e4b4e009a6d4f168c9f609762402fa0a2eec56b1ac2d3c58d9de4280ac1b8769165336f1b8435963a4cd2e1eb65440d96e1b53178f84a4a67bca5ee3eb324c18e6158d011943caab51b96670947ea35eca8b06f100b50b2f4f55f2059525a88b89c42bd2517c498f865a0629abc0a12caad4682dacd79191a904fc829f0b6f59ac07b243b95e32f106a140 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p023 : Block 0 [0,2,3] 3 :=
  certifyBlock 0x4f1498b573d912bd650a9334ba85efd192d6ba64c00634a8b31a47693c74ae94220d89b796e3ca304b505b1baadda119063acc9ef005529572bf15885eb61092dcc2b8750fcd0649e225e19e4b80cad2c656dab4668ce36821d64111a9bf2bd65cb9d0b1a3b98c1931a85b40ab0acd5241a74c0da8dcf30ea434eacb4b958d9c7690114f9c0188be8c349976aa0d808eb129f32c5b56c2c68bdce919bc09412a7c43672b8c6139625c19353c0d08b69c9866652e6a9b42943ab53cb1f0aaf6ab3a46458d5b78500066229bea5f1b19c2b6a337604402e147b2ea333499706968cf9872812f2c19c4bb5ade3b18d9398e047a04b13ada5666480a0396de9d0dc2a5ab5ec68f46e8f9127940281b70b193b326f634a965d19ab1c4c32597bcd655e225210e49b226cc085eb68eb139e3e60055a92c341485efad66ac3a5b799000d0a87c41aed55032a93649a8b320f9c91b146dc9366b8f8b970443e61ea229ae8bd5c36a476815e236610eb05c2dace6afdd18d9b3602504a1c4ad1b16ce5197d1a9e4d4936e202453b17998b6fc395021259c9ac856a9da331197e7692252538b232c17a91ad93c46ae8f6b4502706c6143715eca85d6200f9a9bb00c8a94c352646b85e5b764663012c8c1664fb6a9065da875091d07a6baf15da30742d664ba3daa06f140bd83b06b7b339012c2475b691835b2b9924fa1ab41d2a4e52ecc0762fc6bc1968608e844952a2ab49b2f42ec591766ad5e3ac006a107af056c3f7d1864188dd8023116a45a52d6773a3624a36cac2b01495eb41698ec8415a5698d1d27b6ac16b4b6acdcf663b800659ca131b1045aba41d8e55183a7306aa2bbdab2ac194c5521e151b23a9b40b92558999ce56808d6d28101beb5ea3eb6a7436b59ba506c100c43acfcb04e5196d1993528eb09c41c974cb364d98b998a53c7074c2c4daa99d589468a05b720d1efc6e5eb59ac0caaf8d912e0459c0c6d (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p080 : Block 0 [0,8,0] 0 :=
  certifyBlock 0x5115f366eada1b0d643c00a99ed4d0c8b998d2212d8d5d8a06f22ec176b19ca9a3e40622d01244b88b97bea687c24b19b76c432c0141b3055abea218843c8052b1a7271beca312906b84d9065029af4087b6f6272b15d96ac484d46a7416eb9741a2d916f323b769009ea071bd1b2e524615088cf7a6634ac034d66b5ba8d381170499512e7b70610a1395aa770ef90153608d9eab6a5cf6ab465e6cb84d90027043beda9a44c5b25c2629926cc8c0768fa182b15e2e76064a4c98dcc0a6c62f64b92e5c50950c6a34cadb97b56b19bc5eab8c044a127070a9abb2bc88c5516624d6c24bc015aa62ecc9de589944806c9b4004b283a7d5165aa839024b6d0b06f5f0a9a2d19e4b793f6325001b83b563f15d9a88062027cd0ba917252e5ef6a9db98e708b444a8ccc6b304962ae1e36a95cd931d40bc6b1158b9f0dda3b98e536a06f100bd8d2b68e1c48b6c37445b48b03c6c65340721aaa2578d86bcdba94ec69264f1948ade23d69c0b0285f05b1a87bda0d9b24045aee02da95c0dbda5f92784640b6988c8750f4572daca2961b76c339c31805edc8f9ea6a6103e56311bb0ac0b563af6701776a32a4b01ac7c404d7b9a3761a2ca1907a40d08bc5c15bec9ad1f88d7b92251008cc2aeec973761a36aa3cc4e8c07c42b16bcb390dda979064b51aa70034ac5edc476159b9dab4cebc9a804d936f5c8ba3ea2541a5102ac2b697be6cc89328c26342453ac02d5aabf1b0ddda1198eeac1c00147 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p081 : Block 0 [0,8,1] 1 :=
  certifyBlock 0xc145ee48954686c2918f6ceb22f56f6b43a716d6411374a6a30ac9beb4a6c5768422c8d60b53709c0c2c5af6a7dc4b9934a941ac0c4366ca8e625d48870da34521b41c4468614a67cf70d93121b6b7012b6556a82ceb389058f7487026c69b9735ab31ac4bd98f6027c0a141aad396cf0645871628d4932f107a92b912d9176a63a15ded007b06be84986ab1b1e448d4de5a4d0425acc0d667b846afde3af104a1406933f4b96959ac08b1043a2ab44ba85b3572e25e460d024f331b41ad259798f9c5e44e158e802da4a66a36b431b17ea3bb69403c11c4a71519c2b1d7b039153a6b4a072668c342dac83e150b1aa63730095d44299f3ae36ad2b890004e1afb4fc2c691de7663b80d8aac5044aad5ccc66da54d9d522e7209c004ebbd9d88270e0232791136ec83b326912c8564d86623de9bca9c0c4f5ab6b0b0466e8f702704ab45ad7c6fa652128540939351ad1cac33ad7a2ad43642e141d1b8906fb593a66a94f88ef301536a809c4650aed9d1bb66a3dc432a02f141b1060dcd9971857d52a76b8710a4d740bb26663e3a9c12023edcaaae99f05c8c996ad08a8c41afb01b16af16b02a4bb9de33453c004762f499a0a1c36b692c366d6bc01c2e3d4a656710750a31c8c8a12bb6f5f4b8a8f6688849c111f21825b1bcc9f0dda119ba306a2c502d4f052bc581b98af577380b41b03c13a9444c919eb65c2c81be70ebb123a866458adc062f0c9ae6c2d5aeacfc19c44ea35ca96c001b47bac3d3d8d6b0de1d0444b9c5c826b354e3f0166e23c94d812a726c4d7c8c99a3ebd888429753aa1f05adace407dda8f9bec911a801414ab3dac132788d51a806cd27a844d4b2e275e1a86fe51285980b48b6841a44b9350c55ce9f6329caaaed41644cddabf98c1927280b85b0fcae4e59d4600dd1daba060c94ed68fb26939d40e140e7ac80495aa9eb66c2756888f83c5086c6daf05cc671b9a12f8cada50011ed (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p082 : Block 0 [0,8,2] 2 :=
  certifyBlock 0x6ada132d6de252307516a989bc45979eab359196b8b740d118e1685eaa2d51a387101b160e5d66a71c2c36b459ddabe306eda52871005563ecd176a6ae2c384cea01c435d3ad52a55a29398463cccb0b89beca954293786b1846505088babaf03b1687dcf664363daca80141ad05edd1a5a84f5938a8e3c51f159368c9c95ce979894d6636faa86693da4ee1a2dec856900d43c875eda969ccbda9793abc43c00101ad7bb2a6d588114563aa64021f14eb3b4a9aa63e20e5614f18ca015a8c2b5d8499d2d024d4c1f3b8965642a2d1be4e835ed967001bacaed3f25241974e98f547620a32ebf261a4539370e55a20349a82c1b28599a75a9a0b016bb523c4cc3b3058da8f5dac798c0ac5067b845a8bcd24ad235622ec0273b3c01a704f1b355a3e6660b48e02a1c2b94455a2b6b88c5016dc7b4ab2964fb11aeddd06a3076940a87b84c963f05eb6b30a3e443751aeb075d2b6b9484e360ce403e49ae2b1b2e5d9bcb938683352065d47c2ab91b5668c170663ab706bbe700466bc2e989e361d14b4900368142a90ce667122dda36151e504c272b97a34bd928662d864250cc2c83b6f58e647970eac5e32b1ac01014d7a2d4a4187e55d90a65042aacae941ad67297bb89224c8074306a58a30b1a1b766e90b1423f39c1b2fadac594070ee5edda506a100acf5f0d1a9990b5a12dae1cda80a956724084e76a3940d06c4eb2966ec5aa17d0486d1d60b398cc85b5059a9cbbb7bd9b2300506ac44 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p083 : Block 0 [0,8,3] 3 :=
  certifyBlock 0x5b13e831091aceb2b48c11691eda93c4e67615abe343892bd0d088a563b16254da1838b7be4b00b47b6b58fb31dda0d9aae941c001c4be95503169b366b611df22a7b80b3344b5578da601967100a34c2ac12ae95aa5d986f378091bb3204b1058d64f94eea4de3ab1ac01c1a9060dcee8e6d044763129ef241bd5cce9c99b960ade5411acca03ad9cec38868586d538c243e70cabd6af164cc046a3dcab65001b87672b9a350198564d23af306ca854ea35a9501b5b995a3af4a2f107669c6c6a85cd0c4e160a5b869eaad636f6acbb1119de30709ca005b2ea12d2668754dce5411243bea66fc95357163bba5939b09c42e9550b66cd6b896ab5e2005327bf2591accc27dda8f934e941aaf004aee5edc1a9c35394d5989b2f200baa359d1a8cf5845f5467c2ba414ea61a34f8e6900e750919f23285edc0c9d9bb66af8ca004ac1c45b149eeccf219c22496aa5344031570391d986a2bd9de4b6b243cc5551ad051a9599aa036be4307b72bd642e66b17768d8c1b2702ac444aac6d530627641d8f949aee306bda4f53475c6b21936a113aac05c2c5da46e195844e568e702fc89ad158cc275dab7992e06a0ef005591a4e5f2d280583e500b9f3c2d59ace72b2665c640550cdc29b02bec6684ab1b56825ea501c049eeb905ac687c64b795cb065bea0034d8bf2a885b98b157700526e1ad47361aa09326662977d0f1f22edb51a5395519a8aabf72120049ecb16c2b9cfddabb90cd95106a00466bc2ecdae291c18cf0b6345a04b305d82f265a4e1d2fab63b110759a4ce2a58eb92c4b70663c09f0c2dad6c6adda0d93ac02712f0456b2b0d4532660a3d90225d2a1eebd7a74c47d985599a334420bceaa5a3952ccde3642b51ce59f42a85ab5f132d1dabf9063950a80b84b715ccc1a9270735362ee3c9a80c52b0d5a53e26b9538a900692eeb14c173566626af035a8196e26b5f1ada36f4270d997602ca81b84 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p088 : Block 0 [0,8,8] 8 :=
  certifyBlock 0x5315cd5aabd9870d400a4169b06c6ab10ccb1d9886629b85234bc4c6dc12a1a599086078d4c967a835cfb6ac19b366a506e00b0e7c44af056f3189085c2c8a526ce7271593be8299de3e29b819121461ebad6395c2d5f86870a4bf4ca63005ac38f687df08d9aad941ac0c44bdaacd2a49b1640d92dc942816eaf065668a385c818f7989c4da2f5edc582cf6a5086d4ada4432a6c456b6f6abdc5399063b009ea1306933ed5568f8521177ca82ae1eb5b1a994e52c66a9064528d72b47bda9d7a8d1ae8abe11049972200bacbd6c2ddda0d994b031a811c4a6da19d329d755606400c3c3ab066bcd89ad42cdee8d60aa3c1107692aef4241b84c7856df5b8916d656aef28cdda8cdb81927c00171b50b959475d9be9d364c8b0a12b530ad9d5a3058af8731069cea09baac5995a1af1ecdc2524373009b6b39a9d046fdb95e4b0502a043af04afa5636585703390828e1f1bed4ee9d9dd1e048e801224c0abae854d299de36afdb84ee04432966b59ab4a46f94c077927003bb0ad13acc245da953e46d929ef242b1544d9746266692e3dc7c82a81a91a70316697e44942af2d0d0685ac41ac4796dbf95e310b06ab8060f4b0a194e70f702c9b43ab16ac563b0a15c9a1adab35003e7a44b905f331a1f688162402fab22e9b515acc07dda8d9beb16a001b84b16bf52c86a3dcdc930a7d04170c1954ca5a8f610260dd25ba6c405daacd94a931d884e31efd060b0b6b416a8fdda0f9bac9119c0045aaf56e2cd5f98784130b6987c8451aceb3979a36310763702299c061ab90aa6d990ab5f4068305ced66a591307c2e6a4de3ac5bc006d4d0674aaf958883d8404dae702cb2f5e8b768e70b1c9524b400285ab19da4ccd4ee42954dc3acd2295ab5f132d1dabf9063950a80b84b10cad2593da536a15dee2c4ab14d53b241751892c022da50e8b6f5d23abd1a9a4e6a602b48c0c06f46f5ac6b09c4399dc1ae502ab43 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p100 : Block 1 [1,0,0] 0 :=
  certifyBlock 0x6b19ce64928dcc3522d66a00b2fc12b265c8d2f0f85a4251a821ee4ac634c5a3b986603090b14dcc8b5158ec2adda8f9325001aef1c452c9ef458908dc5ca33a62c2c0abb29d840acc5ea18d4dcf108c49b57671a0ea780e191218ccc702fc6ead6670b05ead5c09012af1c3a90bb2bc9664840cd6ac2345231b13d27c642364b95d01aba4a0425d3a75c6a8dae0140290cd0dac5b9636f4599e4eabdc1b100ea005ad7432a65299d1a324475988b805b13553309598a4e322cf1b406a5acc756971621214ea0edd08272bb035666f9776ac0eb02a101c47a6b3f2c256049d357652600ab41bead2760e4ed17a5cc4a80a9c01b94ad3d59162121478a10b321c0af05b1327ddabd90eab41100b85516a4dc95648065af8990bb30eabead1a3641ab456013067d48b29c6ba3354e3e2198e52d2a3690015aabf1330dda15992e02b0431ed4d0a32db16b4665384035241beb6939cba34666e015d0a82169cacb9866a4726ad0e1ce6005234b09b563f1ae7dda43906a90c003b85aaf572b77645cd40c4326c27241c94af368916d663e2e9023ccc06b59572633943a805e43f61a7c02b2e5b16addc43d99eb04302a170672b972d6c1894006a0b39a91ecb2a435c4f6a70989724c023426d60fc199d1d6293a14e4b3b280c0b905af9d1ddab398c112a2c016daf1b95259cda5c092cd883edc025ed40c998d8e8d9d2806b085beaa73b4e697163c9957806c0a7c46670b9aac73d7b2406ddaa003c45 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p101 : Block 1 [1,0,1] 1 :=
  certifyBlock 0xc114a8b543da12ed4b8c0b291eacac3902dace4e55d8196f367286c14aefcc764489831516d02aa32aed58cc6fdda1190eeaa5c011c0bd4ba862dc595b0003b1298426a4ad9f32cee1a8e10b410ca86c09b6a54fcb65ce693e63b34ac11095eec0d68f176644b2302b9ea071b2ac4d5308d7080635949b8bbc6c2d4759cf5d9900c82daa20cb8966d3a63f5464e97a364c09c906c5ac42d9d93c5eaede446b02a0434935ad5498d8afa951046d27ab056dbd35c7b1a0cee54db106ac2b55a50c265664e233a7d819ad032b71a9666bbda0ce177b01c27100b71a126646b056a0774ce0c7a6b5b36706099370660f4acdd6a147628d2946f6670d7004d653b3a86b6b3d6671b84ea55eab03c001c146c5ed299d9aae3a384ee189c025569cca2e158e44477c89982aafad4a8c49a57986e1379e53c2cc3acf5aa68dbb0939dc346c9c0045bed42e4655925da0a9935ce8187b1abd7b8a14d0b8994476267cabad36742516a34160b89359ef06c5ac5d1b6715ac392c392abc0b81a6c62d2e5197d22e684521ca130c6b3599486a7dc24f0caad46009b31696650a84865e140f3d42ac75ea58bc67b1a3b9be40700c502d4ef4192665cab360a44b4a2b17146ba35ccab4458c5c2d0f981a6ea9458b6b7bb8979895344a4c0f05ed3ac419156ea3bea06b127c404edbe95f4e04c064aa440a2b083494a31cf5e0f87a58290c0c92f0c5948da4aa245f8581ae5d07b825eda8e66f16beb08f631106700466c3f1daec175385410a51c8caa573414ac7c968b80c896c00dba946accd4379366198c8ba9d4c1c15af35ac6c1e4c395c12e502ab834ed64f448de2ba3484daa9890304aed10b25d5784be024f6008a874ead0e676622917bc706bd70146c6c58b68f9701395eea839c0b41a90b55c47db35d99292ce22f0b2590bb25641468b95c1d2f36ba03c184d9951a26eb48803b6c892c3b565f12a7b1a43906b943bc0b84 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p102 : Block 1 [1,0,2] 2 :=
  certifyBlock 0xa98cda348462566d833a5d09bebb976333282656a12f23f642a9c2691b8bd6a423656cf80689ad1c2b7058bb99ddabc330092706a171613b99aa41f7b23452b76168189c6d5189b0b052e2593900d4a9c95f2a35ada98e062e51d9036a003b7059a3aabf766506c003ac7131aedc959489194d05f8d8e1efa82ad352647664c9619123b50ef028c959eb3264dae23e6a440c02109650b71aa7ddabcc8c0d8b101b8552956868cca7857e763a52ed00aa946a9412b47956e643b5a012ecc17372bd66a2641ccb980d4aba95acc0e68bde466fb4302706a1714daaf22af624d17d5696d26e201c285193491a48b15cc06b94eceac9ab313e4d998c8378cd004a1a9591bea407dda8f9ba4acc00116d5a83cb5e5646d62e270313a90f2ad7667d683223b358a4741b00e9656b333f78d8684015c749c1a2d5ea58d64cc25ea42ee0e702fc41b56d2f5c918c8b8c13a352ae140a52cccd18b8a89aa2304fc07ac66123ecc748d9dba5709073ab086b1058b391dda8f9be506a9c012da6f56e2f45f9aa2481d80346a034e86349edc365e42c148ea8532f5d4bec648e0b8fa91502e9ad287b9158c6a7defb798c090a2c5070b1865328bde68c14b5225d291ee6aecd8508b6fb225b102442a1c146e532948de4667095d8da4ccc3b4f5daaf0b84d99b0196a003c47b1037396f919a343b89811ca2c2b6fa9ad6e2335d95008e724cc01b90ada58f6039395f59aa06dcc764fab168c5eb0ee92dd80067170 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p108 : Block 1 [1,0,8] 8 :=
  certifyBlock 0xc2c4a82d1bd986902708416da86beb9f1d706b316c5f82923890466963952f19a2e779004a51f4b03b2f5da46d384e658ebd8ac0004766dab23a5586cc232446b4341e966d631ccadc48a919548fd27230b994545478ede825e4065c89cecad7c1ac47a8d66e0e4dac02f045a50b6f51a1d5a04e53da6aee14ab954323684458ab3f38f698c007b19373989e3687a5673c838ac425b036a319dda92f06eae7003171558b9a28f971c01887c8da6c1abbabb54c482b78c46064e794c270a98d30688156e778a44ced690035ea3966b09ebe6f323004045b714edc8f6556b0b165ea02ed07a6b497510b098f692d62a3c09a806ba6c4f5ab668509953898fac4070656af130795ab6f9372b00c0b8146bbb395a5f2519ab80c83291ef52dbe72d16198690c0910d6a16eaac58ece9e256772d40e72040315ea3abc191f1ea3336b653c0044b1742bbf459985a540c6d982b8466ab10cd61e36b1a1502dbc112b455b2f6346a48b9c290433401f25edbea46741adb9b800e52c112c4ac62d2e49b6d1a453d6a9c5202ba84193e5af70c488c4c0d26a87a95ae8d0e5f9336e2441134317245639aaadbf70d9941b00ae71305a8359326d2b4c1938010aafa436b2c18a4cbe5844577d02a8d0084d4ae9cb6958099b66dcf001b83c2a5ef6acbb615934302b067c446ad5322f7b043f6465a352ae2404f1632348919846880daad4e26b5a8b923e9950ea4e51d0228bb415efb0ec6d15a5b98eb03006a107baa54d4b42d8eb3464de5c060c7c144662d36ad0a957896cba7281bd4b0dcb6663118066445d48c29ad63eac47ddac19b2e0e500112d4ed654d4fc048839d1ca82ae0295ae5f49f31a362fe4246540cc89b5a51054fe190498a4bb2a86cf1457b96ab031a1398c0ae706fb45c2c5cbb9919a892db84c8bed1f1510612666462a29d84dc5aa70eb592b7528bb19be18f8c473b32445eeacd447c1adb9900b253ea043 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p110 : Block 1 [1,1,0] 0 :=
  certifyBlock 0xa5848d4f52199308f6c4e94006b6b3b8c6241f65e326d1b1d482efc59373b08545858b809aa1f4c03b6f59a2f0ba4e43b3795100a1c1ae956f3346a74830a4446ceda0a55ac33b34de4058883ca62801c9aefc665cce2343a29406d028085bf1bab419de56ad0763000ea1c4a90bac509632944e5646d1e8bc352c3f04d9d43ea2584aa5c4622b633aaf4b515a0972e6936b400eec6c5af66bb84690dc302a06716dbd49d3b25592122d7744d988b8a6b2a959ccdb91615c3468130a46c9ace8587671ac133890a0ee26f591bcb9f0dda97934190ca80b83b1a3ed2b49706268f6452b87101b4fcd59d86b2880e63146b8cc49557a302b6665324e2e0cdbf4046b7058b6aac4e0f95e502cbe71014ef40bc65655846b80a340ccab25319d9c8be23de85ac34e140a84c584ef2f71968f99153b416c02d66f5aa2d1b04eae5e30309c506dc983f0ab1d660973b3027241b04b0fd316a82e4e415b04cdbaa1474584f5aa61e5e6b03790f3080eeb3058d66f9c4eaede3a912c01415eab2e2cfd36e935509001f1a425183a82658f767a4b5aa61002ec4afada4366190cc9712add7306e5cf5ab46c1dabb9064025c2ab43a916533501a4d3aa63ca72c802c455cb0ab48d9d98064cc83690065b33da94ec78d192e4d4302a22d5f058db99bc4ea58cb02704ac6cad036f4dada7899df5a883090f2b3160b3576b02023e9ca6aa716e54fb0edb1644e3a4d04a5aada4245640c9cfddabb98c192b02a16d (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p111 : Block 1 [1,1,1] 1 :=
  certifyBlock 0x4f15ee48a55ab708c0a360899ebb94457cc8ca46b6941d4f98702ab1a3f0653e06de15ab0b59c02725aa5ee68bb11139b63067bc0170654baba65d58130316dcd9a8087b52b8b99ad444345e90e51efa806519f2ab71b88f458c3f504ba025b1bcb66a950e835eeb009c112d4ab3ecc19d5a50162aded02826e5709d16892991068f7ce5a2eb02c2b60ca96bf9062c93344d690c5b16c0b9cfddabb90e4b51a81140c5764d608264ae34f50a5d2a1b0caf65a255a04b21dee036d0d0c55e86302da3e5dade42b33983240c6d5cc68bc243f98f60272ae141b533d2d24b28ae34553b6141a46b0f9f42d1cdadb9115dd0343aae6973aa2cca03662d419a9c85cf1b56a9abb014766fb379312c0043b4fb3395a5d9535a360e7b8a2c05505ac6771ed8fa901cc9c8b0aa5ee4abd64d8366230f045d31a00b96bed67196be8c5c10c0c2a107bedaae456906654600b322e80a9bf352630861ad59880df2b71044619ae994c3a45cd036d02d43caab1639aab096f1d9ded071ac3100bd1b16b598c4d1256bde624e2304f04a72a41786498ee0363c6aedbd7acd2b692e619d7116ccc8083b4f5ac6712c4eae5e3027c2a141528bd22c74f56a58c0b31270a815f3b8fa64a1ae01e51da60c0287b54b16a316620f72501b5cc506bb16acfc5916deb05e4a810ee0074d83a95f2976eb5902d0828bb034559d82b3937ea2acc006383c295a95719c8e335f99aa3501000efc2b3d6299c6eea45c0b05067b43bb056c98de310d488fdc020526ac2c6129b4df56800634f1b451c267363296a9372c3326090d411f1bebc1a46c177399936b40a811c355064d6313a65fa883db3ac8aac556bda387917e001a3b74a05caaca866c5101960ebe25de938406fc16af1687b2f0d9dce941a80b44ad9bb3c4891505252cda73c9c00b915d098ae2f8f9541a4432d2f25a8c6fd0914a5d98ae073b46b03c16aefc5916de835e4a8c02e047 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p112 : Block 1 [1,1,2] 2 :=
  certifyBlock 0x6533d42b68d8ae48b5c8d0690305296a8d736655ac6270ea0012f04ed9d15a5e1a3c3e74908a82c815f0b6b67115a323bc7d80a81b844eab999752586afdd2991b68043ad468f9a8b451f6615464a41baa528373677624c01be31761f2286bb03566afdc58d9b07ac0a81c4446dc8c4da919a90de5dae1ef209bd444e992673589622de7ac1a2ab14c6824b550e19023de706a1ae5aab9a3709c5bf9de3b112c0101bd4b9362d6a5842ab64724041e9b145a6cb56090d05e2ae7171b4ac97cf12558e7099076b6620c02fb2ec1664bc6dea45c0a810ef147b1ac6d2b06249c18cf536b85246bab5d9d31684a883528f69ccbc94d53b465ad839d70b8a25c32a445d0ad66af16ee63307901a80b71b943f05d916b113582b69d68ab1656c4d293de46a08b424eb321ab67339094a6b69a2b7802910b071ad6c2ac6f5da139b8394c04702dc96bb05c96ad093e44475a2bbc053068c3a68c7921376488c49aafb0fcd6bb7ad8641a404b5ab1106b1640d66abf1ea55c0044ae7b83a6b3f5ccda185371764409870ea668c8e6aadc58ec611d660a72c1b984722568d7ea22b4333d6b045656b8b3709776af8c1a87100c6ca9744d5763b39404a39a8d021f0bf1a345ce68764262b90dc0acec6924e7acc159900e23df0a6f181b915ed6ac96f9392f60702801c34abbb3be55d90769290ca30dc40bec498d5a5999a2037af4403b495973a835ae143eba420e5d73c2c5f1acc41916f683bb69019eab40 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p113 : Block 1 [1,1,3] 3 :=
  certifyBlock 0x692b58a51d855ec980d649c322f4acb96a95643c180add11168ceb558b119ea183e4ed8292d3f322b5abc0cc59167eae5ed900bca043592b5ac25ad4983e530752a8329631a4d66ed435a5884c8fa0a1f05f0d0b9f3623e4089213604d171beb5da9cdbb0d99b03140a81c44a6cc4dc12664080d2b94f1ee20aad5c32d17906c760939ce3e8280590cd8335ba4ea1e47480c4d26f5d1b96aac3da13994006bc27b43b10a3446f1e45d54a508606eae9c32d1a9aa3a24d6e23dcf2cc04962e54f5a9b43df90a54b31aab04c2b356671304eae5e3067aaf140b56bacd246475622d09b33ca072c905d83268f6be1954d4828b131b589e92f73033a5e764e8c012825f036a6b1b27e6306ed8b3c500446d3b04e55daab9d153eba060b2b9163334a5a36648ac3c7c86a70b4f6313b61b9d21a434cba0ac84c16bcb6711edea35c0b2504ab84ad79d033491864ed919759af08a5d446d6a6239aa48ab1723c0a43aac3b5b574788791101f4bc624546e40d9d9bf6ea35ec06b02a105ad062cba4d4565a8f736a1ef202a6fb5828c90e6b58d2d8b9b01c2c90b4b96e597e23e40068ccc106b16af16addee0d9bc4941287030592c0d5c7663b221382f4be92b1af3457ab25436568a404cb86b6fb71550976643e97a8402cce704966e3eac0d5e4ea3336af1001147b58ab22ce644eafda54690c80b046d60ca19914bb6480de53c6a70c56415ae7604301e63bf2d2e1895b05cbb27c5a0f9baa0653c012d670d2d989c564f7481d409cba035d8a2a2f5159c631d4c293ecc844956b0dac9c50795c990a2f1ceeb573da33116b670901daa9c0b83497cedc242590ce8a8140d2a1abc28af13a95f95225783ec28d1406109cf332d99c7a8c14e8d05b825ea5af347c1a3398e5c41ac0b84acf5ccba59f49b9d924cd2290c045ac9798ae30b148e74f520126bbd1499d94a03e2d04a910d49aeec163cbc67ddab990c0b2506a12d (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p118 : Block 1 [1,1,8] 8 :=
  certifyBlock 0x53168d650ae3cec0a4d4194a1ef5afaf229795ad47009b244340eebd73915a61e5e61cf52a8d0c242bac416c5916de835eb92abc0047669b6fccc694130aa3c529cb0054ad60ec73d5986f880ad017430365352b3e4ddab76e110c0aa8b895d0b0d399976e8f8eb02706ac444eb3ac531d66840612dea1ef2436b2bd13241f766e954349d7322aacf60e2b15626410e4c27d09b725f036bc67b1ad99b80043bea105b18453a886a2c01d07acd9a902eb98cafb4a690546de54e8d2b30263340cc4b159ca19262803b4a6db16c0eaafdda0f996d0512e7004b31a12b4b6535629381ee3ca1b0b90cdabd72a366c87800d9872f15705b12ed919be588004cd070f2b2a5eec4dc1adb9163ac03c1107acfb1597191a5394f898a1cdc00b96af035999a5314c09320690aa629af4a0c34f842e53c4e9b2004bd6af1b30dda1199c0b41283b85b29b68cd828665a4833e59c2bb1b6f64cc275918c4d532f40260695b0cd55ede1ad018832e63f1272656af1347dcf6ac9000e5a81bb0a6d3b252f955641624dea307c02b6b58fd4c8d46314b3b81a261c246fc956682786a3d800ac9cdb86590aed6673f7eae06432500ac43b943594321d7902c65b26bf32816ad3b09b4dc56715a22920ef22b556366aaf6b80a324e900b33c475abb6f4599c4eaede5b1000a043bd13abda44ccd23dc2ca9188147c58caf949a86dc889330ed4d9c4c32356671a045f80159ab3b416ac5641a2abbc58d9deeb0006712dbb056c3f763264146dd809c51a9532b139676a60ad0760ce42826b46ad2f6a5b78643590ac133303266c5912eda9abe50770300e7b84b1139a3769625f3243c80ae7a84be8b9a409564e318b6152d0d287495656969b83602de4c6fd062ad456c0c66796eeaf5eb04302a12db19bed265d9acc0395aa72c60f2ba94da334c588c41c23e6d4da3059936652ed650bade34a8bca1c1bb0b56687dcf66c065ac0a83131 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p120 : Block 1 [1,2,0] 0 :=
  certifyBlock 0x5119d54b0d9a92ccc08cd0a806fc19a3494c244ab858b3d11edcee5d4acf5716a4e60e234c21a906a5adaee64f951e8cde4003c2a1c152c9eb45890842ae7739236fa45ad63f03113b99a3e2404536a229aadaccd736455a2612dc43a61ef67138b6aa97012c5edd80be70434aa62ec098e64c4e7544b9ef302b164315f4af91c05632663afb45a94ad3324d780d958d9e54280725ec5abc07bda0f996ea91101b40bd49ee3189b35daca306b10826abb2be852d1906015650f6ae7284c29b315766848590948cbb86cc5b565ecc2715abb9ac3444aaf001bd0aed531605653aa8dd21eea46b983f5c481546a10a4427cab0ec66ec33a2f50461aae24810c9b71acf5d1a8cc1adb98ed02506e1c4454c192f25c6a2ab8f027d4ca6d4cfb58cb719a8b9580968a8b1ee5d93a6c18b6f884d6350c049af1c1636e4599ebea3dc0b013ea105b16c75a901d8880dcfd051ae26d4ec6b540da789115c3d8a9efac84d0ad948f6b78426368e5ab426e656b11687bebba4077943280b7066ac6dd892f5cd78a43001c8c83c29d2f2874998665f1cc0348b83b305989caccee5a8d5a2fa441815ae3f1687970e4c8f790b00ab41672394aaf2665c1d90168127b6bb6ac8e2d6c790585659cc3f30a95ec44d5a44d98bae328e840706eacf59a3acc17979b410e702ac44b0fcb095ac449a94f50ce1cda80bb1ce6348d586623374a7140c09aee3f499766d58362504812ac69bd1b2ac19156eae5ed003ae7044 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p121 : Block 1 [1,2,1] 1 :=
  certifyBlock 0xa5258d4f0563e2b091984334ba846fca660ede50845150e9ceca88b59c9a3f6929602b8b4e5d40328b5640ca91dda8f9b81907aef140bec55062d6a764303792b1b4a4a5aa9cd5dad190b59780489a90f169546c62766e8e0b45db32b40885ebbd62b139a979064b301c302da50b325316459ef613de6b8a101b0f68ece44180f25f5066d09aad62e5d19ad6a50f92622849eb330b10371b99956eafde306a2c7004c53a17b901d253594392ab491abb91cb527418fe615b74e83421eb67240c5266aede36023e4a45ced4573af6aa9703398f60012e7b44a6e44dd159daae212a9b33c8043aae9d7c99178ea40b6d103490465eb66fa9494e8a01ed075c44303c2dbec459976eae5c1a802c3107459b6fd0891ab104d5da7b860f2598a0bc6f1b50ca1d390ea74b70bb25f340c195619864276c4ba2d456b9a2efb371198c0b41aa7170ad7b9062ad6711a8f344d9880afb98a90d085c3e625ab3f20731696a9bb454f644960611a81c82cec5eb416c6ca9a8f912d047bc0b85a9ab6fcc91959686123369cbc034ae468258d858b752d9350c72b05d0ce999a531639296be5044b6846c4162d994feaede3027a81b4458fa4ec591f5863114345ab3c32c2b56c3d31ed056a37b9103226a4ec6b44b5218897e64a45a8eac3b56391687def8f990ab252c0070610ba95e4cf6e8148cd00a0b16db92d116b59180c95ad02abc2cebbb151868c8c49d95a9070d6ba025af5eeaad15a4398c1af11c012c4d5b2e9b76b0d92e440651cba43b316aa2f31788971c33681ae029c2da2cbd25198c02f8cd13a710a5b13abc2cdda0d9941b40aaf1c4b11597d4f2590b3910ae8d2702e5d4bb058ae048b93eb4c19b1b0756a5f4a0cc9809a5a78c0b6f12bc6d58c667bf76ae0c02a5ac1130a9936f688db29a3dec4ce1c91314f04af648157ea156dac2bb4a845eec662a54cb6435a2a75a2d100b96aef66cc04ea3dea351045007 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p122 : Block 1 [1,2,2] 2 :=
  certifyBlock 0xa983da448962c03d8790dd2c1abc2a9dac8d5735e1d161423a6231bd549aa8b44e8b986652dc04cc7597c2eb2f15a139ae344006a1edb713e942655a5d9db41ec2a816b4d6accb8f6a2dd56019099f4aa85d15b366cbc6898850375cab12e64f5aec4a325ea45c0ac1c27b43c2d5ee9489954f6d122a7b092c2bf168dd56b8a6429149f3426a095514ac633a048a0e563b00e72edbd05b1b27ddab990c0ac112a16daed9d368ab99dc4896946b08271a593f2c17c4b55a865cccd00a02b533f2955919198b8146aa34ac2ad6bf1307ddac1992ab40043b85ad1baccd919a5178e8dad007bcab3068d653be3580a849d2d680a9b929d1cd82a46615addf50c6b0964fc1ac6ab858c45ecdab00706d4ef48b9555ca122bb89b424cc2d5aea92d15de66014694e50849eb5f1ccca983a66a302f524d722c566f5aa2edc4468cde3027c2e045b1850d6b7b848b6e674730c8170a56b9065a9c44c5b15c82ae6a3156cc4d4d93ab8afe235240472b2b1736bb90c5adb90c09273ea045babb51990e150f2e4f0652a8242aee5b42af3756275d0485c6626c598cad2c8dd5899063505a66beac16acf66716ee8dde3b1106a1004d7b9ad6f9590839f1980048ae94acbe6ae94f08d8e4152e08d205c6d6562f291a8f72a24f5bc91815aa36e64f46bea4de302cc01147aedc8c4c7915a10d3898e3c9c42b723949755da921e0018f0e92e8c296aa9552f166c53802604e1efc57c2b3191dab6306edaabc0105 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p123 : Block 1 [1,2,3] 3 :=
  certifyBlock 0xa6c6943b53d90f0024c6794a06d5abb7131492abd7e424c6ba91c1c684182b46b39198652f6389bc2b5640b9f15dab39bc1943a80b84be94a86b1346870576b252ce004b17c8e998d62c045361caa0dbc15ebc9358aa3865a867d11ba90c05d1a9ac0b94fe44ba3d8c9c006d4aa3edc34626cc4556a4b0280f150fc67d48e1a66342a97324d0ae516ad93da8ea0b7878928c0e18958fb2a6addd08f99ce02b045c446ad3d3ba4199c1404ac83a6ca2b4b0af3517264b595783c19aea88b723cc614ba5655843110a2bceabd6c0b6acded0d9b819009cac45b313f065595a5c64b4b739e92c35b13993731636ab914ca63c8c29bd66b13a863309906352b94ca72b965cfc0795ab790eb93128006cb19cad2989154f6acedd1a09c0646d5d3d8b1e46588aa98fd680ecad666cd49b636005d3c64b86a05c56c0c9d9bc5ea45cbb41aae003b30b536a52989828d64751341e946ba1765ad6ec22505b06027cc15aac6754852d6a35f8b0f270ac05ed3ccc599f6683b80aa5ac1130b303962e4be7653535dd2205b6a56a3946961f9bd88a60c5b30a6bbab60d5486a2b198732760e7bca5acb91a875dabf9064b6bc031404e8359425d06d589002f1a87a72be8569cb739a5a210d9832f32ac5b0a8dbd291a5f9863500d46b0766bbec690b960c4b77aa5001c47690c522f796f563db8a0cd010875b23a95d9147aa14eda0fb34c44bf259a4312a46235d3b81d66a40656c2eaafdc568c8c010b067c6da705713dae320d38add801cb1aab32394aa5d486565c2c299cbb43bd842b4c88d9bba866d913443295af5cbc2c1da8f9b640312ae1414ed58f4645180ba975c839ac1eb4e96b266b987c02b14065368c434ae5a9c19d6c8dae22b483cb0455ef36e691b3697906300b9ca130b4fb2ed265a50924f70d1a0ac01b59cd65e4e03bea9954650721c052c4576769a9b6262e4c5d47230bd05dac4b16d1198f6b2a027b81 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p130 : Block 1 [1,3,0] 0 :=
  certifyBlock 0x6aa5f32cc546843a364320a99eda5940c531da3bfa5c04b398a16e62e4a64cb6775a2927049b74c085b1b4e6a7170e4b8f7b013ea004aeda9360cd59a300163a51b4a475705d1253662ea5d323b6a011ea5d0a662d16235b956f900ced22c5b05ebb991c4eac96d02a3c1c43bd0acd531957648d52d8abaca41c2c60e4f715a180895aa8069bed6aab96c971a2c18475ac13c5ced656c0b327dee6ad064140aafc43ad7c6fb0a919854096232ba7240c2c497c6ae2498358d1f53c8ac0498d295b0159afa5d3327be806e5cf42e6911e5e6b063daca80b44a91af2c191a4628d56b0f007a425cfc69415e226b4da42b2acd141ad13b460c9275d956f0739aa0f066b58dc0c16eea4de3ab13c01c1b92519c651c80623ec98bd732ad629c3297721a9394530422e70ec65ab92ae7d2c5615f8ab30c90865acc1ac4f147e633b792a2c006dc96be92a4b980d0e77440a0116db19b663dae3408e9122ab1f327066abd42f33225f88d590e006b71b6f5ac399c44eab5c30309ea0455ead2d9896b2db844404f9c5a0252eaa64ab343e644d5df124ca00ca95b3697459563e00974accbc2b165d164bbc4ead9e3045a80bb0551674aaf9580a3d8404dae702caf3c69b163c3c98a1504abb0187b153506776b8ba19834a7af4149c1735aa911eee6306cda52ef100aedc95947c16099dd198eb2f0c062c4d99b5467e83da4a0e3f0045b309d42d115869792ddae983cc9651bccc271776ad8f62c1aae004 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p131 : Block 1 [1,3,1] 1 :=
  certifyBlock 0x6914b3bd7906b6e525d412c09eab32d0e2e5562357e03cc0989a88baa519b24e2357a5cfcc09c82425b0baa6af5c4e4c941b6b0031f1becb90458ae55ea016d2d128187c695a632f1c4e944384a5a0d0eead5cd05e7a5ab8f0384439a8a81bb0a8dc59dcf684076b25ac01c3bea396c098e6640d0ddd2328171ada532baa1a9141d939cc3e8131469ca8cda299c233b804f1272ec5aa3cbc6ddda979b8190cc001c3697b2f3761d850b891a73a2a0305ada343ca1b91624b89270ccb81ca9b4b6939d9b3856e93614228366c38bc2adda8ef341db112714062aa3094bd9a54d8f799126e0444eb37155a539c38126ab63ac141453a4c9551d7698e63da82aec2b5cfc1a299ac5ba406ddac9c0c43c2b355be55d4b00d914e720abb25d8cac376204641ad5c29d2f2ae612b5ada43835d98b4981a6c16fc16b6b65114eea3de706c2af100bed48e6b090b857891b35cc800a5eabb1d8c646c184c402fa3426d6b35cbb992a45235b8968072bc6ad6b0d68738fe708f7c65a800444eb62fb48955de6536b0a9ce2434f03a8664e0317a895daa18ca415a8b183ea519ba1cf7ac3c460875b1b4b9d9b90e83de5b003ea044ba85303191c35582c09adab3a72ad4c4d62f907d80c15b0ea72085557d11325a38b994f6366a432afb563cc670171e835eb92702ab81bd0d295f26b32819023751aeb07b92556267e2b8b9dc044898cbc5b169eb45ae03662955de910ac8066c39a9f1bf7aa5341d8b0c0130a57b2e3dad390f81933651c8caa5733a82c74239a4d91dcc1720aa457cdaa66db9ad88a428cd411c3b97adac472a4e4d3ecda5c000434ad45a2e4398e6fd26043a2c1e9bd15f5270a98e634c0d07328ac245768c3af939b588f04ead2b18246d58c419aafea3dc0065aee1c4ad9bb36889340565f598abc90f1c96aa6549148664babdc70ac0efb295572ae6b2c798d43cbce71005ad3d1670a84ea3dec0652c0b87 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p132 : Block 1 [1,3,2] 2 :=
  certifyBlock 0x6933e9bb64595269370682a703052aba62d8d5909a8e7371329c845925d9cdab8baa2e23a4dd40c075ab39ac0d4478f9de406caaf140b16a3336e697562938245bca2f0c2c552b5765a0a6900d2b3e70e8458a339676b55998f4dc21ac281b7159aa9916e3c3b37127ac0070c2cbcb9599315164f70e7b86089a70cef60b95664d0225319842b2bd549aaa4999c42378c280cca41baa356c4cddabf98e700bc01105bd4568318912871d93de5b8918a6a84d0d27ab814b85299100ca6fb959d9cda344c235b8191d2b26c5905ea2ef15a939b43b319ee001bd162ec19984973552536b47a42bb23d16569cb09886d92ca00cc946dd199938d8b82dd29f52cc12f6505acc47aadea45c0ac1bc3b8550fa672f36551aa8f8005a0cc2da58ce82b2694da15e41b53820ec628adad6a419583a73bc498d0ae5b138bb59de4eaf8cc02704a1706aec75b0918a890d93a05d07bc4b94c67335652680cd68e5c0812bbd741896792e5790522e6a34009b6fa8e6b04760f95e7b01ac01055ebc35459a36cc14b4940987242612ce7a99af68c016e50fa0cc49693d12b0a919ba3bf81d00282ed5ac3b1ad0dda0f9901b652af1c06ab38f549ca6e611519f3a02b44bb0a66316c6809adc74cd94a12bb7165ad6cc075988b73a6a40203b6f5cc399c76ea304a94b027130c2e5ef688159ce3a92dab1cdc42bec4e66095da088dab90542a9eea9acefb595865625f80f2a670085b0acc6a746ee4f07790502ab43 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p133 : Block 1 [1,3,3] 3 :=
  certifyBlock 0x6b15cea705590eb0b4aa794022d4afb275da14a6398f6469d4db885da42e55816fad688a0e6b29cedbf138b419de4683b7606caa7140517bb2a65688870d7344d1273005b15e666c905c02e15ba83410ebad3b169b1b796155ea3a50f000766d3ccb90de5ea40762d1aa70034ecbb25246670803f597640bb46bd16b3325e226578f42ee006c884d7a96c989e9b19024a01374170bb0ad668ac6d0d9dc1b05be7004b1765a3483a2c01d119b3ae7bc4a94c9568e1e4b57b384e5bc1ac8b97cd9b1a1686210e64b6344aafc115ab6aa14ee64b7700cbe70435713ec664c9768d8f83a7d302c6ad95103339da5408a498a36fcae494c5395799abe2e1533606ab43656c2caaf151683deb1009ee06d459caf6b05e8b009354ebb8a1c2610bb15a68e55f902448fcea2c156ed27a6465a60b4f79810cdc32651a8b6ac3f08c4dedda706e005bec48e62d9338478964482b4c055ae5e6cc96b8c5588d1d0b03af2668ccc5254475588f7929c0bb425f0371b999c4ea32f6b013ea005a91bb2b64196cd76282c232fa43b54aaf636947c414d53049a826ec594e66b7c03b988a5d0c3c0ac7b9058f9d9dedea3b0506a2c0c4460fa4e2e5674d8d0aca109f3a81a6e5f565a2a54f8066d8f3272ed4ab655b25bda6240774c20e7aadbd7a8b6713a4eac0f6365c011c0b6952f2d0d57e8048ca330eea875aa412d1791957ae250e63ec26d557b693241596108d31f69b2ab1b1735abb01c4d99beb96a001c43673b2e2e75f52b80cf936368182aad675b08bc54d45a44062e7c6ea97c96266685c58e644e80e70abb6a39ac07457e6fb23d85ac0044b1064f464dd8b81d2808d9aa02bbac3dada4c346435494a8acdc46615c4d4e78c4bd95369409aea88beb5b16701c4ead5ec94300ab81b19370d1a5b2a40935a8e3c51f1c13b574a51f6522a1500fc69ac4457d27675b2263a5a94e6341c845ac41a447ba43f9de50eb02a06d (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p138 : Block 1 [1,3,8] 8 :=
  certifyBlock 0x6949cdbd15771302a29762e9b06c2a5d2a4dd45642014da432ea2b5e8ad8d304c3c590a49c132e1afc2c5b139916aea3debb413c01c4b299d338ac7664262396d2c402fae8cec394ca6daf02340d14710a532bf3955e19ba25c303624c22bb96a8f6b1dc4b190c5b6b9c0070bd162d29a995cc48f7536aee147a5160e2a5d8f683884ce6b720284f0a9a9f664e5f58f8accc812095ac3cb68dde543906e92a9c0c43b1354dbb668f521951c80ac2ab052f6b32a5d621f05e8ad2329044558af430991ab799703b33e7043b57c112d916eea3b36901bca1c0b31bd994b1d86a2915276d2e203628b1aca61ce52f8898f62f32814979ebc556a4c384c503698a0ed66b3f1a90dc46ae8f6b0504702db2e5f395ac43527915d8d1af201518a6cce5d976ab0ad384226c4aa935ebc6c16263a1a400d3e7230bebc0ec59dc46a5b36b402811c3529ba8cd8352644891deb9ef18a628bccd715e32ea5010a7366cc94e9d19a908f8b57042d8e9ab1c85b1beac19167e835ccb6b06e004ad1b8cce4bd765a9d2dad005a424f0a4f6558d7d050b6927b46232c3368f6682c4621b94cb6331a45c565cb32f1da8f9b81aa5c00b4460f4315c9648d635ab9741f3b324da9ccd5958642d0a3a64ca8c45b315a6a981c46a1e55cc23a8c8358fadaba7950b79dc4b3100a0434d8a92c24d7908dde544bd08b00b5950ed6b91a1c30a8c529a9c01be8c8d9996b54d8b80dea0e72c2590ab168bbe4e65bb73400431eca9156c3f76a9db4e4e9401cba034ab4ea5f42708c601597132712e58f5f4425e2eb798d544bccca826563712b02e4e835e5b00be7b81b11397d566a29f3043c809a9b454f1b69956426bc8e5508438acac4d6d17c28684be1e6a94234902cb56c2e68adef8f92c190c005c47ad936fd08c25615dcc4e7b860f26b23eb44d604847de22ae988c2c52dc12608c59b3a9414eeae728246e5aac0ddda139063acc9ef005 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p180 : Block 1 [1,8,0] 0 :=
  certifyBlock 0x6aac8e6493e36300a5de6cc01e8b2a44b5a86b584e1b83f21f312dad1c946735986a99020e6d41c2d5aa5eb40745ab79ba40650ef02c6694a860ad67843d93de5b0e180629466c16bf96825720c5a341edb9849394b6558c6b41da4c340a9bd6b1ac1116b9395ed0439cab80bd1b2e52419a948ab72f6347a42c56cb0b9368450188fdf59caac56504a73f595adec5828eab89cc4c573af6aa150664ac1dac027b43ad7b90cea518121a164751afa45a97d10d591476288af983ccd12cb5668c3a5def607863d52c340025ea5ad6ac3ebe4396e0500271314aa60dc258dace8e64d8b1ce242530b8f5dab651a24b8d712c02294ebc992949c88ec5f89303421af5aac0c687dedbd9ba39402c1c445afa4e2c75f4b18902345aa8c32a4fcf06911b95e18f616b38812c619b4e974915b2b0f74f622608abd639ac47b378d992d280ac50704e9b922a4e11d57e50a00d070ab528c19d892e4b4f54c066caab854eb571b36607870e428d2a0d2845b0b9aaed1773d9901b009cac43beab0dcb764b5b44019409b10c7b4f673ab09a8e805d44470e9b01bd1ba8b595a2103b3850602b26a5adc0c9ebddabf98ce011a85044a98397449ca4e434d09e5d02bebb5a9cfcb7a836222c14c4988bb15edbf36a8318906876242d4e0f1bea5cbb19431684b760259ee043b4fcae9719844d0515d81b291c24b0d11993d998fa5ee08a36f1696504523a7d6660287792b00dcecb6f59a46ab301395c09412e7b83 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p181 : Block 1 [1,8,1] 1 :=
  certifyBlock 0x52a5b33971da883d45c64b00a6dbf2b164771a24d80ed225d0b06e4e8b99d0fdd88c5016a8d126c32c563ab6af4250d9de7b0006ab44ad4c4e6aac98a054d6075127a6f4526972e8bf9cd8501daa983a6c5174cc67192b0ee6229f2d41a46b57b1a3873f08f9ab6911ac0045a5ac6d2c8664d00613dec9c5c06b19c8e5c88d5b41ce49f42af005c6e42a9988da2c5e415359ef009b973eab19c5ab63047db0ac0105b1067460f1e25d51a3db3aeea846713909b74a8063e0ccc09c52efb155b4be96865c82f8950baac41b563cb319df16a306eaa59c0130a533f0655d9aae312a351d281b24d6b17264d6e0a7e0098f0f022da53b57d2733866e2e34b5bc418a5913ab67016dea35e406caaf1c0b31b4b6a53d55274f8daea0a109c124ea2c755a0b7e639add05b08b525a862b55a083e733859aa9f1bb058c64745ab64077aa5aef003bed413a4c519a214b64759c4b8a5d4c0ddac16f6230314c29b2ac7b1a4b43ea9f70b16234e8b89180b3039666dbf7684063ae7280c454aa62dce41da566dabdcf405a42a97374558224d808efcc5387af166a68f535b788459d608398ccf167058fc6a15a92d8f72c7001bac52e3d05e6a83d98902349d68b31a6dc56c88603b060959343b0ac1c6fb336506a31085e9b46d009c1bac3d6ad9c0dea3dc0465a811c4ca9bd42f1198550e42a33b41a8756cbd79b621a0798801d1ca9b4566ba57970d4a62c3969c1134c835cfc1aab1ae50d93b606c9c012dcaa3ed45ad57845e36b809880c7b294754b01d76b834e943034aef619bf32a45c68c2535365068c6ec6c58b66f94eead5e4003c2a1c1a91654348ca45fac039cc9ae02b5b19f0d486250e1e6608fc89004bb266d9b09d6684bd5031282cc1ad7c16a8cbda139b65440067b83aed5ccd3291a0694d5da72300c0ad14e7d98c34697085d460eabed5d06739e52ac46d62203612ea03bf159ab70a84959dc12cc027b83 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p182 : Block 1 [1,8,2] 2 :=
  certifyBlock 0xb133dabb6458507963c80ac9ab0b906a7d318c5642624368981bc95ae62d9b39d92c5877d4cc4210ab1740bc59aa4e8e976b403e7043551af3aa46746a3d894263c807262f54e9f49055d98cba31ce628161acf09ec66b0854818f620ea715f0acfc4795a5b932e901a80b43c19b4b97119ab12a15da7b890c05afb322d46a2a4e631dcd98422a4d948ed316a58a9063d90d4a1ed5ecc1634f15a939ae3ab106e007b299dabcad4b65048052d9a8b856696adc4cd222b88c14e714ea0652da19caccc95c5615036c26ac2b1641aad1bc41795e3b67a81b80bd1aed29297365660ede61ecc03c53b546551980e1da29ecb8916ab995693ec4f808686a536c0dac5c1634f9f1dda119ae306ca85b804e8c0e2656746a31002f19c1b32b6f517a26c95598e49473ac406a499a4d416af88ae8c1a91940cc6ad6a8fc2cdda979b83351067004c98529c086763c1de53b5b44b075e94122943a4e63562da6bf13056ab3b49a460a443e56049973a2fad63f1647c1a96c937b43280b81caab132e7689dd1e36940346a034f19ea6b01988e1d8f202d0ea4566f4d49a8c97e2d84bc3610e282c5640b6af2a58f95eeb00067b4456d64c48f6b88c14f1da5ae9030b9a58ca705d98436009ea12dbf2a98b992d33646b18f6d29c051c0b97accc1945a0ed9c1da5bea004af13b0259ca5896ab5b413c61c0ad6c59cafa570ba915328b4e281598472acf1a36a9935deab0d200b96bcc6711f76a3ac0365a81130 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p183 : Block 1 [1,8,3] 3 :=
  certifyBlock 0x6915d832ed99984d408e7ce806d529ba65481715d890fceac022f2631be74e8dce67005590c940a83b6f5ae2d9c24e8c5c1c6502a1c3517aafa58688983e76952367031ad9be65c7b9850190cc33203a6dc6dad258f6a88460b84f5943b0ab4f5ab671b376ae0640270ca170a913b2c198e6544634ded028242ca8b7161a5c56429c3be63332705ae56fa705190ea62d444941af2c173ebc4d15ad998ee02a06712c4d83974768e6ad4075ca7a42a05c98aa7a4cdee6425a34ef36b105b1acee28f8d9c316024b496700966c391aad41ada307796bbc01c4b2e519364693bc15e5cb69f0203b6a5a664b4f75619140c9b31172c6860fcd666cb868550c09ed130c6e5afb19405ea45c0ac19cab43459b70d1a984ad55ecd8ea050afaac44b9756086a25c792fa6e043a53b19af5ab23af878511343202b9634fc2bdda9190c0b319ea045bd49ee625c99582a0c07598ba4ac96690b51223a97e4f935cc92ec5b064f68ec46603864a2b0b4b69c6f5eb3b015a5b98cd02a06712caacc4d51a1a49f5cd694e24bc01c54caa55a9904d8e63d821692ec5173e8a95666083e13909cad9ec5b1a8c66f14eea45e3b6bc011c04cf427ad55f4da3100b693a8171c3335aa129385d9d0394e2f1a875ae62f3254846a98b1501ae8cc3b965efc6715ab390eb91028006db51ba95f4e0464648c0b5a2bbc366f357991e04a968e8d252422f05ed46ca5490fe48895db02a6043bac356c59c0aea35c0ae5bc11075d1b13b67d79874e0f900285242b90a26daf1d86695d3d0a06dac5557ad6c1822fe6c86639208dceabd640b68cde5b9906d9009eac43498b972d6362e73063a67d08bc5a6eab598835a5a70504e5c82b03bac4e9998d928c2e4dd244012c5c56c2c6a714dbb95e306bbca004c1936f298cdaa63d15deb2051f146ba0d55ad195c09290e51f3b2ab6a9d0cd75196af023c82d4ea44597c2a6afac466c941b4302e1f1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p188 : Block 1 [1,8,8] 8 :=
  certifyBlock 0xad9433b4955a86c088c40aa61ef66ac6e6b21f562d9160290742c34d95699d78f10aee2a9743c0181b6fb16459ba4e835c7af0a80045ae949a331d655ea62406dcc8087ae8591a54b370af4f8112366a80b15cea5ce663e30046467134a095ac3dac4796dc395e312a2c0b814dab72c241976409f52f630ea714d54194642a3deb8b636ed290466304979e4b09e45022ab62ce0edbd0b3168dde58d9bb604aac700465139736f6b8ae34c4c86a6ca30b10499bcd9d7d6e0234eb0a6a4abf2519b08ce312d62add09822c1bf15aa68c170b99de30272c1b44b313f095726668d912d732a82c34d7be8330da53abe6251198a1c15f0ccd2b161a88686f036b852ecbd6c0eb19de56ab043340aa7c4446cbb36b29165295f50cd1f022b5703a9d0d60f94700c8d29abc6a52e4edca41b7e4161544c028ae9ad643164c1eeea35e4b41aaf005ad4aaf625346855e70912b0824062e9ebc97465e6c0d5da63412844e86744a56ad131d62d8130ea40b565ceaf095a339901ab1bc30074aab2ec341d661a54fa42b680f1ab154c6731d76ae06892f0e6ac5b683973d9c7660606bd649f308a5af42b647c64eac5cd94006ab8362e3f126521792d5802f49c1ab2aa83956b1d98e41912942ac6cc9593a55a1ab06885e2ede404d02fb16ace6afaa4479ded0d00271414a9bb0d986910c6e53a00d07bebb9559a9482548c08b7c049f22ad4d7a2656dd9ac85e6328243102ec5639a9ef42b643937b0006a16dab0d2c3f36055474a3dc0371a4152e6732a4dec62f8cd191a42c8866e474327c9a0ea622189d6b16fb573af647c1adac06396a2c01314d7b2f6362443558a5ac0d2a1ae4a9ccdaf546566c6100b69ae0c8692cf128c6688c4362de5d01b87af035ab313b764f8c1da502a1c4aadbcc4d9d9a067415dee2e90b153062c3936a39690761e808abeb4a9ad1a354d9dad0778ea3c23045b136a66f2e4eae5e302cc01147 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p200 : Block 2 [2,0,0] 0 :=
  certifyBlock 0xad868d64c3f7984022a36ce91ea6ab34eab13d9c160f8d66a6c088adac4dc078d709813594ca86be95acbdabaa94dc795e300b4019c45309ef62537266b0b3908b0918abd5a30b731d9e835c048e981a6ca5836f5e8d168b9b00151a841ee66dad1bacdcf6a305692ac00147a7060d2a5c97cef564dac20e0c6b13ad4549df9856006911b72a82ca959aaf560f0c55ea9c4d0cc2e597a8c6af46b9790633649ce030ad456f62ab865e7e5694c344c2952a39adb098384447548ca40a2bc19572accde46a32b6091374bc55b05cc6af1e566e86a90b003b714b0b162f19a4874613d4e245bc257039ada53389cb5e32afa74202551b3466a683cc23e99763a722d5b03b1ad9be46835ed06500a9ec6123f1255aa31b6ae4374a0cc01bf2d0d5c7b18942936ad1386a03ca9bcb4589d3e40b15de638aa03b5642eacfdda9190633319ea0056b33f0a983119c0e77d2934816ba933ccc8e6a55c29b8468d03a6b58fc2b5ea6a3e4e07846c9c5a005ab3afb705da959064b3102a1c3a9156eca7e16845e7434098b0c44f0a51a25e2f6b45422ce106ab25af9da2572f88e1e640313462305eab2f691ace9198f6b70045007b105574a4687e41d313e89a902e56cc8d991ae4d999410b0243a88caca15af461a079d8a4cf9ae0c5b9741ab192e5bed0568c09ea131af1b95259cda5c092cd883edc025ed40c998d8e8d9d2806b085beab6b55832e172e9752a4e9bc3a005f1bcd299ba46b08d602b06716c (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p201 : Block 2 [2,0,1] 1 :=
  certifyBlock 0x4d94a8b4ad9a46b927dc00a6b854aba2a67668cdc2e2414fa67003a6caaf5566831a2c38447ccdb80b97ad6427c5a8f932a9053c006d52d9f26256af670d400662ce0a9653b2ada545a1153b80e8d2dbc24e9354ba4495222e63070307c6fbb058fc67dda95986c2832c012da513b2c199a4501635dec00b22ab966a92f12b7859027b0dcc212fa99473549ba5d265f83cb1c3c2cb505ac38fdda119863af19ea00566dcd7b8868c56305192ad02af05e8371610c8aeb68803e6b342415ae6b4be4198565042a73332ac7c17ab16ac3eb0d9916b4006e9c5611bf396e687ad65e426cd01a834d7b2fd87c62d580e5a09d000444a9b262e7e15bba5d0c4d14a12fb6b59a30fc773999008e59ca070af1b15c079195365d2b49b86a80b573b42efe2519202a473127b09caea8d4d71598bae2b0683cca47ad05afb1946e6a4dc18e700ab45ad49dab0a919df54960651a8271511a6c5e7e0394e54bd84ceac02c96a4b62f92c57a08e4c8067c2abb158c670aaf6a35c0064ac51edb11af251996709ad64d8f20ab436aa4ed265d77600b0e1cfd03a30a574d09ef665dba0159822c1b2abec5ab3999706ad5c1c670ea0044d64aa315674077ba49a91efc485b3634309ca4063566dd1140c2a6b2a4c664e2d883547bcbcc6c08bac59a46a2ef919dc0b654019c3629c4d6b74c4d65d90980d0bbc3656c8d295b22e9826b0f11f4a2f497a2eccb1d95023e4ab59ac16db70391ad9def6a3056b2500a9c4cacc4d9b32d76541750b61e8129bab434251572b405f31cf982aac62fd112b51e293a5d29462ccc2eb563dab91ab7119863b272c017066b4542a41f88d54b79b306c029b33567614ac80f95f2266c41c055afa5a347e0c8905e32f3ab4c845905efb2a45a97986300b1ee12db59bb3bd81678805e9d8a2f020156bb703255d4eb80c74f126a1afc5761ab8917584488c4e7d06c2d6563ecc6b9f76a386d28500e130 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p202 : Block 2 [2,0,2] 2 :=
  certifyBlock 0x4abb9a5763595c1963a40d08ab04abc5464a92dc226263c3307cee5b3c4b65ad24603dc794c36fa32597b9a2ac1d0b59864025aefc43631bacaa65455f650fae70cda44a51cd6d2f2980998634a6d4b330655c5832426de938922c5ab4c2e5ef58ec59b05684863aa72c0b70a99caf2705e5515938b0e20dc40652bed2a752463a5c24651a8babbac3675992cf8c08b8d10109c6ab2ac1646fdda9593a3ac404702daed9d338a5255f88d04759af300b6acd660f5776413a4ad20a7c2c652b95947e088e15eb0b618cb6fc6b5aab305da399940b4112f9c3ad0bb25251d6873628d4934abc35efcd5428d87660624d0dac20ec4eba0c4948f99825ed3b6bc51eab305aa46ddda3999409012ef9c3528bcdc95157884ae7010bb30ea5eecdad25d64af15824129832405b1a4b98add8b19bc2484b68c0766c38fc2adf16a38562c402716dbe95b02a4e052142f79b3347b00b31ad0d6a5ef68291614e1a8029c6c9cb55619ae22d374e82ae105c2a5da2d932dbe3b96064027171af0d2d46e1d7645e0432f988a41b50b2fd6e6058970528c99c8c4ab2fcda9ce939058223dca1892ed5aab6bc5931a9303b79403c19c34d7b14d71684943c073e89ae02b62a3b2949dabd598a450032f1c8a70d184cf1ac662c95dcd02ab81591beb427dda8d936506ca80b84aedc8cc59983610a05dae3c9a82babb6f6364cc09a500a90a66a03ab044b68f8e6e57cf800e9c9b08ad6becc115da119ba30459ea02d (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p208 : Block 2 [2,0,8] 8 :=
  certifyBlock 0xc11b58a573a312ccc09412e622fc2dbd9d56c448465f4a8230e0f25716142a89b9682a7640c067b72b973cc66b45ab63867d80c2a10566c4326b198886a4d63b537402fbd265663391a0ed981087c28ab166d6b0953a43b38052900d072eeb6f59aa91ba4643af796c4001c14eb3b2c25626c449cfdc2368301af23afd17cc662ca818d0348c49b57cf128c9790588889833eb1eeb51bac6b0de7bd985600b0ea105650cda2efca25d5a47900d08aae4d5be7328264c2ee564a5346a83bedace5dadb9055880266a32283bd15eb6acc258d9b76047a8e00462a4696641f3bf65e534e0e81b2c59b66549317383da29343e8c874aca8ed1ae190eb5c5bc21e8b695ebbcc6b11eec1985690502ab434ac35595a5f3bd9d38aa72c4c06669bd42da4ac1310629ad3a716aaef3734126a7dc45384753aa169b5158c64b3f76a386e96a027130ad7c5ab0a5b39848905329ef245b183e7cead843715e2481a0e029b295cb9f2e22e664ca10038522faeda96c6cdda3d9ba50c0427101ada3afb64c17601e683129c52715ab4f0366c9886c442dea3850285adbf56a43b80970e7434a4c172c16a8e6af5cb95906d8ec027c445923f1265317922bb8b741c12abb163b33e46b8640d328e7ac22095b03ac99a1e48432782f5ccd2afbac5d16adbd693984b9432801f0b16bcd5c8e23b93e44d2728b0b0b2a39668d223e429d24f5940c29a70b9a5d914fe032a44ebd72b025acbd16ad5e50d9b8a901ac09f0af0d1199a1cc673e039362a8141b16a31298bd56690643b22f3c0267350fa478d09b8d84391b42a2cbaa3d6331dda919aed0654009c3557b14c2418f0fa4a59f32c2b694d9beb3aad9adc3855010b67132b10acf656177898129b6ac811b1c6c39666f95ab63137a8b4009c1aed5cc972983639d11a883e9101c574afad9c2cd6960e1009ed2865af42e2a51f9063577a662cd22cbec42bb59df168e8560039ea105 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p210 : Block 2 [2,1,0] 0 :=
  certifyBlock 0xc186952cc2235c4cf6267974baa511cd9258af08831a4d8ed672af468cb05a75da084e03d250692eeb1741aaaf9e43b9b568f12c1140bd4428625372842d93935b0e1c0caacce628265197e6d3d10b00ecc56a2c275b99b4006310b3f21aabecc2d691dee91905696b00a1c3ada3ccba4c95dc14135369cab715b168c5ce9b8142ad392702ab6fc18acca8fdf968244dce6ba7044b515ccc19be76a3076ae4a8e005be99d0458c99122a23dccb8b00a56cbb058f8f95d4e06485ced26a611a0cd8b14e8705c32a7a74b6f5abb8fb50dda97986431102a1c3ad0bac5251f6653635a6620abc151aaedd8c1623d0e559b2aa70c4b57c942878f363a2f694f204bacc165ea2f1b9a1198433259efb4050fa702cc6634cde029b1ba82b2b4f432556e239f788044b32806ec159f436860cea10b60cb3f12ae5ebc0e691be7979856343a8012c4e9bb52906b69e3dc2345d0bb00ab23d85155ee0798e94f62c8c2d6143d1687da88ae055dc3b2ab705f1396b67c1a9592c08c1aaf12cc97b2ecd06950ebe01936347a424a8bb43671585660d3ab62c4c2946ccda2af8c5e2d387426d722c8b56c2e2cf5da139863b119ea005691a3428fca45c3a66d8c06702bc29b4fab2dda059453167af40c4bea65324d6858aee32de82c1b07ad05afb1946e6a4dc18e700ab45b50b8bbe6937c964d50caa050b1b3343461a1663793e446eca7049c9a3cb464d999620380f4c0a1a9b17c169efada159363ab106e004 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p211 : Block 2 [2,1,1] 1 :=
  certifyBlock 0x5b15d866e21a0f0d4494dab49eb5eec4d29a94390b326bc09f3a01a70a8dd19cd8ea1d84dcf14c1c35ad5ceb19be46ab8c1c452809f0becb90458ae7842013d1212da05a71a143f6e19c825e50f538a1ac610d3165a98394c06f9c2d722edb57c0c69196766eac1da43ea003aac3b2b5999a0c1437502ae8bc7693bb5a475a8661d00df02ec182c535e96a59f6182e0a2cfc80a2e650b6a9f13f76a3b962e500112caadccf4966845688b1043ae91ecb724cbd37570d98880a85331243b17d1a3f62449a1e02ac59cdc08c17b2fb59b846a3ad6c4004a9c5b31af065525868192a96ed0d2034f09dad8d155e21dc23ecd29106c9abd931890d077943af11f42ae5ad42a66f94e683de4b11ac19c0aac3b06b1155be31e94ed2c62324f0b0f27592de40d9446e2e71464a8d2e3361cd89917846ba4a0f0b2f411359ddaba4863daa2c0147ad2b9362a9365da090d089afa47494af355816713a5b13aa0b0a2da984ccd3621a062b6b150131ba9b17c1636bbda979900a9104e9c3b2a3962e5c55ddad12a66347130c52a5a2c89b0057e43b65a8c12eacfcdab6a1d787957802cc881055eea8d651ae46b08f632702f141b963d05c76558429b8b74ca92b1517650271907b7622e94a3f3b32bda4cb32e9370c08b8467a4d1b05b1bac6b094d919de32c0bca0474ee5b2a88e2fd1746500c0eb0b0b18c3458e2f96800719273f21aab57c272dae0c125280a4ed681afaf15ad299bb06a3de404c3e7140bb056c98de310d488fdc020526ac2c6129b4df56800634f1b451c26b3a4f511937b58e431ee2c2c2c597bccc0b9dac5986302a12e16d5725a9c0868b0f39263ec06702ea6dc952cce10e768cf44ed270885735ee3e7283600e649b120daf05aead19f0dda11936394caaf00146c3b3c199275365f50c8bc9a86c5a38bdad5c5884b354e8980272c16cd5bec6466808b8c8713126b5ecc0e2d99566adbe3027a81c44 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p212 : Block 2 [2,1,2] 2 :=
  certifyBlock 0xa98cdac093595c08a6383d2cbebb5442c611ca25e85a303516bb8a5e93b5ab1312e19044950b46ceb5ac38fc59ded6a386416b00a1f0b11ad934e953bd45f8ca727022a67268dc1518a8579388c8a672eec11cd768c16354edb8b74a0912a5f1396a8cbda15986402bc27b43aacbb39476155369120ed1892efba86b4b119522b90168d09c42e9b90a4dc65e1aad2e41a0f1001ac5aeb316b09c466337796b3ca001ad4a8e625c99de7bc34664080a9aaecd0568c8451a5a60313c19e9b946a832f8f7e41592142370ce95b05ef6a7ba415934a8eb001c6ca5abb2bd91f1093aa452c20bb465edc4f4accda902e140e7426a09ad0d2d4c7691844e773c29aeb085eeacdc193f66a3867b0400ac45b8f41996c988d415822e99f3a83bd2aae6b3562e6d6144360061e8a5a5b238b1aa6028f7b67044b305f1b6bc191da92f86ad8c0ce005bd1529c18663e80df30ac341a8452d9d64ae663d4461326ab310305d1a6d6301a2e8416b4e700abb2c2c5af2d996d6a3dee44a0270446733ec98dc15dd2e364402a816966c3b43ca907857886c68409cabc2b6b13aae03642cd5bcc2291f25acbf12905da8d9b81125ac09ed56d39a2d38f8c88891067d2a1b0b99a1a332d855e4867502346cf1c295da50a16e5abb7808fce70715b13ac3593da963877af002a1074abbb3be55d90769290ca30dc40bec498d5a5999a2037af4403b49613d0c6a5b561898af0720f1af0b9740c6b19e5b79856ac43ea003 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p213 : Block 2 [2,1,3] 3 :=
  certifyBlock 0x4d442849790de2cd623f6a80a465b3552a878d7c28034be638b0ac5a9c8c6b4df9918065180d4dbc75eb59a2ac96fb598ce127c00c41bed56ea65518103c8046b4270aabacce7d9214d697e54aa63c3231ada44d2509b7640978dac2a706f5d1aeec1995a363be4d8128702cbeab0d53099a0b1d93952ac7101c4fa19d26d675f688e0d0a44141b7066cd11e2307a2951251f22425ee431a99ada94386ddac3c7004b1764f4898d853a4f1da8982ab06114d92a86a35f68a4c8e174b7049aa1154794ce46b63d36ba9004beb5b12ac5dab998c0b65c011c4b2e3f364b9d86a24499b6d0d230a906556b48c84d68b83a99c1cacc2c4969982da043e71be9100aae5edc1a32f94e9198f6ab12c00474adbf3258995a99d250ceb301c2a7065aca8e045573634c29cab3149ad199472aee2b0e4d4d242bec5ebbf168a1eec1985692c003b45aeda9a44cd46597629932ba80854adaae6361626505d30c7d68be9570bb4a1816c0990c7369031beab90aedc59de468fb1602506a1c3bd1b16b70624640a772d2b8722a4ae635c0b65aa828e6011a04b6fc58b57a8e1b9856d00c3526c10566ab0d391de56af8d6ae7c00044b923d9c663170580a52e9d73c2acaf9d66652735154412a8982b30be844bd92ddab82e151a70ec26d5973eab8bc5a939863b4740016cb18d305c8b8a9c1e65c8f26b084b8faf563265aa818809d0b34245a95cce95426b636e433301ad1f15aface459ded68386432502a1f06b0d319896321d38b50763680c4696c672e8dd94d888acafd6c2435d46b1a478f808d07290b16fab0c16b2f69196ab59dc18c0ace107c5364db905049e1d83caa2e91ac570caad9a8d94c2de5441ba72c8c9559a987462e70078973340b83597c2ea999da8ebb4112c3c0171b59b8cd3059a063a354c92ef1324ea5cc464a15bb90a54ab0c7b69bb14e6648e03de23353cbd0d27266e58f42cde56a484a2c3027c6d (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p218 : Block 2 [2,1,8] 8 :=
  certifyBlock 0x59942cbd71e3e2b865084cc9b8656daf4be419aa47873303c8008abaa499d71e1a26c5b0dcd1680875973ccbabc5a159863027c2ab44be9b936962325f08c046d9b430456d39acd190ce2a214947c2b27248fb0e63691a0f9941cd09a91ed5afa8c6b095166b8f7b4400e9c14ab3eccf08daa3157734900e12ac114ae50a564dc38b82e6b0726dacf48ccda8f7e65d910509c2a09af05cf6b19c5b59b968ea00112c5516542a46b8af3168c8d9a902c518c19c6b907bec5802a6ccea09510b18cb7685e619802e83cabb1b565ef299c1ab2394012b9ce071631acda95257b23d924ee9c8070af264d298da29085c68c5d07a6eb50d17a1868384ee71cc7ab22c2b164116ab3e78d9dee064a80b45b19c8bc659da5104f5dcaa0db81630a1428fcd612d865a663032f1ad6370d371e36b8895c49301b845eb58ca91bda979867b4342e100ad4a8eccfc98857a23c6d404005b54ba6d495a4e3046b0123e82824ae52ada52378580ac403c462efc6d4166afaa58f95cbb0004e9c4a6b3cccf1626662d6842d00e141a6cc34c665458ad5c3a8f04e100be9ceab64e343195430102311c166f42cc67de46ae8d628b00506d516bcda33157198c641e9bb0a814d4ca62b1dd8648855976c000ab518a2a5cb4af8fa2750119c2b30b715cc419ada8e5b81daa3e7004bf35295e41cc090db89b528b16d5d89f3b7621a8b1c940652a60036aeaef67692233804a1c3c291885efb1ab71bab9190768c040a147670b114a7635e81ccfde53680c46143939b2ae812f562dd0303a71a904a64ce1746a3e7692f2c0b495b0ab164d95a3ec8f79012c0b87672b942a41d8366051db3a02ae94ef666371b386ae8560c7d49a845ac56f647ba4601de6342d2b0eac573aa66dbda90586bdac4001c3ad036fc756148a75ecd81b8a0c5a94af33571a2e4585238342cbf16a834f98ee3666c9e90752b02c5b97ada30dc6f643864da742a140 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p220 : Block 2 [2,2,0] 0 :=
  certifyBlock 0xc1169566e22362c0a9dc0ce61ea4ef568257c236acd819742c00ae5f0cac66962409a3c7d282adc45b17396c6fada1599008cac27b41bed41ab25598243880de6ccbb8ab6bb8f6124e307aa54d47300c2aba96913329629394d51c0ac31aabec5b166b96e6adde300440a1c1a9ac4cc241f260856b976246b41bec40dd7160a663580cc6d08ae94af6972ee918e620f052898706d5ebbcc6b1ba7159856b70a83004be948e6b152c987556de52c8c2a52cccb3754568c18a49b2a87008b90c74a6b9a3e19213352d4c105b56c0e299de56af84b90c9c0c43b11b562a4d57ca2634a4f205c06556a1a2a4e32e57885066c47ac952ba57a9164ccee6029b0c8d06866d3ccc6bdd06a4856027a83b85b963e73264d50690b84b4a2b16aa725e8ccd4391568a63f53ab003c694cd5a86a29b8d4b02540c1f2bac4166aa46d8f95e500bbe70446a9d2f2f21915b8902a3336e140c6ea8d997156695e424c1ca8af0ad0696a9990fa383620c51a9cecb90ad6b19c5ab43877aa53c0107a6cd2d3da5f50f815308b9a8c84a50a2b6733b84825e406fb670c6c695666b0c8d64387852e3c0b05597c2dc6795a3190e42c1beab8056d3d7ba4198e61171200ae91ecaafd124eda056a4d90dd13000eb4ad9d454ad9a962e6b38898c06fbd7c0d66cb9a16386bd9102a1c4a99bcb95a1b2e355e9b0ea041c1a6cb912f3647358ca60253f4a82b12a4dd5a519da43b898f0e72f05eb39a42d1cfd9986396ca80c44 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p221 : Block 2 [2,2,1] 1 :=
  certifyBlock 0xad868dd1122c5ee0a9d649c3a865b2b2f25a57908e4f892b9c52ad6123b16b08c78935c4d25d4cbe85ae41a367ab73d9863b00ac5c44669c6ec0a694188893b329ed0055313b5952278661c373c6a0ab04694b1198adeb5838789523691ef5ab3af6ac951b795e405002a9c34ac60dc348d7671ce4d89b8620a4d660bcb48c80af5d0967bb102c559ba7d368c661a8804c4a6fc455efad66ac94da99ba3030047c44a98b8f44852257a4a3af3069b45b95674c6f177a8358242d2e906ca9162c408de2687e56a6b94dbc65ed42e6aabd1643865d802e712ca5646f2f5697b0d8e54eed0a070668d2f2702c70d856402ac85cecb69c2845760587a3d590b0331eeaf15ac4199cf6a3dee94a001b44b19bf3688155aa75d2dae2e9c02515467a88179853e2ea6b3400b2c57c296196a29760443e7d7228666c3d16aa96b3a35eddb00019c4b29b686342868574c33ab4270b15afc9aab7983158d15b8cc731c1518a672b598e85a342304971af0b715eca8fc1ad9986500b0ee1c44ab62ccf18e7541a4edcf40522abb23d1a0bd770594d49ada80170532bcd6a8662438900a859cb331b563f16aac27663077325ace0044eec199475c6bd8100b31a2ba434f05ed2a5d38e8c8d53f126e1814aa67332726268f138ae642d168bac58dc19aef6a3dc046504a9c44d8392c15676ea3df1d29b48087c9445a5474248800f8941baba2faae57195a32463926bc0d3c2cc8b57c1164cbc76a387690aac0b85aef4d4bb7605572e6404c9b10c7a51355c909b7e614c39470b42eeb7260e6969621ace55449d309c3b965ed64fb056a406a8cbc27c4067259a2ef198d2406a173a2c1e9511370d778e65b988c244bc122aa6b3d1d59a36b5a014a8e941b07bd6af1319c2e6a35c094112ab47ad036f9756348b35d2a811890f1557c29b244c3e98e42a3104dac5b5a9e96302e42940138f6305c6fb97ad6c2a95a3f93019119c3b40 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p222 : Block 2 [2,2,2] 2 :=
  certifyBlock 0x4eba1454fc98c00051a65b42aacb55cf15cc922e191689b22ce287ae857060ddd9163016ca49872b1656b2e9ebddab4f8c12a5400131611cb0b64647ae352c2733c11aab6f510d6a6631205b79511ae301a55c5a5a5238ab38ce52b1cc070b9741a36bbe4b398d601106a9c5ad9cad26559a535938aae3c61c16963a6cad2718998d3407d44be8ad8c4e58d275660b23bd0a881325acc0d46fdda91906396a2c0b87bd4413a65c5865acb790d182baa56dbd6317684660a012a7c6eca9aa85106095645e3e763029cecadc57a9a3ab3e4650b23d800459edb3060db9a957cc0a92536ae80c7631b993c99889625b3344d272ecb90a6f9591f8361cd68c608c22bbaca8f6b1df08d92d6b64045007614c192ec2230763e54ad273c6ab1acd034a8f5662607c6ba411a8aef4a956e1e2605df044daa6301b715ae2efdda8d990a02c4019c56aec4d437c846652f398cd07bc0593c4d2a46346698f7392bc2a2b552b9a5ac8c5e508425299adcc7bd65f1aad1da8d9ac1324c2e005aacd11b736560f815008f1e8ca9672b95688264ab7896c4f026ac5a98666af01c4dda8a523130d0efb6b5ef66a3b0685876b110e7004691674364c98095168db39aa02b5936a99cab588b70f0485b0ea31aed4da5a78f70981b105296aa00c2c5daab1aee8d9b5600506f107c19bcc947c5ad12ab54c82e9b814f0611a322b58660225053e9ac452e4e8ca9937e5ab553d00ca0ab5b0a8cc4f5da95906e92b0039ed (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p223 : Block 2 [2,2,3] 3 :=
  certifyBlock 0x5319cd48c3d9930ce2dce140a6b5913b5998d25b398c99cf2c2c04a724ed41a1abd9886352cbc2205b963dab319e5b795c08cb42a101ad4aafcd66ac5f000392d18ea47a97351d728d8bd90651b69cbc026abb663b6607a24854c4c0c9170b2ac1a2ef477b998d6b64001147a9aaefcc91a4501556dec9c5231c156ab46fdd84e3942c8e274a005313e768842266c5b892eaed0c9b9642c66f2da943877b51aa7004a98cd736b8c454ed90065a09becb33af43a42186615c5d90346aafa5aa99d58c8c5c212b8e742816f66c5abc6fa856ae5c00e4427b416313f0a976a6ac3524b76a0114946ea345ef1d9aa354d4ac033169bd7a59d726a2318028b8142716a597bebba7c5ab190650c042ab4446bb9595a9325394f82a730dc01bd14d954c922b5706b3b49a90f25aec6a95adc991948322b3261f0b305cd68ac6b66f863d809ce105ad2aafce550885a543c4c989b80c29472d5a5cfb6858298ecc0b07bec4336194445c58a6b67a8ec8966cbcd2b1dce6a3856ae5c00107a6b62f299d720d79d642622e171aed4daa0ee115c08e53c29b4b09b59bb3958bda0c88a9486d6a2c75ecbcdad1b9ad9986303012a14746e48d5e5646da2aef010d69b0146c695c254f9bd80aa9e9343c86ad73b19a420a6368908cda74301c6dad66afb253b95c08d0a811c4b29c4d2b2958e86c13a000c70abba8cd7259d5ab0fda7466d0d0035683d96a63a3438942936331a4a5efada367c11b198760e500ab84a57b2ecdae356410c43651f11aa4ebc26b2564e6825b70e7d4da00bec4eb5d96ad8e1094d4ab89032bd05aa691ba58d9de72ec001b444d0a0f564c988fa14ad809ac1ebbd26a8b76317ad40a52b39f0246c296513aac846b83625283e70ebb6f591299c1a92c0778e5ace1c0b19373ba5c44992af84273c90c0473bb266531ab570783e6c082abb54b993e519a850115deba039ecb705abb8a5dac5986c0039ef105 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p230 : Block 2 [2,3,0] 0 :=
  certifyBlock 0x4d99d83b0d9a12b9b48c0a0906f4ea619a726abdc00adda73ec048b29691a8e8c4632de74e804b1afc2d5aa68fc6b919dc08cc9ce045bec413625ad4848d80475989b846329edd91a06895e4024f0ea2f05184f5a2b41aba2d91dc526c2ad5d158cb6b41a9798630273eab84b10aedcc95f2844468502b86bc74f1bf5690de4640e23b82a4d188aadc0c5198da5ab042be6cae1c9bd7bb16adc07919856ac00ca16cb1256ba745986614c0ded9c2b8aa5a3544379af60c0e74abd6a02e4943ec6b6663aa2e05067b8bb485edab166cc0e6a40568c5aef007a6b396cdaca464150fde6b4533159764fc7599a1e1908d00a6ec8360fca89a91cbaa35ced0d16ccc4b2e5aa42ddda3f98639512c7004b914b02656558422ec034a332adbb0a52d24e235591412c732a02fb99d2835a90cab83d39b60892f15afada42c447663877365a80b846add192c83368979b8cb5284bc3a4f653a979c5c022f646c9a80eea98b916b5af9522dc34293cca045905ecc6fa9a95906302b10e9edaf3c5499abc52770e4d8c347a01b69510d47b18cb95d390a1b116bb8f5692cce226615f2346a05c2a5aca8ec6fdda8d990536b4009c15513b4c16958c888839f3049b6b46868ccf6e2316d5d490728bcaf4d8a1597264f5ba0a3d27b0d06a656431b27aee6a45c08c12afb45aed5cc26fd9aa194f898a1f0b80b2e5cb6088da4e20351b6a44aad61aa6dd4f457acc8e8d3612e2855f15ad2acbda159864010ae7b83 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p231 : Block 2 [2,3,1] 1 :=
  certifyBlock 0x6b14a8b4a5452ec8f64290a61efc8fceb35ad119408b7426d4c243bb13cc9a4dd86622c8ca934ac0366eb2f370de56848562d1aa70035a99dacf0c865c888394c344bb1cac5e6cc74048b9a5422e28b16f6314b0d9a2d7b59163d4f9f41ac59740c6afac5664863b4a9ee031a7060cb99c9a0ebd6850fb471315905cd264b398e5c813ea9f3202a71d30a98684ad50ee4c29ad14766eaf1a90977683b563243e7001651397a96ca2c034f5a40988beb57164c9b22b8ea25cf004a34c07acf62664c6b55ea970341d2812eb515eb66f2b06a3056b249c0b85631bacaa65455f650fae70cda44650bb4275a36e8188b4e61cc12da91373634bda6578b29c0c2c1095d05afc6a95a119b23067ace02daac3b09759994d29370c93ed2004d0a31b35654e97bb80023f21eb54f6685b36a56019cb0a6c2ab325ac5f12adada8d9ba501006f9c4ad4a9acf13676500243b298932f6733b42cc6a7902dd2d8fb70a056aa64b958d8d503de69119c8caf5ad5ea66fada0ec3a40254019f1adac6dc241d609363496a32f241c974cba59936e0296f4340ec18850fae8aa4e1968ddc60e59ccc89b51b1666ab9abc387794b427004b943f024a6512225abb67d73b01552bedc19b03e045c1476a6722a4d43696b72e4a98d8ebe7b03a05597aacc0d1dabf9863951ace004cb05a92ce684d25df3448b41a834d5a92276b23eb7be4150988007b2ac8b6b61d962f5e43b0a342426505abb911dab2387792a3c016d66fb119b76852b8d642f6347a024aa34e5d9ce793ad8bc009a9142b4fa4c5ee9a2af9111290ca8147af0b2fc59dcd6a339690004a9c5a973d4c086a2e434f19ac06702e5ab635b54a9917adc4467c080ee4d864c25ac2baa35809349c5bb25efa9a2f1b24599ba33409c5070ad0b1527299a539da54cdbc4b81c9954da0a15a86c133dab9b4240c29ad53599625389321b320a1c3b56ab19cbddab99be3324400141 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p232 : Block 2 [2,3,2] 2 :=
  certifyBlock 0x498a344641d95f5950d83982b6bc53b283e55c661aaee482d039e9b69ccec875d96a554832f9b402abd642ac59b846a35ed9412e702c62ea0f6719f7562a504f60ca16bc6c4daa0f8d5099054936972ac7be96b35d8acc656880b47d31b845ad5d1ad9bc46a39ec065a8e030c19b2e2665da515db84e722d0b1a533d864e1a88d0922325d3102dbb0d189884d9b0ba64d8ac4d087b90aef459ded6a305690ca809c5be94ae6b152c9825560652e8c04653c6d95a1b7894e16c242432efa9445a5641eb6625f8caf180c295eb58fc6a95ab1990e0700e702da6c62f2b4c1aa01453ad29c5b426adc3330e664163bf8511a660475ebbe629a155ba1e2d442a0cc03b57b2e691be58f9a961102c09c15a83d924ece3542e25b319f0281b93ad29b66241e0d6f443a42308c586b2b278f9ac25642013f4286b6bc1666c3e76ae5c08f1a81105bd1ba94984c4ea8dc2d2728b16d5f162ac098c4d6131634e946cebc6bd1a4243586425b798ed6f1e9656acd3af95768c9018f0aa7c40b953ecce7356ea2d10dc098b141c11aac666d5a8805ab068244bc7654c6ea5a8f7ad8c3510728d0ac5ee41aa8bbf195985602c0e712db183d3b88462e66063ca7b49004b68634c196b5901b16dee3ca147a9456cbd11d9698a010b09a9af2b9740cc59ada92d865d803ea1c34ad5f3959983527d78d8e3c9a80c6962641420f6445ad9e5d6e02aaf0666bb76855980e41f1209aacad7b1ac0dbc5b998d693104a9c0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p233 : Block 2 [2,3,3] 3 :=
  certifyBlock 0x52c5d83b5bda0eb191ab296906d59236bd65d046588aade73c1b0664fa354ad9daa839512f698cc04af05b1b8a5dab598c190c02f9c55309dab2537366a380dd22e81afc1545794a6a3b04e140b69e9ac1ad7629ba556c5ba4933740e712f597a8c40d9dabf9863951aee004aad62cbe41970ebe56a4e205c07b57b1264be30aa3d843c53a7a4249a3f0458939ab55e3b3638ba45597b5a32f46b9590630249cabb066b3d4c089625fa4e3c8606ca84a7159a2abd19b285424aece71064a9655ada8c6bf83419119f42acbab4166ac94fb59de4440a819c362dacf6644f7b0149594ed30a83caa68e5e5468663e024c1b2727046f9d74e865ab21db2002aad2c4af05ef6aa46e9190d6b27001b45499373c259daa95938dab3c60c0a7050da1a559ac2931b059ca0f2c2ca193f468eb5806346bd470aab905acc6f5da95986b00312a1edbd49ce6b13586694e3df5b2800ab9060fb1790656350ada9ae8cc2caa3cba64538657891d8e1e8b4366b3ea431de46ac3968e50011eda9abb2bc997050062446dac7201aeec323369195d4566067033209468d199ae60dbc2955a4ccc3a875aeaf1367ddabd984332542a0044ef499c655c6062ba7034270a886736a7c8da62bf65c0390ab40c6671ae6a0e6a75d6038a50045b2aaed58e66fb306a35e40711ea005633bb02ad1d73e3e4446cd2b180a9138bda65dab52578a67068c05aed5cf456683c18ba5a0ad6706c5ab38fb705da979864b1102a1c3baad2d2d06562780d3dcc9a8c814525daac8639b21934a4ea850b04685196b0cc6b589633320ae2efb6f5dac0a4458d9ad6b24027b81650b1a2f6462d23068c80989bc44ac5a8c58d5abeba53004d0d2aebd56926488f84e2909d11b0aaf0b973dac6a425b19056900ac39edaee5f325aca5880a95d8d1c4c46598baa45a9b7c1410f9f5ca82c164fb5a9521b8557ba3a51a34ac2b5158ead9c256ac5c0901bea9c3 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p238 : Block 2 [2,3,8] 8 :=
  certifyBlock 0x4f16a864c386630d458f69c9aadb93a0d615c441c08942b6c26a6ca99c7560f1625fa5a4cf01ec24666c59136abeb6a35c0901c2e9c566cc4ec162a55ebca3508cef187612ba7cc9504e6b3e20e898dc0aa7357258a159b618f80b13cc1ae66f5aeae7dcd6a484ca910031704f0bac5199670af475dd220ba465993b4a136a2dea0789a43c0c435a9655a2a687533b784acbc506e5af42a459b846a35ed941ac09ecc6b54f6138d9501977c80b67a845e8bd35766a7ac6024a523340b0632a0ea5a8c5bd3050d429f12acb57c2e6a7464b392d68c13ea005611bb06649dabcd055976d08a83b916ad42865660304cd64aefcaa5d035a5b19e5ab80159011acbebaf15ed6aabd01198d6b2702e04546c5f397219aae7d153c8ba9101515be7ad2d9a4c8e42991970a44bd19daa8e1466398ad428c8ca43b97b6fc59c056ab8569000ca1ec5299f23b16a5662d6306d2c400a628c69c976b49471aad8d402cc3598a26c4d64457a8d33f4c81b295ef59a427aee159864a8c003c6d4f0acc53199a852635dea1ee2434d9551324da3bad5383cbca6a415e948e2e49b6c58043365c2ca87b31b56aafdda3998c0ae440114758fa4e2d56748b7aac0109f30ed495ceb6742a26aea4f0f642ca00c1162835a8c6517e49d6b9eeb055eeacd6afb164190630249eac45b30d12a981d1580dc49b536bbc366bca8609dd4845016902a87bf1693aa7570e22b095c3c4ed041af597bec427a9a479863ac010e16daafb75cc938b517441976c270c4a704b368a1a4e718d4bcc94d2015afca629845ab21e421f3b69148bac5afad15dab59065024c2a1c3b13674608c229c1183ca52e9b44b18c28c4a9ede695b31123cb0c6b576afa87e12521e40950a062eeb56b2f459b846a35eb97006a007aadc8cc5a9d90745c542ba2f0c0559b0eceaca252f8f82094042f16b39ccc899175a2e51025aee0465b0b6f66b96e6a35ec07100a107 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p330 : Block 3 [3,3,0] 0 :=
  certifyBlock 0x6b15cebc9559870cc08e70b4b0652f68ca65a24e03547db02c21ada59b4b693b38ba15f54460c5caa4e8a99c9a32358f93716d9802f0be99d0458506642d77b252e8b8a6119cebdad39921140da808da46be96aec675e262d053d8c0322c3b19ceb4258da5f6a043c6a8dc80a5ab32c191c457163696ab8b2026106b2bcd233856884c47d6ab856323cc9e95e2b83d94aa5341c464b3aa6bda5a3c19dcb16d00ca04be99d03169b2d1762304d2a8b804eab66536650e88938a433cbb05b6a44cce4c185888a5c8e003a474b0ce6d9ab65ad9de428f00c203a9a3cccf19b2957a7440b9ce101c6eca82732a26415a302d3c41abc29bd7a24e11ba6d9408c1c32c5c99cf099aac5a8d5e4d8f00ca03456c19949988d6200fce7c8c0ed571ba6cd6e2d66210b150a80c89be83b565a946ac35d19c1333c2ab1ac19953363bc85cbdb2980a844edbcc498d798b19aa005d08243551d2bcd61635e8e24cb028d242453d27ad2b385905e302636e22fc933cb95a5a3c19ded026a2c2845eab0dbf3e365088900499cbc8346a3b0d57e23656a013c0d27b4945a4d0568e23aad5d2d85b2902e592ce62ec91a663437a0500dbea551a2d60f1a2e54da3ac0049aaea97d2e4e91d8911e684b50832f0c9a4cba57a96562e28374067b86497a8bb568dac1902fce8984b05af1b8c4da9d5063de9d883cac05b10cad6b63d8899140a86ceba01b4fa2cc245765e55004cb0eac42cabcd795a5adbd9004aa60cc230 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p331 : Block 3 [3,3,1] 1 :=
  certifyBlock 0x598cac4f01da869008c4da83babc6f4b5cd62626010d498cb87b70c945cd6b68d8b82b151509abcf15a8ccc5da98d66a02394f12bcb05a9b9acca359848570deb9af084c1466e6a55f8042928035a4bb03aa8ada590972643e294ef3740466b04acaa43e3656dc80253731abaad6322e419a4c0d6897624ec07ad09d7c7665a101b65d06aae088a9a4ee94bb58b390a3c11a401086b0b0fca45a5ad9dcace63402034d066d4646b8ae6063200d09aac5aca19c75e058c6bd2d2e2821c1bda5d0da6ac3a99542d253b21ed5926ac970663bcb5c602d133a2ab2e452aa44da5798d09b6bc7049be854d3b31668b6531dc400726aa9a5eb328db9c18552166a73083b286972d6bed4d9023972a841b046ccaf95a919510debd811cda86b4f54e2d0639d23a72d85b2a1874da37528cbe3b998b64672e8c01aad3f259a8e84f95d002b984b05be942868cca5854543dcdba700a569ca6a9add90f8b8110fc2b088a535e8c95350ad90f69313acbc1b17650da42dabe600a4e5a2dc83a50c4db999a4cdad923029cbbc364fcaea76b048570a80f52ab1465ac6abb64e335395f04652861c34e8bd2297b1a663024dad9b02c54d6bd9387d06898c64b09cb016d6723552b18d8e825c6d2532eceb49646a9596a3b422c6b35067a705b0a12ada9b3ab95cd3e5004b036b0d2f2d8191676125cb5b48b034d63ab9b73da062e44305ca7aadb17af03756625983f312e9831f1aad3d05b799a640ae44e522cc83a51b35cf02d8d8788434f205caab12d11cc8d836a2927d4ec011495cfc6662c55ac39a2d0722e71495923cc9b365aaa3c37a2500dac469364c46b1f8d15928da5a421b0ca9c4b6193d0100da6ce7301a2a4f0bb55b2b245d90d4c4736a16b5a8c8c3f799a4d902396b370a8446b3af4dada78b4dd5a883090f24556b0668bb8083900da5a8c26faad526bc79766572f04cc068b80c935ac95ac23bd9dc60283442ab (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p332 : Block 3 [3,3,2] 2 :=
  certifyBlock 0x4d8bb4448b245d54a3da7042af0c11ccc6696a4160a96b4ed2b0c7beb418d1a4d9b005e5066d48bb159764c95aae3b7328f9a8004cb04f1a19b64687b358cb00e3e9172bd6a57cb08d56875384e5182c6a5325e8a9625a60088fb309f306d4935a6a9abe3c19de800432dac5b4f5ee95a194af9ab5411b291c1a6b51930dcd0dda8e648296ea845a83b05191dabf7ce4ae53422b14ebc8c95a90f599de6c0d003a2ab12b5aa6528b850e51535988b87aae6b15d02368d83c19733299c2aad6b0d681585d998402bccc1e9aa85acc8f65a4e3c3716600dac44eb3acc258e6de263644a0072016adaf4a25b22e1544edd21800c7ba964d96cdd0698d6404f22bc834d9c2c496a1aaa303716b98dbc44d436a955663d82deb027c8ca41bd8a2b46c8d7e643415322ae0094e9c3559a3e6a99dc42e702cb884d742c5af8daaf992603220d16a6b33a95f11f6886578d2c28416d5104daae4d97aaf885d40a0c9c9a515edab519ac195803f2168bacb1aca62933635d9436968100beb6acc0d98f2f9de2d0e4762670c44aab91674c286831224cbb46b29bd93b0264d9ab612c3951d6c1874f0caf99765aaa32c4dad00ca05a933972e4352e759d10a5d291acbd2cea364634656c0022508e9eba6e49a2979395b88d4b510b3ac66a8a932e548d599de3c2612cbc0b4fb33c1a5e50995360c8ba91f249aa8e4f4624660b370a81b00e9b96a4c624bf45d9401c66af22034935b09b7adaa9916300da2cbc4 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p333 : Block 3 [3,3,3] 3 :=
  certifyBlock 0x4d94a8314c5ae308c43f6aa606b598a0ecc7697b00ae33f20a9b70b5a4ef48b8d6c191ccd66ab1b884f04af95a1a35b95e428d02ca2b66c9eb3b1525dc301690f188c2ab59568d2fe09a815904e6107c6ba92651a0ce22baf343990ae71494edc32d9a2e3a99de400f98c205ada3ccce49b19405774361cea43496b339983dac35a80384374a6bbea44b4f68d96a40254ad9c2230b30a3395a4ab599dc43e602d283a9066f44b6b854e8849ecd29b4556fb2e6b41d84e194046b20dc2a452b345e690eb785a50e93ea087c93aa6bda583c19deb94d00ca04b13af05c9da86a2352991d07bc46723a99b58d44d71384119c2a2c55a3ea5b78e9662e13c459b21c8b19690aad2e35805e4bf29b3205acfb33c1a9e5519dd20c8b89a81c2a54b5c8ce3b515299b23e70445f1d272738dac1954ec8198c02b4e841798fd9ab5992b0f2aac140b17b4ea65592878a0053598b1c4a6c4ab4f6e196a35e63afd401414d639aa6da19ae31f44aca801714e8ab259a403bd9de49ab345b00ad0c6c5099b395663534f9ee101a8fcf55d999053894244ca0dca9691550aa4179b618c64e92f222cbe84d7c9adadad990602528c0f0ba83d05cacc36a2ae502dc87b0156d61acb6937b199b41cf2c8c43ad845326d8da585c15927bc2caabf2a19c1a2e55805e3b0d1331aab73a126b118c0f8910d0526bbc75f253198764bba24389333e9048b6f9d0569e0365795438a9acc814d7c2cd9a98fa99023a0437216bb95acd45ae36873884dcc245c8765158c4d8ba5afa5664341efca95709d84c916369608d926a2fcacbf2a26b5059a643b374e500b12a498b0d453262e55d90ac6d27aaebe84163651f95225c390ba46b2eb6bd2c592237a983904e51f1a434a83d3d9a90dc19de3026a8c16bc2b355bda9346004f7988b85c495726a72cfd2260d5e5d8cc2e06aad340d976bd96215d29c0a82bb1cad69094a9a36765cb3e8b33100 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p338 : Block 3 [3,3,8] 8 :=
  certifyBlock 0x5195a83b01e3e2cccb3c496da4662fccc371b8b6aa5c1536970a46572b0d259cc46144662a7baba304b058b3f78dab59024ce898ca8566cc4e6ad9278450b73d22b4029aad5305ac68656fe53ac5069c88a51a1254a156bb98a63e702b0f0bedc99d9aae3a8c5d00261332054ec632b9a8c4a31d8dd4f407a46695c0dd2726386a13614cbe62c2a6ca0dbb6991bf80524c22e7284bf2a93d9a8cdad9de640500ca04a90ccf6243595631b7c8c067aee5eccf064a5238710964b5b851a8c969ea46650c5790a3bc92ee22d4b04ebd9a363ab95e400f9ac205631b99972697563064276d0a2f05d8499a098daaf0d221331ee1aa4d73a7c562e4b59bf2d409a8085cada9095ad8366b5e43e8333180459b73b88927b355e540a1890f256c3b4998ceddc486394f2802c2ba93749776b1599a93d40304bc84d76a64ad64abe3024da8b052f0bd2b936306a75e1a004751b4a4ab715a764c1a2683064a09c3202bc28bd9998c5abb508da41d032c5a9ac32be4a056565cb0cd9b3b00a913acc19d6451763696d007bc6a9aad0364193e423a352fa00a714f1b27c90959bb65c900b048b6aca8353c1a5a3bd9de602b14ca844ef4aaa155c368213898bbb0a6d4a951abf53a56462f890ac40b28bd4c0d259c625d6483975ceea884d0ca6a3791a59930d0e502bbeac96c4cc096b466f9b32800ee16b552c272f41b38715e3a8ea453004e8531a7799ac3906538b10c1eda97670accd9ab4090f4e8983c855eab72d8f685673e23300c07a416a9b932e78c45b1d7096800a302c5a5adaf5665b980771cf134a465903579af65aaa3c88b25033ac44d766f28bc248ba4a6200d2e1e9bd33b0a18ca366c5821b5c4a1e9670d2f5aa4435658803261f22eecb0b4b95ada35d9a8f026ccc204ad05efd076288b64f5a8e18d0f1655cd83889b76aa84d536c6b02c655a4c5243c3625ca6da7341c6ebd95ab37799aaac0104e5a04c83 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p380 : Block 3 [3,8,0] 0 :=
  certifyBlock 0xa54ca83115456308f608da809eb4ac5f54766ad9a2e444f426b0456683b22e6b181715f0a8d0299c34a8bd3db065ab650370e628c12bae9c4e60f2999888f7b3236708446caafdb26b51c25d3266ac1a03c15b725c86a20c062fcd1974b0659accc95766ab6f003a2610bcb0beb62ec086550c0a535369cab71610b325b716384d0a82e713326f6719eb4362a4606d778cdbc8302cab68ca8f8f35d9036166370a04ad4c6f325b9941a883ab2348a40bb034fc64623579581deb18826a5aab19d705da26e01412b968cc36a84cbb6f5a55f90249b228c0f0a5ab0dcf1644528612de6ac5c0752e5a928b4588770d39a8d67c80c11a56a9adc684294cbcb3b30edab268cc2498f5b9dc34e536b2004d6c0b3199e354d0b8974ca92b15f3c4b65a92e0d598d142d27c2aa59a10358d446b1dee50b9af9c1a92c1735a8c864c93602f9b3ac5b50b94a98979dc1449035a0bb04c9836abd1962677d014c7b0802bb15cd8ac96a4a07de6c40403a824a8cd9c1aac3b6f5e4d8602c285caf4ee2e7376c57d233002451aa4e9d0cd5ad990625f8a1036fa805d96939ad8c8c70065272a822ecb284b0ab3d9a5d90060e536bbc44d05a956fdd8d07063ae812ca855eba0cd6ee070595a9425374a84a57a193906b812f8f3da794c046aad6a62ccbd36765f0025a04c8346bb6f4d9934e005d2308bb0a85c964552e44138f70b8967bcdb886556ae2f62b794086c4d09b22315adc9796c19a4d90300e8a84beb (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p381 : Block 3 [3,8,1] 1 :=
  certifyBlock 0x6aa5d0d09ac686c4f6a0e0839ef5acc0b3776a5e623af472a400c84ad3d84668d9df0d369ca04ea09c93b6629a423599def00416ca2b5ac56b68a9b3dc26304659c902fad23b398fe118439143751c0c29b58cf13b59576ab1d6be92b00025b240ba2f91a6409774ed0c6b2aa703af2d25e7971d53da620a30356b3acd09162dedc539843e8283b68c73d4c6456a95e313640b0af4dac97a8d665ac0324daf0c6a305573e9631684c0bd23980b6a1eec9064d467df3e158c0af6385a024ec3a6a8dde46079540080efc69a90ce6d9a4afb59de420500c0eb551ad9c24693bf65e500ed07a72510a539ab4456760f7b019c0aafc6d9cc6ae4265c0e455282b3a434e8419c9a1a3becde4d8b345a80499bb3bd8983b155e9d8a1f022b4f034f2a5e315445e9d080a7b2ea6e4333485388af8633111c4c8abd2ce6d9a90ab59dcb40502ca03b17428ce56af484d634662ed00ac96ce62f5644697ab80b10eda0565aa0daccc561708632b23afcc4b1a5b294a90d4f9de3406a0bbc0a9a3acc348c5557636ac99ef2024aa4d824bd15ea55acde722fb404f151664bb846af963432d68a804b064b96ad9a5e300d226b33bc458fa4e2e53158779381d0ab3c4366ab112725f5c015af4c4d07aed610c56a64dcd6af043192a2b9eab32bd729a8ed646036425a332c46a93b0aa4e110c6e77a0c3470ab5afa0c25a995e25e773b112a1c3518a4cb5a57186a236b900b39c4beb6902b68cd5d9026ce5b32204b98b753d96b60f3b3406524b12a5f3352a351f885050390916eaf1b725f3649b2a12f1948ee4281474d0ca6d9abc3b59de42a500c22b5516742a468c8f3c370672c2a2eb2e5b36192c3e84569c660aa1f0a6c5f1a0a2d00ae856ca5b460c7cadcd0adada3a99dcf00418ca05ad9bcc25acb74e7915d88b8ac455cf4262b1e056538ed9eed00069c6e66f5a46858eb00cd52c0acc75b065295a90dbc3237b26cc02ab (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p382 : Block 3 [3,8,2] 2 :=
  certifyBlock 0xaad3d74768d8515044af39a902ca71ce85cb90d19a8d54b4a87bc0c2e626696ae3141e4d0343e7a444f049999abebaa3dc4dad00c205551cac96b6536a3db81ce3e81b06ac4a72cd559842e26911bb01685ecc1a365cce5869358c7d01c4aa926a6af63c54f95e3b0da3010046e5edbe6d94ac09124cab09c01b14458cf5dd96a2989152a0dbb05d4bcc6661ed8b0396001971ae9cab5b341aa03a99de63ed140b04ae954e6346886678f7c529af085b683983d9c0746c846525a7313256d3f06766a986ce2200b385c466b0b2f2d79a36402b64e8b44c85a9a3afb498d79e2e76452205c06adac6f98c5e2c83395907240ce8ad5c99cccb686ae5f83f108a169693a8bc8c6635809773e612da30614c0d26ccd56a50241eecafa834af4735e7686876523235ace2b05186b22e86778ee31602d1739ea6a848cb5692f4d9dc3026ab016b4d6d2bc64d580a3c37340181b07c125a8d659d9b9acd4001b4bb04b98a1796d1a42ece424d09c9031ca84d998fc1ab7697730400b0eabec551989d392b388e9763470c4528c32b67544e61583391949bc6b97c52955294e47864daf408cc34b35a6a2a35a5f90233c4b3016b49745ac241cfe61d260b32c8aae6526a7c28634de505502424eab16566a9988571aecde45010f32aea9a5972ec8ef4f990803298d170c2b5cc95ac43999db83e7b84201592b9896f999c622d4dc02b39c1c6d5a64196859c10eb3f4a73a884f0652a1ab23bc0dc4d8b98da85 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p383 : Block 3 [3,8,3] 3 :=
  certifyBlock 0x591b6867539a9300343c10a6a6bc17b4ba2f518b8906a9d10ecc86b11cf0d186848459a2d920c7ac859aa3294d1acc19de3cef28b1005ac56f68aae5842e63d12349031be9cae4e41e5517c0b343a860b1bed4339f66196b1dc190c94e203b1767035a9284c02e3daf1b2a85bd1b96b6560466ba75dd21ec203453d105da225aa1dad4b59c00abbd4413ab58d86acb56c46b85ac04f0b1297619a5d902422da83beb6504746093a2ae34f5ca506cbc4bb33e86a73125f8a5592b3402b1590a5ac75645602927de6ac0a0a4a8b19c1aac35ef976026373284b11bf36642586a2ad5436d01a83a993b23564d56178a8c6bd2f1b06124e657629a0ad8690e5a0eb31bf2aa6c0c59a5d9003cc5b6ba04a90b8bbda5b7b19a120ed1e9c45b4f44ed1991aaa22f74e7003b29b6846c63497366e9e300a4010844b06a6daf928b59dcaccb00c0c5bd7aa83b06a74b502992634230556a36ec36d19bd35cb485c6826c5b044c509562e6b62506a98dba8cb05972ef19aa99023ce8b44b05aac3b250967361a9ebd4fb68101ba93724d7686558a01936ac7aac4a8b4e65a423e2c8710b59c92c6b1ac3298a8cd5d9136ccf16ba005923f12655f46a212cc0bd41aad531cee25795a661c04a8336f1ecb553acc188dade906a511028c876b24262973e3b59176ceba2c100bd6bb5c64198641c33a000c70abb309ed997e1a5445a80c93f3172ad94cea5a5b7844363d06bc5ca8690cac9a422f6765ca0253730ebc98b5199a1f64f7d03d4f2a8169516a26b111f84e2163c043e92adb2a9f459a277646e2312f94e2c0693670b651afa8c5e4db200322b69044db8f958e55337a7306aa2b59046f5ca162b619354eb1eeb035b1b746ae959def603b101c22e8493b4b95ac23599dc602fb04a2a459b336889b48a7d7740a3c90f25f1a1648915ab4f9d3930074b2ab10c98a53a0e884e40466acd9c1bf3c0b9ac8da6764b7028344285 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p388 : Block 3 [3,8,8] 8 :=
  certifyBlock 0x6b15d82ee299130d62947ce9b0652ca302cd191583865d44ca7bcabd09edc99dd4e020d64cb126a71c99a1029a8c558dde4b2f9b32c0652aaf6b0d581858e950dcc2a314ae5715e766a0c800292b9741ac5f068cbabcf8646aa33f1d441494eb68fcaa64358093796d98c230a7060dbc8c9a4c056bdaa9ee303ba9452d0a1d98ef541de5428b00ab064cd696a23ebdcd051204cae4dac1748a8e5af913632898dbc056d65ab8f1a2c01a71900ac8a85aefc6664acdac836150b6a0cb87b936502e53d22ad876931d47b06cb035395665abc3037b289842abc11bd26644d7ad606cd67d0d1aabf251638b9558888c1447ce6c2dbf14f46483b5ae95e632d40a0324d048b5b78dab790249a8a8cbc546c5f096f196af9515a88ba91c15174e7b99d786ab866036a0a302614acc3ed99566ec43ca7a730084f06abd8f643b405e4988aacc85ad79daccc22f655da43929ad0b159762abdad45a6e0639884009f16713ed9e96b00ab396de804cc83b1943335a583aa5de83eb980c84b1a3b2b495e687357650aaef203c1a52a2ed5d1107e56941a66b2f52a3962d9d718432779b230d9f04a8b50d8f99a5f90234c4aac16b6123cbc59d288ad980cc5b8ca43b6f44cc16de2646ac0525d48b89a704d42f66718840639c518dbb2be8cb09b765a58310bb25373280ca9c4d5d0644d63d82a2cd0b180610ce83ebd599aa354da910ec4355152c2b3dd94b0096be49a80ed4b33e6a9ad835d9ae400d16ca30ab33ec474689552e360a5c280c756f43398c5c4608889371974aee4aacd1635648687dc292e96906f5926abc2a643b405e6bc5b33a044d7674bb16a41401a3ca72c2bec4eea58c34a971715ab012bcda01c58b9ad08a500ed5c14a61ecaaf590ce6bda483b59dc4a2502c2abb50b8b96f995cf95d20c8b291c2ad9ab0d499dadc50115249810ac4aeae8aa4550dc7d2500d0f3302c906ac97690fb795cace600b203 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p830 : Block 8 [8,3,0] 0 :=
  certifyBlock 0xad868e675285844a220f6ce91eda6b632b315d90841e3434073b884e859a9b2e19b51be91010e72ee5af6a640ab7392b615dc124cc68ad7aaf325694183e64452cc2ba9ba9696d0b1533e88b80f29cc131c5968f9aa14cb96df392b348a43a53b582b16b63f05c1926d4b328b11af22af664848506dc936ec02bb1b5a3f78d30a42f800a98c27062bccdc16d1ab15a4396a3801b14ef5e92b568884460c4769adaf052ca9a3a5373995e709129c82404ea366d1662e6b7e4142708ba6c654a6cbb21a25d5a889000ebb47be8a91d49c166815f893336b306b11396cef8e7562634dc9346230a904759da58be65b010ce9a8b44631b322576a8ae30764ced67280c285562986ad92f311de6073ac94d636794c674122e32989a81c08a536726b7b088e1b781343cb18266eacfa97d1a5a1a40235c0cb45bd8453b1719a870935236a4bb4ac98ab06a41f60862f73b3369b03c684932ce9a4d0c8f8d653411c9bd0a9acb6b59c58500b8c98316b4d5b1ac17188871e1692da4a2efbb33d4999689cb8d64076367142a7035a31762fac1894b80caa1716ae3f4633926a990ab4680010eda6d5f03189b5684c56a0a04bcef66bcda34994c0a4db13c3988aaeb18c73ba42c36762904b53e8029bf3457a4c905662d9298aacd030bed691d641ac6304d6dcaa012e94ad5ee266d9ad63d2b4c8b051c2610cec3f55da062c63d2910dc88c52c1928b8e56a15ed3c2d2ecc45adc5a324995630dc93ea04bce8 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p831 : Block 8 [8,3,1] 1 :=
  certifyBlock 0x6aa3d0311d999abd62267cc022d49446b5cae1567a8a6db3330a4360f6aa2d58c45ce8a7ca6b74171c18b172e4b5ad6958128f988cf1b14c5362ab86870d5692d2c8087b6bc7548c5da042da49aa3af0095b266eb351a4ad896a4c7009c015afa8cd586ad848911dc62732f0adabaccc91956018ead9222fb475aacb568b1c385888fd0e170cf1c574e8955ab66128ab340043b2fc28611d499ac6844d6dea04daef6ad653b888c5c15071927282becca9374a99d9adc80ef1262f11474daa0ed07aafb118d5dd098016bc155ecce919a86a5b820d3c4af14eec8f96b5666a2db44110c7a84671ba94b6e0404b5684349c02acad35502b78dab99c66485a3402fbd6458a09695870dcb92d18acec4adbd5266d9aaa3d2b4c8b051c2469d32d6f5a66400771d0b0322a5f1b50aa8e246990123a7cc1b05b136b02ab55686f604deda31246be99d360cca5582563dcd1a8c0a56d396d076663fab33a10c84c494983533da8f7562e669301f12ab593b6660956c6b1dc190a3ebc28aadad6cf01970da56894932e131a90c4d2645d2cf956c034387a2fc9a3d7d188c9b599400a7c68b845ab626c094e8681dcc90fd71b4a62e3f15d92a70428ec9a9d73148b9acac987676d2404ddd1083a456713556b0ba7b1827292f0cbcc6593b705c919a871e1590abcbb284eea946b7d6d200da744c0e9170a733ccd56423151e019b23a8b47c966509f1de9b819150cc98b22dbd36adab618c844615dd026bc68cab3d1990695df4e24076347a02b5866b4cc1779ef009936a062aea52bedd9015aad78f398138712cbeda9a40bd93869615dec204c46a933cc4766a45f5c07086a6ea2bc143682b64b9911033ae538726c54fa7053790bbb95a60d1368a85beb4572b668984460cd509adce8b6bb95bd9d840525e99883301f14d934ec258d7eb8c8044a9f42efb54c0e59790c6839ab231be91ea5edc7340a19a8696359363cbb08 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p832 : Block 8 [8,3,2] 2 :=
  certifyBlock 0x5516542a4358c338b7ca7ac902c5983e9c59de66829301e5a8b32eb509d9bf19836855f5902a4b22aa6bc5732a690d446363c198dce862e4736499d7ae2c25d4c0cdbc6b506ac4f6962643607dd1be61295adbd5b979846ac8d2233c001e9c1aa8ccc9356844615def9abc48a99bcc958d9a4e7d772d1a09c025ac6673d8210c60066525ce912e62b428c77696b85b662a704cc89c2d5562ef19a869611df3a042acbd4a8e6a5c99867543dc6cc8329530a55b274561a08f8285c8dac4ad0a343d76aec789130ed18ca45b135f02b568886960b9363edc46ad1bb22a58e66133f4d8242810755acaf9e9dccd9888d50ab811a84574f46ad199aa50689363b2ac9b16c572d829a870909bf3d4d1a8612c2a2e95c36b608f967b81c6d52cb9a2a4c378d2608a45c4b9c052ece829a932b570cb951d69006c28629291d56681de42cc98dcef4aea35b10685d0de4246726bbc0bd04ed51a2358d98b84aeac4a85498467266d5ab572e4ab602ea03c18b6628f5da901311db3d682e966cd11ba76b0dc1e2408b3460e952d3a94a6bd8693df506c96b1ca6afaac4761586405e3a06a47c2b6ab5cdc29c4886a6153f6cc41ac6ab4535761d90a8977caa9a90045d0a66bea6766230053b1d27308b53668392e15aa35c4da6c6b0075e8b58d4968c92bc1628f981cf1aaecaf688156ce31d5b092edc46bd7398cb02d5879896cd100a9ec55a9cdd981a4ae55e90c0baa2326a8b29bd640de2a5e44752c1cc6 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p833 : Block 8 [8,3,3] 3 :=
  certifyBlock 0xad1598335bda1b04e20e7174a6d6523a999adf14f82e33c4328c2d4dab8b9b28f565806a951a00129593b66a2b6b5bf05f8441304a4a670b683a5c868424e3d0fb0400abf3ad7c64d98b6a0151b00cc24562d3da5e4b39c23a80d919cb188a6d6132d629a901bf5dd09a8331b30acd52560486f475dd21ee2465acc183e5de2c483940e7006ca9c6e435a57605a99b12a26341cc44d5b69316dda8709382cf1b12a84ed55a4af1a2c2804790cd09aae572acc9f48d8bf741314ea4da01c5aaf598ed045a35d3aa5240b085e8c53ab519ab2b61093604d26f62d4735eb685b285242763f0a8356b599264b38522de548a36706f4946356652efa905f1936a4cb835eb61033625a871115a8f9b3b68aedc8c95a3d54e75f8d8ea09c004adcd56676865e294fa360c4bab46ab999a95776808acd109cb0c5a565f0a2fd5a1b160b93304d2acbe949a331ae75d0636065368b844ee41ad67c83a9950c901a06aefa5a468c8fd99b815d3325af0a80bd3558a31689870116dc6acdaac4dabac2b48f1622576aed40710166b42a365d5753a5a93033e7c6e455c8d5da5a3a98d009ab068c295eb458ab5688870bd612918dcec45250d5f39a86b68c0c27d6b141c14a679485784d793138b0cacadb92a745b792b6631d544298116a5abc4caa4ddabe9615c0d181cc8c96a0c5f1685d789333401abbc74ed65295ab83c181d506fd28aac4ea5a63149e3b781102653c2baba6dab34365da3f1e1590604b328bb04ed9b76320d4544076245a2a692a664c7bf9c18ba3444b4a0ab49a531a0b8d8b21e77950b801c95eb690ab156886f5b810d1b326c558bb42cf6a45c0271da5b42aac4ab46e5a522263a573a8c9cd0305d1cea366525af85a4a0e0070ecb285732abdda4416243f618dc2946cbb0958d9a099ab50eba061c1be840da57ca36348b54cc1c4c454ef4966a7b39c215c3949c6d2845adc5a32a193869615defac8130 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p838 : Block 8 [8,3,8] 8 :=
  certifyBlock 0xa526a8d112858b04e4dc032606dc2d6699b459a2ec0f84722022afbda4d9549383aa25b8906d2bb705afa9a5e424c630351d419abce8669bb268ac675eb6002253741afa93b96672195aed8c00b4a0c169a57cab3f4943c595a4380d42b06bd3b18a24dda2f0591b4ad411a9b30acd292956641635dc99ef22ead93f429a3224c1ca4d831a9b68b50a17d246af583e53d6508a2eea56c6b60a68f5705c112d9acce865139436fde6ae348a9f306ca05bd5a4ec361a26ab5f8b1294a1c1a72b8f29a9a360b942dccce7200c28b6b5b16951015f83ca9b326cb31a192f295a5d4115b769e9043a90c56ad99da8400833f2d26b49ad6bf35daa85b99231a46300c2da55c4dc181936aa916dcc068aefb19cadc6559a4c03d5deba301c269548ece66198ad136a4c3f4a3168f5d2359a22ba6001af5c6712abeb626317ccd681936469d48c0aad2aaf68cd589a115122dccea47b68c1328c4b78856368c69c1ac9b5aa4eab1639c015cf9362c3b06b13b5829745a870a751363eb1a8b1a3ed2b4c6656962443620b0eea5264db88d3790354b9509809efad43f365ae29b408d5c3610ca875daaac40958f871e15906cebb484ee419a0c1636b74422f49efab25f0b935696940af8781ed98322c5ea44eca8683c15987dafacc129beb4582b5689844356dd09b3b28c96b8c5d8ce60c8e71d2728b16db1a4cda88de23c6055434967a71a9a5a6d48358bf7941911d2b1c0a6b69732a4cde01916bd0d681b1a97d312ee636cc554f9009c8c81c58ca668b204bc18d6a50bb3a875f2bd8c0a8c4ba1195c4d1f322bc13b663d5dda9295b82812e83316ad54c62fdd91418aa9c3d291ae52ba4c4a4cd6c2d622d413b11c0c59d2ace55d86803a8083c0daefa56458c0a98f688dd5901aedceca99b8c6b2155e16a2bde73c9c42a906914988eb147900df4a66a02615bf46ab22cb708d1dcec852844eb5cc43521a8695b892a3ed1b1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p880 : Block 8 [8,8,0] 0 :=
  certifyBlock 0x4d9cae31791ac6b0b0180a099edc15671272a246010b7ce62cd2acaee694a51ded08399602414caafbe85ed2b155ae304c1af6984309bed54ea656b28430b346b98400abd1a94ca997767ad884cdb8c100bed39866c8c55b05c0066a310a9a6b68dc36a1354460cdc606ac6fa9a3ecc34644940613ded9ee0c6b966ad24c634842a92d46a30cc7c165eb6b31ed929055b8fa000ecc186accc918d8445a8df53ebc4aaed9d031692f5f849306518ea7166e4d7c36a06e8d515b25a4402b52958dcc8bd8684063ca6b0ec6b6ad5f340b1a8869e1644ad44b2fa5160cbd9976a338f750b34a12e52b64cc773663a19004f50e826fb57a6c2b46b82c89919501c3bb2c2d45a2d518f86a5f8db3a4c1284d4c0ea3216368690fb09d41c6a472c339da2595b834f12c9b422bb943d8c0b68486c0e7c4a94da32b2f4732d55da869138daa18dc084eeab24245b90af4779800c826db51bb559894aaf90a44cfcac1c3ba86912d5dc4cc35a2b2a427bc0a5a4532f5ab692f60cdc198dc08bd5b0dda764b532e13dc09a80c44a93d366ee2406356c40bd3102ab6fce75992e41b13a9010068b0aa6dc4c4f641a92be15dcf181a88a9358c56b8c5e54937068b421e9a735ead1ac250e1188cb530d1c46b0a2ba4d3f7d4585600c3b112aa6b60cccfd9a470115de6a01b4aacf5ccc65c95e19d2998e2301c0acf43598c5a21774644c1a3426da71cd83596a5dc786c2030342abb286102d7ced6af115c76a411aa (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p881 : Block 8 [8,8,1] 1 :=
  certifyBlock 0xa52695390905e2b9b63e73340685116b026bde48a5e0c0cecc62af6aa3af6695b71448b852b0e61f0a5ab0d43119662a5efaf5044ce8bd29ee62d9335ab540048989c0aca99f42f528f6825e6433b4416eb53c66d17689483880175a2e9cac16c662d8a0d684dc13f3d6a3294acc4dc258d79c46352f600626a651a73295c968a4e34dc63af2c3610453ad6de368586e180cadbe9c135582a4a4f688d81de62edc6cb183b44498ed5e44b53e5042ab0b15c3424ee16887de4ccd0312c8690ca9d538c68aa5cb536bc016dbda56b324d8d6305c1c4622ace9b313d996bcda5d4115276b68a83b514d99ac5c407ae25007a8ba6f628b6fa52cd9684401d670ee02a5efb6658941a1014f8a35af132aaac3b0958d9a4f53e90cda062f1bd6a0d273644e839eb98ed452acbaa6116ac1af869e769102c0147b2f61a2e4c4d1815f5436a3326a529b936aad58844896dc62edc0750f550a26b27e513b74b6042b6bbd16ad5d81a3e45500324a2ac32b156962af5c887027892dcf12c64ac62d2d9d64c5aab794f246230b90368315622dc1d91026ae7c83c6ca2d954d986ae08b0c6a6f10aa6b6b13ca5f3e30356901d4c1a861236a94c5f50f646f9a99c1c08b734592f560387a5e6130d2c148b535ec955ac964400aca6b839efbe846b336693d44601dca98da70630d2fa886858b618c1f5b6b243b133b5c5915ae2192fdca0ed0885a8af02a5c5a5299ed0023c1b84c2dc664ef5da108e152b606c26bbb05ad4675f2e810e4d6524b182cb0b2625a37488ee05dcf06728356bbb35ad6a29c50384af189068c28631bca6961845c1b75a4cceb4d7a342908d8175311da706eae9c293dad8d94704ce554aea2a0f1aac497ccb55ad8196d010126a6e695a8cce422de30456de63c126b46c5ef958db40a7ab54cd2290c6c33359536907680dd52f1a2a06e5926959cb9a3c6ce643b3005b4a5afb58ce418c6ab5f1201d4ac29 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p882 : Block 8 [8,8,2] 2 :=
  certifyBlock 0x4d8a2dc161a45fa483ae5049aac4a99f3c2bc591985488c030dbaab52cf15ab54786e604de53ea180c13b66609dda10158b3ecd68ab1631a302d5bda5e2da54cc26e072493b50d296245605c116eb2a1eb654bcdaa4dd1e058d6435a002ee4dab26d4b5cd12f611ab6068c29c19b6f258927523df54ca2c523252e5a62ad6105fa8d51e4cec169571a992cf697847022bb6d04a30a5856d5ca6b6b2f90140622bcf1ad49efcd8b9265a0230662adc05b2e5a6c8f6155d9042d2d9caaf0695b162e49a3e421f306896900abe85dab29c6d101e15436ccb18aa5a3edcf16270978f6412aee141b12b66413947e1a5e2109bea06ec2ca9a2d9c8d507878984271bc55ed6b02ef196871e15109cccaa84ef4a75d920a0625b89b4270b316329d935456b5a50b78c91b1aac4d76ada4c5388c402aca5d4e9c85e846b4351966afb3893304d26acae5992b41d88b19b703334417052dccc9d699889a2719000eec85b2f5ea975584b864e32c7342cb0bd6a8dd6441ae294c8dc198b331caab132d0d58db48c1b8f245a024afa93d299220fa6154401ac9c8b71a544275e3d81bc690ec80285bed691d641a9e015cbd90328ccaa9844cc161e437a4839b3a6ea05498569373a1ad39864dd198c0c5b574a8299685870af1ba4d40246beb6264c935ad705b1dcca0112ab0fcae95a584999d380cda0ac015abc1ab141ce9984b78ed17112a690a3360ac990ebd1690e166bf1b155da28b448869e16c2d984cef (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p883 : Block 8 [8,8,3] 3 :=
  certifyBlock 0x6aac8d6512238700b618e9741eb5f066a46625abf48b8387133b05b573ec2a75b388320b93196e246a6dc7333619abea615dd004b128ad7c6fb255868700a320dcce244aad551d24e1ac364c83af0e72c1a6f4586a5daa12e5c00529cbb68b285da415c49e2f90bda604dccab10acdce58d6648d24dce007bc1caa6569971e5bced380d0329c42c6d64ca0fc1a8ea2d518096ec87beb54d296cda848e11dc9984c2cb32394a938d95c1150da8982beb6aa9f0d095b95e1993acc3c31726a9c6838b6223478f7024c8cbc6b28b735576893c1138d909abc4a631ae93726935629371ee3ca170b905183e5aa24fa8f73119ad1c4b16af3c4a68766952d910b85bc0bda5f13091b386a6152f6a04b7046e5f3c08919aa350cdadbc62c1cab5cdc568e863911530f9aea85a98cceac9c5a5c68c012d96732fb285f328b6b0d716363e604d129be99ce6313546550a3dd2b28c045583da437664b61b364ab003cea65ab52a4c8c4c315d3aa6bab001b1544daa46b6cf05f820f06ba46b11af2be56644c0d1640222ea47b706123a7939be2154291cc1ac6b2ec345586848b15ebbd2026043c1a54ca245d3181ab8da92cdc6fb9640d2666486a3deb1f1d45b2ac2855a26f193ae293634e067b00c2c615ca6bda905e48d272cd04a4d55f1b2a19a869138d8d3c8c2b62e3eb488954eb5e67473241a84bd9aa831a90e4c0e239f1369045b2a4ae6b38d8345de452fd470085e8a902f56964efb3810198da715ec3edc9ae0b4e1e44d662b124346f6692ed8c66215b7327b84170c55b59c1895a108d2c3f62a6a415dab102cf1a9844e15476cedaa85725a96311e4880d0314d988becc6ca2b3d7e296a2e444f0345286b6a68c5cb3f2886da3464174b89bed4574e419ae2a329d90d412e8459b7029ac95e235e9dae2ef08660f64c3549a4a818f7a11ca7170a999ef536cd762bb018d2b8500459aa91329df386f604ac6d4dc08 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem p888 : Block 8 [8,8,8] 8 :=
  certifyBlock 0x598c8e2d7bd9930d489813349ea591b0ea17684e6ba940759691ed670aed68e8c50a96313349c0a81a55b305eb6b3131e1620f06ab46b17b4e625d6f1b08d3c522c80a9532b569531b76885780640a7aef5d1a5a3359cdc015ae8c4cef1abc136ac3c91b6844615dcab6bc68a6cc4dba51974efdaa412028107c16b4e695a3886ae775003e90c44d9ae6b8a916c2f0494839f1b00bed45aa364c9844e15dca1ab330b323ed6138c45d516a0a7d08ae9c6948d6b53e4605de3cd02b4328b565cfd156080b0863126cf12eec136a6295dcc92962b376048c6fc2da0f5e6cd855952403626e06ba7239958c56f930ad4467028cc162fcce2d78f66ac540a0dc84c6a5a845a2f54c992f60cdc19adc2aad9bedc189b74c0915a8e1c9c4262cce62f295ac410a322940da8066ea2fa70d370c46264412ad2c2a5356d2b1dda9305b8bc604b328ad2b9a46ad6764463394c9890af4efb592ac5d28a90785319872305ad68f9b25c4e6e5300e796a009b186902af2768485cb935b71cc6bd162d2a5ca4868cf62ce4062435accf1355665e0787710f43222a4d662ed656841ef322c41429caac1368ca2434f569e16dc1af1a86516c0bc6c6559018c01eecafa88630cd9ca998b0af8d5d8c14e2ad669ccc60ed26100852dc3427aef6ada8cd574498445b8a06bf32f04d0a19c6de14de5d8400c26ea87c6a557327c880af5a34c5d0ea6bbe8399d5a4779430961a4033ae94e862c5696b6130b4bdcf981c4aab0d2c3f36970c78b6b803681015edab39888d4602e67d52b80149528ab0697b0ee6d163bc02f1189b18c5a2cf213870df5936a4d18a56d674b8f1988c1a71900ac2a8562b3a6c6c935e42a535363c31c8a564ea319df5607b808c59abc426a846cd49a963c4601df398daf0af1355c1a9994c0de5d883cabb2695b59516285deb3e39a8272bb15a83d7cd0a460ab87591202ab87bdaaa6d4b44de01916dd0233b09 (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem all4 : ∀ a b c, Letter a → Letter b → Letter c → OK a b → OK b c → Block a [a,b,c] c := by
  intro a b c ha hb hc ab bc
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact p000
  · exact p001
  · exact p002
  · exact (bc.1 rfl rfl).elim
  · exact p008
  · exact p010
  · exact p011
  · exact p012
  · exact p013
  · exact p018
  · exact p020
  · exact p021
  · exact p022
  · exact p023
  · exact (bc.2 rfl rfl).elim
  · exact (ab.1 rfl rfl).elim
  · exact (ab.1 rfl rfl).elim
  · exact (ab.1 rfl rfl).elim
  · exact (ab.1 rfl rfl).elim
  · exact (ab.1 rfl rfl).elim
  · exact p080
  · exact p081
  · exact p082
  · exact p083
  · exact p088
  · exact p100
  · exact p101
  · exact p102
  · exact (bc.1 rfl rfl).elim
  · exact p108
  · exact p110
  · exact p111
  · exact p112
  · exact p113
  · exact p118
  · exact p120
  · exact p121
  · exact p122
  · exact p123
  · exact (bc.2 rfl rfl).elim
  · exact p130
  · exact p131
  · exact p132
  · exact p133
  · exact p138
  · exact p180
  · exact p181
  · exact p182
  · exact p183
  · exact p188
  · exact p200
  · exact p201
  · exact p202
  · exact (bc.1 rfl rfl).elim
  · exact p208
  · exact p210
  · exact p211
  · exact p212
  · exact p213
  · exact p218
  · exact p220
  · exact p221
  · exact p222
  · exact p223
  · exact (bc.2 rfl rfl).elim
  · exact p230
  · exact p231
  · exact p232
  · exact p233
  · exact p238
  · exact (ab.2 rfl rfl).elim
  · exact (ab.2 rfl rfl).elim
  · exact (ab.2 rfl rfl).elim
  · exact (ab.2 rfl rfl).elim
  · exact (ab.2 rfl rfl).elim
  · exact prepend_one (b := 0) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 0) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 0) step3 (by decide) (by decide) bc data3
  · exact (bc.1 rfl rfl).elim
  · exact prepend_one (b := 0) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 2) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 2) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 2) step3 (by decide) (by decide) bc data3
  · exact prepend_one (b := 2) step3 (by decide) (by decide) bc data3
  · exact (bc.2 rfl rfl).elim
  · exact p330
  · exact p331
  · exact p332
  · exact p333
  · exact p338
  · exact p380
  · exact p381
  · exact p382
  · exact p383
  · exact p388
  · exact prepend_one (b := 0) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 0) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 0) step8 (by decide) (by decide) bc data3
  · exact (bc.1 rfl rfl).elim
  · exact prepend_one (b := 0) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 1) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 2) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 2) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 2) step8 (by decide) (by decide) bc data3
  · exact prepend_one (b := 2) step8 (by decide) (by decide) bc data3
  · exact (bc.2 rfl rfl).elim
  · exact p830
  · exact p831
  · exact p832
  · exact p833
  · exact p838
  · exact p880
  · exact p881
  · exact p882
  · exact p883
  · exact p888

theorem data4 : BridgeData4 hub :=
  fun a b c d z ha hb hc hd hz ab bc cd dz =>
    all4 a b c ha hb hc ab bc d z hd hz cd dz

private def loops : List ℕ := [
  0x29cb0357bd968655812eae8d2701466d428251121e3694fd6a182b234908948c4889,
  0x19691a6dd4888ac160242e7cac157bb06b6c488d801524daf41b3a89402ce20490b6,
  0x29becd51d0b6034d093700d9f206c572c3324fa971e302e17436b22ea93d49d9add902890d9cf0ac19866ccf0b46a9a0a347520f02bbaf4172eec656b6663b001ea06d1267020193c0344,
  0x2eacf4e6378d99ca31373091680acc9a3ab2245d8d0f0d3d4d9b1a715aa64b5059a1dc8b429cfb00a6abb2a6f478663017505d422ec116b2ac594251fab9790dac3bc00667020193c0344,
  0x12c18b4b6716a54eadd4d88ba91ec49398d690125054c639c2a2ba6fa12d2ad5931ade2e093b03401da5d198ac199630782f53c2b29b6c5f05aabf1687641ae4003b85b667020193c0344,
  0x17cf036665ac95e05d360272e8093a9560c6970ee902be8d30369c97c1430e956e019e2ca9340cf122da0f694de4e0b6419ce270ab3197beb3b16506ac8c4036941aad1e67020193c0344,
  0x29aeec94217918055da52ad1ccc6bcea54e49ae22403127d0fb41a6acef2f5916b076220010f226d1aca99cb6b63e1a517c4b0021301565ed6b1ae712f66a0653000eec267020193c0344,
  0x2a672325c26693da4dcfac834301ab4fa733b88d5037434b280421d5b129cfda9e578f818b06ab42213b1aad01f88ee991de4d8f20902c46f2da437919ba3b769c12801667020193c0344,
  0x2f46cb946469286b64b52ad2e90efb32ad54581010d3529942a2ac13bd89e9cb697981510c46b3810ef45aaf6664a4d602dd3028d301ad3d769166c163aee936a801c1c267020193c0344,
  0x2a672325c26693da4dcfac8343013b6f51adcc12e8f9251d4aac5c1646f49a225c148390e49ac2ad1efb283a5346dd9896e04271287aebb6a58e64fc7a9373254019c00e67020193c0344,
  0x2a672325c26693da4dcfac834302bb714da2ae957118c2c3e7200a6d60fb34463119d52977426a022b2b1739a4e9d425ab00f9b49cac16c6b3901f76a366f92ca80045b667020193c0344,
  0x2a672325c26693da4dcfac834302cccec97265bd91b0e0d02a202ae9bb0d53c45602a16481367aac0f16b4c26349901e57d482ce2afb16b3039a2e5c4fe578c09c1aad1267020193c0344,
  0x2a672325c26693da4dcfac834302fb1541896ecd90a88f14a7246018b50c739d70fa5a692f30ed0126f4554296458f8b771a404a332aeeb10599c45b7a8d7aa42c1bc70267020193c0344,
  0x2ac15b326b8243511d82be72e80714cdae6d12e5a58302f1699ec0b2b553194658b80f7d073a6cc9119b2f2d39063ba897d28b750c016ec5732d6656b0ae30762af1c01267020193c0344,
  0x29ad8bf36479025f55a5b2e1880d2ccda26663974e8ed490421cbc15bd7a70b858f9593334b410b21ea653c251d62fab815770a6b09b56aee690b2fdd99010cd96a007c667020193c0344,
  0x126b1b4b958919a36d3726728c0d542c46b66362e3c2de41b3367a91a92d6c406662e05dcbb8f1e9b69bcd3b66b16420d7a012f09eccacc4f599c0a91a977b4b0019ee0e67020193c0344,
  0x2a672325c26693da4dcfac834302946e6749b36178c45721cca05c2a458d4950f97902cdd39ae087b6c4f138a5f8922648d41ac7caf16c5b0459a85bfa9178ed2c706e0267020193c0344,
  0x2a5b398ea5a5e7090e080e532dad6b51b344156a31f28b7ce604a016b98d30ad3899dc10e5004328cabb96c5a9cc439b43de504fa80111acebe5d64c97654e0a047a70088e242a4483149,
  0x2ead33663f8d99210d373099c3a92a0f2f5c09962539013b869c3b56c2ac75a1989a845e0bb8f0c01edc5a52664992ce330770e8285096acdc6c665b9abf78c1c042870267020193c0344,
  0x126abb70258da19b5a943cc1c3c555e8ccb1f859a932026d0c070a97c67692ac63a25a3be8d41130296a72aaf1f891a2373ac0cd005ad6aadbf11f76b066432500b06e0e67020193c0344,
  0x13b30ca6dcb6191f4382d89168ab1b683102d7199832547969cea131b9066fad8d858a4309366d08291be7cca398da3e80350d66a0b12fb5045a2f79198eeb360272811667020193c0344,
  0x2dacf599c6e13a957aac0f000706a672325c26693da4dcfac834302dc6849991ac15a81dd33831e9ad6cd9c18264dc1983d2b375a851d8a34a51bd99c35c013594ecea1a1a82c84453806,
  0x29c2d4f6687d6a5f40422e6a03119a50ce7ada177c9888c20fd0ab5256a5904d9d23be4df100e0a7a6d69540a938af766c0510e6029bd9b4fc5ac2c1258d7af6281b801e67020193c0344,
  0x2a672325c26693da4dcfac834302b5eec9829a5211225b1d6cbc915952a552da4b230131b796e06f2585295e692ed99ea307044b300bd9b1646ea8f9da8f702b13006d1667020193c0344,
  0x13b2ec8a959c676941b53eba0405ab4fc8cb85e19853c361e9008ad3a743e5cab6150b9043386aa8b57a704f564a89ada122fd2c3451d7c6c58daef684665001c2a9ee0e67020193c0344,
  0x29c2c4efdd917688310e28dc6806bc8fb339e450e696dc10ca9ad26bc524d925a0f6b37a24d4dc0a018427c8e5d99056a2d8aceca00b56b97ab066f11a9ed0652c00f1b267020193c0344,
  0x2b42ec942665716a34f6a8c1ef093c19c74a4f61a0250a4b082e7b57c6d3b05468bae1414f327a43cad50f66629ade381107694cb89c96b2f690b65dd98cbb8406a007c667020193c0344,
  0x2a672325c26693da4dcfac8343029ba83d79b2615e6394044c1c1c2cc115a6b58e434cabf707424bba9c9a4d0214466602de3327babb6e416ab13f768366c90096b047b667020193c0344,
  0x17a9635933097a90bb839c0bf106f6ac3709065580735b7a882e9c56a0f2d79591b58b89c0c4ea43cab5d99f5a0c88ecd6291d06c03a595acccfde361a100571d27068b60305a60054e64,
  0x19b0e3f0ab7c5a8e158b1009c5b6f6ac3709065580735b7a882e9c54a2f3725455e212b9c042ecc3a97bb36b497592bc560904a60c9016c692e62b762c66f09212da301e850a44c38402b,
  0x2e5f4b6f68bd930629350302090d8674c9598ac07ea4d9194ecc3015bd298a4d8ac35a2c6eb0da3015352dc52976e2369708e900328bf15902d99e5bdab3792d00a06e0e67020193c0344,
  0x2b61536e668dbadc3d253ca1c4a694cfad43984026a3cb6971b0aa15c6e6323d919a8044f0ac3aada546ad9b12e54990788c042aa0cbedbd7b9a42cda46410eb9ca0311667020193c0344,
  0x2a46dc94686913d58ae5d8cb890d25d8a4f324d61e568ebd0d1c0a14a59435b27696cd8900c82aed15764ea65b551a26b82b13eb028c19acfc4ec25696b63dc406a007b267020193c0344,
  0x2a672325c26693da4dcfac834301558fb345d96abaa3e329ed046254a53a0a45a885c179363edae7029c15cd9a0f6968c1de4340d0cb97c4e6a766f3658ec136ac0281c267020193c0344,
  0x2a672325c26693da4dcfac834302bb5540caa4d926a2cc83e7246c51b724d9ae3e2e5c110f987a88a6ba2f570da91da05788d9843ac170b6b39abf746366cd809412871267020193c0344,
  0x2dc1668eaafdd9941b000eb1c4c6a672325c26693da4dcfac83430184ee66a907dec8d14add85a06271b54626c2c14b8964e40352a7257ca8d6b6a63818b947640da800cd1119811892b0,
  0x1342dcae963995454dccd80a092935adca92f41388d7188c0eaaf1d3bacd651d6e0266f0120e622da9abeab9752d8b919500b0709ccc57bd632ec276a4e41ac5440aad0e67020193c0344,
  0x2f6ac3709065580735b7a882e9c58bd26682870dada4b0d9b5af0070b8f529959c41d428c7232284aedbd7d2e2a3d9a221270447c86096c6f327c3768466e8c1a8b140b667020193c0344,
  0x2a672325c26693da4dcfac8343029c54670ac75ec0e454e9ad281c99a30d0b6b20f8542c6a98dcc0257510a67ceb8dab4ae24001386bed3f0b1a4779d98ee0362ab1411267020193c0344,
  0x30a97bdab2ed8564d0c0ac19f112f6ac3709065580735b7a882e9c56a0d64c9b4ad3064e0042abe90dacb062932f961115df40aa34021352ba72da560266d9b73c006e0cc9c120c231590,
  0x2e696329c176610d8027a84b6fcaa62e64b4cd91ac63db4a7014702e5eb330651683b6707696fa8012f6ac3709065580735b7a882e9c55b593123dae23053c7696ba40c211228c89045d4,
  0x2f6ac3709065580735b7a882e9c70517b922551a1b0a463db3ac8bd5bdad0e9c5b59044dd29a8c2b26fad29b15da108b23582d4dc27030b16bda9f712e64d2a506b0310e67020193c0344,
  0x31bb0a9abc5d998cddcc06b1c012b60fb366b0255df98c198d1721124ea55827166d823536bac1c1c14bd55a63b7161b58472a4ab02c19b123769098ebe97045a2e9c2197a401213b8401,
  0x1944eb301f791a363dab06abc502ac2eb142231598984b7b491af06cb99ada570e2a4c3191a25244bd9b9035a5af9421b88f7932a0c26b68d3d3912157b36e359b09c90d0d00d92124507,
  0x16b3046d9f768f6419632c0aae12a46d5b02259e1cb94d42cc183b99c333ea9725e353890800e067255b6f3284a35b9118bb49b004a1ef44e5a5c386622013752a6b33252c121c4940899,
  0x2a672325c26693da4dcfac834301558fb345da9ab8b0e133a80710d74eb54a9568a4e6118f332c2e26fb2a550a4de1ac6119414222eaebc0ec5a1f73d990d8f6b2a0050667020193c0344,
  0x2f46c4ed434e568433b79891721d93ecb93d476368c1dd10a636bc2b45a557906e192338a7a40bc1c9946d696a2bba21775400c6cecc96c4f6ac645ba4ae3ded04a007c267020193c0344,
  0x19b34b4bb98d93dd50429672320d362838ab5592fea58922c7c0cc55bf25ca64dd221a1d913039f0baf5976ae20ae24c41567b7098c0d63ecbb067711a8ed28196b0311e67020193c0344,
  0x2a458b33223694d4faf79ad3851da56fa91949884e61d100e6a0b1edbd8ca7bb065aa55043c4ad0c01766c35ace5d02be39c8401ab2130a973b11ec6b666d8c1aef0041667020193c0344,
  0x2f5ecbb235917a84640bda7c49094ad9ca5c5a98204f03790ea47b17c2c56b3e5d221f648034ecf106f5324f59466a3c58b0710026abaf5b02ec6776ad8c1ba500a1c4c667020193c0344,
  0x2c6ab373bd89270155b79ae28505ac6a64f255ca1157373da8bb011462d5d124ada2c23540be5c87b9aace674a37363c4058fab09c1097b162f1bea6a4e6702d4010ee1667020193c0344,
  0x2f6ac3709065580735b7a882e9c54c57356aaf661c35002905a6c1b1aac4332c7662198a6e148d2f131b704a8696642181e353259ea0d73edab066cd9a941b802c39f11267020193c0344,
  0x11b17b70d666944a4e1322f26e053694389af1db9562003ca7b6a217a3133558ae458941e9c262c1c95ca7a8ccf60d93509b7444029b96c0e68bbec9398eddc1440a851e67020193c0344,
  0x2d417bf46a60ea9d357620c171af06b14a929464f818065dae9c4b30a13c56c98683280901d6fa46b93598cacbe6e4e9140372c1c2d2305ad39abf714a66302c06b9f11267020193c0344,
  0x2c40d565c9766f9f4da622e28426a6b366cd08158ad702e4a6a670ad4a7d199781260eb44832a002a72becce9da56823b954734a181c59baa3ccc056b692ddd1ac09c10e67020193c0344,
  0x2ec5461a323127656a41c35ae8096bd7baab45690e6306bc47004b2a672325c26693da4dcfac834301842ea57933dba0523340282c5b6e4b445ad64603256b40aaf0b3ad828868a8111e2,
  0x2f6ac3709065580735b7a882e9c564b03571d98ec884e0bd2fa4ac6bcd15eac950d95a290132e1adbedc55425d990fa5ea100b339c1259b8fab035793a8ccdabc400451e67020193c0344,
  0x2a672325c26693da4dcfac834302d5aeb349191d588b426ccf281cb241760c9a3daf86553520a2c4c6d627a4bdcc0ce979d93a3004a097c0da9ac6c9f98c1bb62cf1401267020193c0344,
  0x2f6ac3709065580735b7a882e9c5a4ad629476157b260359270c8bd2b2e5aa5590f0602b74445a33ad562c467a860f93b60a4b4fcc8ad6af03316459fab97b6402f2810e67020193c0344,
  0x2a672325c26693da4dcfac834302ca6da3360a1996920cf9670aec6dbd93309d64631354cbd00981a56c33557b786b40620cb98fc49c995abc4d1f73dab2400396a06ec267020193c0344,
  0x2f6ac3709065580735b7a882e9c6c6114ea21a8b00741eb366a40bae632bed29a4151b7953a34acc098cd03312c567286498a00ed29b6c5b03aabf7683e65b4144b9c01267020193c0344,
  0x2a672325c26693da4dcfac8343019a6dbf331a504c2a8f14a72c0152b583b1cf5661be202b405d0c0d94d4acf9376addb844302aa2e25742c34e665dba3e3ac09c1ab11267020193c0344,
  0x2a672325c26693da4dcfac834302b5ee418ab59c46a3cd1366202bee62a4342170f9896acfc81cc5a5aa6ed153d912581846a0720b3b17ad05b1b2a6a3e44b411ef02e1667020193c0344,
  0x2f6ac3709065580735b7a882e9c53a0d6509741b562400bc6a1e9cafa15a72dce6968843660cbccab16c2a36f4a4697e618d40351ac1d9aefb1a42e58312ddea9400711e67020193c0344,
  0x11bb2b656a4554436af704f26a1b0b16395a5ae170624e6a2d14ac6b4a868d1f83a6e760a4bc932a057a4d614c338ae676a353e60c016e5abbf165013a0d716c9c1aad0267020193c0344,
  0x17a5048a50e9398d58b69afc4c15aaced269182910f9581265ce8beb58fc591f06a5b24ded0ca02e06a672325c26693da4dcfac8343032614a70219d8f07794ed6d12c1e5008b2c0a0c4d,
  0x2f6ac3709065580735b7a882e9c5a452cef5e41adb9497504b027aaccb438b95588d5f80f302626a22ea9466c9388d5e973f3027209096c2ea9abd713932506dac00c7c667020193c0344,
  0x11bb2b5a9a45948f5dec04728b15aa4dd2562646f5c1d933b59c4ada5d2aad4653b866430f982c33a1a56fc4c1d98948764ebc0a1a9c96b102d1bf76a4e4196da8302e1e67020193c0344,
  0x2c5ad6972c8561bd0e2ace6109c6cc965cd2306158650cfab4b80aeb6335c9ba4e55526b104680ef1d956c4362ab0ed8979523c7c68bb14e82ee6b8319003de4c2a345c843b02607082c6,
  0x2f6ac3709065580735b7a882e9c583d0c572592358d6ae5d07cecc936a7335656190b428e9932a3116cc569aa60711a87957308ea320d63eb6ae9e542de7712cc402810e67020193c0344,
  0x11b0ec2562466f5b4dc3b48a4b06b4b45ae4e895564de243c31aac1258f9accdae19ae20233482aec556af325457cee6429f40eba04c173f0ab164e13a8ecda504b02d1e67020193c0344,
  0x1a4e7d2b335622a835adc08245c574a83edd63676a981410b39ab1d7a11af5a9a3c4a58d90b46073b13ace5cd3e39b0d52282974a47b15bf14f4b45e62017936c862c7221e009c501560a,
  0x2a672325c26693da4dcfac834302b53139aab2628153581d449e9bd149a5cba2fe73614076aa60e9b145d3319c64ac3b988a7cb50691ad5ec68e1cfc23e6ada446b0011667020193c0344,
  0x2f6ac3709065580735b7a882e9c5944e5cdbdae2b8d31321a9b28c2c41266f3675f5b808d3ac29a92afc9466c2338c4b58ab742608b06fc56a9a305c2e6778c09cb06d1267020193c0344,
  0x2ab0d5719b69d48d0dd338b142bf0cecd099522da66290e3c31f1b6d6b1330523d6909848e9489af1eecad98c9da118879093a432c8aadbd7adac6cba4661d8540a0070e67020193c0344,
  0x306974ca926b0fad8d48d81371a59ca836e586617d678eb00126ab2bb745c96a3395631ce6d8f2ac1d766c391963e14896cc0a66048ad8b579ebd9a96313053546f18c03003740a0c4706,
  0x2c66f2f495812a4135763a8b71056c9969150c9212388b59c0b70199a0e6b33679161b0577bcacab1694979f0d466588858c4a0a331aedad6baa4776ac66f0239500471267020193c0344,
  0x2fb553ac954c960d8011af39c2a95bf2a94306e232294d09411edc6f4332f2a17e588559473b40ec26ea8fd499e46165cc9710a60cbb72673af06a60ea3579363c53280258a04a1324286,
  0x2bb523ac6246772224011b3be91f23dac264d892d1765350039eb26ea59690d46a211ed58a942d2f12946cba7d4dd974a2503a0acc01924ea9b66ad8f0e572e53c0b081258a04a1324286,
  0x2bc2768e3c85190f6ce448ab69c6e5b199454a153ac1de94849eca18c339d2276b6114250f0f53aaa30654ace2b78a50f8193bcdca721264fb25dd06add808c89aaccb1258a04a1324286
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem shortData : ShortData := certifyClosed loops (by decide +kernel)

end OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

open OMA.S_levine_conjecture_langford_triplet_sequences OMA.S_levine_conjecture_langford_triplet_sequences.Fiber.Shift

theorem OMA.solution : type_of% @OMA.S_levine_conjecture_langford_triplet_sequences.main := by
  intro n hn hc
  by_cases hu : n ≤ 451
  · exact through451 n hn hu hc
  rcases Fiber.Shift.select (n := n) (by omega) hc with hs | ⟨M,T,hM,ht,ht',hm,hb,he⟩
  · exact small_order n hs
  rw [he]
  exact extend hM (by omega) (by omega)
    (through451 _ ht (by omega) hm)
    (assign_shift hM hb hub shortData
      (long_bridge hM hb rfl rfl data3 data4))
