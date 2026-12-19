import OMAStatements.S_mo_53295
import Mathlib

/-!
Disproof. Every red/blue colouring of the cube is an assembly (the pieces are the monochromatic
face-connected components). In the cube of side `6 n` we place `n` slabs of thickness `6`; in
slab `t` we draw `n` red wires that join the bottom terminal `(6 t, 2 i, 0)` to the top terminal
`(6 t + 4, 2 P_t(i), 6 n - 1)` for an arbitrary permutation `P_t` of `Fin n`. Wire `i` runs up in
layer `0`, across in layer `2` at height `2 i + 1`, and up again in layer `4`; layers `1` and `3`
hold only the connecting cells and layer `5` is blue. No two different wires are face-to-face, so
different families of permutations give different boundary partitions and
`c (6 n) ≥ (n!) ^ n`, which is not bounded by `M ^ (36 n ^ 2)`.
-/

namespace OMA.P53295

open OMA.S_mo_53295 Relation

/-- The location with slab `t`, layer `u` and coordinates `y z` belongs to wire `i`. -/
def R (f : ℕ → ℕ → ℕ) (t u y z i : ℕ) : Prop :=
  (u = 0 ∧ y = 2 * i ∧ z ≤ 2 * i + 1) ∨ (u = 1 ∧ y = 2 * i ∧ z = 2 * i + 1) ∨
  (u = 2 ∧ z = 2 * i + 1 ∧ (2 * i ≤ y ∧ y ≤ 2 * f t i ∨ 2 * f t i ≤ y ∧ y ≤ 2 * i)) ∨
  (u = 3 ∧ z = 2 * i + 1 ∧ y = 2 * f t i) ∨ (u = 4 ∧ y = 2 * f t i ∧ 2 * i + 1 ≤ z)

lemma R_adj (f : ℕ → ℕ → ℕ) (hinj : ∀ t i j, f t i = f t j → i = j)
    (x y z x' y' z' i j : ℕ)
    (hadj : ((x + 1 = x' ∨ x' + 1 = x) ∧ y = y' ∧ z = z') ∨
      (x = x' ∧ (y + 1 = y' ∨ y' + 1 = y) ∧ z = z') ∨
      (x = x' ∧ y = y' ∧ (z + 1 = z' ∨ z' + 1 = z)))
    (h1 : R f (x / 6) (x % 6) y z i) (h2 : R f (x' / 6) (x' % 6) y' z' j) : i = j := by
  have key : x' / 6 = x / 6 ∨ (x % 6 = 5 ∨ x' % 6 = 5) := by omega
  rcases key with hk | hk
  · rw [hk] at h2
    generalize x / 6 = t at h1 h2
    unfold R at h1 h2
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
      first
        | omega
        | exact hinj t _ _ (by omega)
  · unfold R at h1 h2
    omega

section general

variable {s : ℕ} (f : ℕ → ℕ → ℕ)

/-- The cell `a` belongs to wire `i` (of its slab). -/
def RC (a : Cell s) (i : ℕ) : Prop :=
  R f ((a.1 : ℕ) / 6) ((a.1 : ℕ) % 6) a.2.1 a.2.2 i

open Classical in
/-- The colouring: `true` (red) on the wires. -/
noncomputable def col (a : Cell s) : Bool := decide (∃ i, RC f a i)

lemma col_true_iff (a : Cell s) : col f a = true ↔ ∃ i, RC f a i := by
  simp [col]

/-- Face-to-face and of the same colour. -/
def base (a b : Cell s) : Prop := FaceAdj a b ∧ col f a = col f b

/-- In the same monochromatic component. -/
def rel (a b : Cell s) : Prop := ReflTransGen (base f) a b

lemma faceAdj_symm {a b : Cell s} (h : FaceAdj a b) : FaceAdj b a := by
  unfold FaceAdj at h ⊢
  simp only [Fin.ext_iff] at h ⊢
  omega

lemma base_symm {a b : Cell s} (h : base f a b) : base f b a :=
  ⟨faceAdj_symm h.1, h.2.symm⟩

lemma rel_symm {a b : Cell s} (h : rel f a b) : rel f b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (base_symm f hbc) ih

/-- The assembly given by the colouring. -/
noncomputable def asm : Assembly s where
  piece := ⟨rel f, ⟨fun _ => ReflTransGen.refl, fun h => rel_symm f h,
    fun h1 h2 => ReflTransGen.trans h1 h2⟩⟩
  color := col f
  color_const := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans hbc.2
  connected := by
    intro a b h
    have h' : rel f a b := h
    induction h' with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih => exact ReflTransGen.tail (ih ‹_›) ⟨hbc.1, ReflTransGen.single hbc⟩
  valid := by
    intro a b hab hn hc
    exact hn (ReflTransGen.single ⟨hab, hc⟩)

lemma rel_inv (hinj : ∀ t i j, f t i = f t j → i = j) {a b : Cell s} (h : rel f a b)
    {i : ℕ} (ha : RC f a i) : RC f b i := by
  induction h with
  | refl => exact ha
  | @tail b c _ hbc ih =>
    have hb : col f b = true := (col_true_iff f b).2 ⟨i, ih⟩
    have hc : col f c = true := by rw [← hbc.2]; exact hb
    obtain ⟨j, hj⟩ := (col_true_iff f c).1 hc
    have hadj := hbc.1
    unfold FaceAdj at hadj
    simp only [Fin.ext_iff] at hadj
    have hij : i = j := R_adj f hinj _ _ _ _ _ _ i j hadj ih hj
    rw [hij]; exact hj

lemma seg (g : ℕ → Cell s) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → base f (g k) (g (k + 1))) : rel f (g a) (g b) := by
  induction b, hab using Nat.le_induction with
  | base => exact ReflTransGen.refl
  | succ b hb ih =>
    exact ReflTransGen.tail (ih (fun k h1 h2 => h k h1 (by omega))) (h b hb (by omega))

end general

section cube

variable (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ → ℕ)

/-- A coordinate of the cube of side `6 n`. -/
def fin (x : ℕ) : Fin (6 * n) := ⟨x % (6 * n), Nat.mod_lt _ (by omega)⟩

/-- The cell with the given coordinates. -/
def cell (x y z : ℕ) : Cell (6 * n) := (fin n hn x, fin n hn y, fin n hn z)

lemma fin_val {x : ℕ} (h : x < 6 * n) : ((fin n hn x : Fin (6 * n)) : ℕ) = x :=
  Nat.mod_eq_of_lt h

lemma RC_cell {x y z t u : ℕ} (i : ℕ) (hx : x = 6 * t + u) (hu : u < 6)
    (bx : x < 6 * n) (bY : y < 6 * n) (bz : z < 6 * n) :
    RC f (cell n hn x y z) i ↔ R f t u y z i := by
  unfold RC cell
  simp only [fin_val n hn bx, fin_val n hn bY, fin_val n hn bz]
  have h1 : x / 6 = t := by omega
  have h2 : x % 6 = u := by omega
  rw [h1, h2]

lemma base_cells {x y z x' y' z' t u u' : ℕ} (i : ℕ)
    (hx : x = 6 * t + u) (hu : u < 6) (hx' : x' = 6 * t + u') (hu' : u' < 6)
    (bx : x < 6 * n) (bY : y < 6 * n) (bz : z < 6 * n)
    (bx' : x' < 6 * n) (bY' : y' < 6 * n) (bz' : z' < 6 * n)
    (hadj : ((x + 1 = x' ∨ x' + 1 = x) ∧ y = y' ∧ z = z') ∨
      (x = x' ∧ (y + 1 = y' ∨ y' + 1 = y) ∧ z = z') ∨
      (x = x' ∧ y = y' ∧ (z + 1 = z' ∨ z' + 1 = z)))
    (h1 : R f t u y z i) (h2 : R f t u' y' z' i) :
    base f (cell n hn x y z) (cell n hn x' y' z') := by
  refine ⟨?_, ?_⟩
  · unfold FaceAdj cell
    simp only [Fin.ext_iff, fin_val n hn bx, fin_val n hn bY, fin_val n hn bz,
      fin_val n hn bx', fin_val n hn bY', fin_val n hn bz']
    omega
  · have e1 : col f (cell n hn x y z) = true :=
      (col_true_iff f _).2 ⟨i, (RC_cell n hn f i hx hu bx bY bz).2 h1⟩
    have e2 : col f (cell n hn x' y' z') = true :=
      (col_true_iff f _).2 ⟨i, (RC_cell n hn f i hx' hu' bx' bY' bz').2 h2⟩
    rw [e1, e2]

/-- The bottom terminal `(t, i)` is joined to the top terminal `(t, f t i)`. -/
lemma connect {t i : ℕ} (ht : t < n) (hi : i < n) (hj : f t i < n) :
    rel f (cell n hn (6 * t) (2 * i) 0) (cell n hn (6 * t + 4) (2 * f t i) (6 * n - 1)) := by
  -- up in layer 0
  have s1 : rel f (cell n hn (6 * t) (2 * i) 0) (cell n hn (6 * t) (2 * i) (2 * i + 1)) := by
    refine seg f (fun k => cell n hn (6 * t) (2 * i) k) 0 (2 * i + 1) (by omega) ?_
    intro k _ hk
    exact base_cells n hn f (t := t) (u := 0) (u' := 0) i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by unfold R; omega) (by unfold R; omega)
  have s2 : base f (cell n hn (6 * t) (2 * i) (2 * i + 1))
      (cell n hn (6 * t + 1) (2 * i) (2 * i + 1)) :=
    base_cells n hn f (t := t) (u := 0) (u' := 1) i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by unfold R; omega) (by unfold R; omega)
  have s3 : base f (cell n hn (6 * t + 1) (2 * i) (2 * i + 1))
      (cell n hn (6 * t + 2) (2 * i) (2 * i + 1)) :=
    base_cells n hn f (t := t) (u := 1) (u' := 2) i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by unfold R; omega) (by unfold R; omega)
  -- across in layer 2
  have s4 : rel f (cell n hn (6 * t + 2) (2 * i) (2 * i + 1))
      (cell n hn (6 * t + 2) (2 * f t i) (2 * i + 1)) := by
    rcases le_total i (f t i) with hle | hle
    · refine seg f (fun k => cell n hn (6 * t + 2) k (2 * i + 1)) (2 * i) (2 * f t i)
        (by omega) ?_
      intro k hk1 hk2
      exact base_cells n hn f (t := t) (u := 2) (u' := 2) i (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold R; omega) (by unfold R; omega)
    · refine rel_symm f (seg f (fun k => cell n hn (6 * t + 2) k (2 * i + 1)) (2 * f t i)
        (2 * i) (by omega) ?_)
      intro k hk1 hk2
      exact base_cells n hn f (t := t) (u := 2) (u' := 2) i (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by unfold R; omega) (by unfold R; omega)
  have s5 : base f (cell n hn (6 * t + 2) (2 * f t i) (2 * i + 1))
      (cell n hn (6 * t + 3) (2 * f t i) (2 * i + 1)) :=
    base_cells n hn f (t := t) (u := 2) (u' := 3) i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by unfold R; omega) (by unfold R; omega)
  have s6 : base f (cell n hn (6 * t + 3) (2 * f t i) (2 * i + 1))
      (cell n hn (6 * t + 4) (2 * f t i) (2 * i + 1)) :=
    base_cells n hn f (t := t) (u := 3) (u' := 4) i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by unfold R; omega) (by unfold R; omega)
  -- up in layer 4
  have s7 : rel f (cell n hn (6 * t + 4) (2 * f t i) (2 * i + 1))
      (cell n hn (6 * t + 4) (2 * f t i) (6 * n - 1)) := by
    refine seg f (fun k => cell n hn (6 * t + 4) (2 * f t i) k) (2 * i + 1) (6 * n - 1)
      (by omega) ?_
    intro k hk1 hk2
    exact base_cells n hn f (t := t) (u := 4) (u' := 4) i (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by unfold R; omega) (by unfold R; omega)
  exact ((((s1.tail s2).tail s3).trans s4).tail s5).tail s6 |>.trans s7

end cube

/-- The family of permutations as a function on natural numbers (identity outside the range). -/
def ext {n : ℕ} (P : Fin n → Equiv.Perm (Fin n)) (t i : ℕ) : ℕ :=
  if h : t < n ∧ i < n then ((P ⟨t, h.1⟩ ⟨i, h.2⟩ : Fin n) : ℕ) else i

lemma ext_eq {n : ℕ} (P : Fin n → Equiv.Perm (Fin n)) {t i : ℕ} (ht : t < n) (hi : i < n) :
    ext P t i = ((P ⟨t, ht⟩ ⟨i, hi⟩ : Fin n) : ℕ) := by
  unfold ext
  rw [dif_pos ⟨ht, hi⟩]

lemma ext_inj {n : ℕ} (P : Fin n → Equiv.Perm (Fin n)) (t i j : ℕ)
    (h : ext P t i = ext P t j) : i = j := by
  unfold ext at h
  by_cases h1 : t < n ∧ i < n <;> by_cases h2 : t < n ∧ j < n
  · rw [dif_pos h1, dif_pos h2] at h
    have := (P ⟨t, h1.1⟩).injective (Fin.ext h)
    exact Fin.mk.inj this
  · rw [dif_pos h1, dif_neg h2] at h
    have := (P ⟨t, h1.1⟩ ⟨i, h1.2⟩).isLt
    omega
  · rw [dif_neg h1, dif_pos h2] at h
    have := (P ⟨t, h2.1⟩ ⟨j, h2.2⟩).isLt
    omega
  · rw [dif_neg h1, dif_neg h2] at h
    exact h

lemma F_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (fun P : Fin n → Equiv.Perm (Fin n) =>
      boundaryPartition (asm (s := 6 * n) (ext P))) := by
  intro P Q hPQ
  by_contra hne
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
  obtain ⟨i, hi⟩ : ∃ i, P t i ≠ Q t i := by
    by_contra hcon
    push_neg at hcon
    exact ht (Equiv.ext hcon)
  have hjP : ext P t i = ((P t i : Fin n) : ℕ) := ext_eq P t.isLt i.isLt
  have hjQ : ext Q t i = ((Q t i : Fin n) : ℕ) := ext_eq Q t.isLt i.isLt
  have hjn : ext P t i < n := by rw [hjP]; exact (P t i).isLt
  have hconn := connect n hn (ext P) t.isLt i.isLt hjn
  have hb : OnBoundary (cell n hn (6 * (t : ℕ)) (2 * (i : ℕ)) 0) := by
    unfold OnBoundary cell
    right; right; right; right; left
    exact fin_val n hn (by omega)
  have htop : OnBoundary (cell n hn (6 * (t : ℕ) + 4) (2 * ext P t i) (6 * n - 1)) := by
    unfold OnBoundary cell
    right; right; right; right; right
    show ((fin n hn (6 * n - 1) : Fin (6 * n)) : ℕ) + 1 = 6 * n
    rw [fin_val n hn (by omega)]
    omega
  have hE := congrArg (fun S : Setoid (Boundary (6 * n)) =>
    S.r ⟨_, hb⟩ ⟨_, htop⟩) hPQ
  have hconnQ : rel (ext Q) (cell n hn (6 * (t : ℕ)) (2 * (i : ℕ)) 0)
      (cell n hn (6 * (t : ℕ) + 4) (2 * ext P t i) (6 * n - 1)) := by
    have : rel (ext P) (cell n hn (6 * (t : ℕ)) (2 * (i : ℕ)) 0)
      (cell n hn (6 * (t : ℕ) + 4) (2 * ext P t i) (6 * n - 1)) =
      rel (ext Q) (cell n hn (6 * (t : ℕ)) (2 * (i : ℕ)) 0)
      (cell n hn (6 * (t : ℕ) + 4) (2 * ext P t i) (6 * n - 1)) := hE
    rw [← this]
    exact hconn
  have h0 : RC (ext Q) (cell n hn (6 * (t : ℕ)) (2 * (i : ℕ)) 0) i :=
    (RC_cell n hn (ext Q) (t := t) (u := 0) i (by omega) (by omega) (by omega) (by omega)
      (by omega)).2 (by unfold R; omega)
  have h1 := rel_inv (ext Q) (ext_inj Q) hconnQ h0
  rw [RC_cell n hn (ext Q) (t := t) (u := 4) i (by omega) (by omega) (by omega) (by omega)
      (by omega)] at h1
  unfold R at h1
  have h2 : ext P t i = ext Q t i := by omega
  rw [hjP, hjQ] at h2
  exact hi (Fin.ext h2)

lemma lower (n : ℕ) (hn : 0 < n) : (n.factorial) ^ n ≤ c (6 * n) := by
  have hfin : Finite (Setoid (Boundary (6 * n))) :=
    Finite.of_injective (fun S : Setoid (Boundary (6 * n)) => S.r) (by
      intro a b h
      exact Setoid.ext (fun x y => by
        have := congrFun (congrFun h x) y
        exact iff_of_eq this))
  have hcard : Nat.card (Fin n → Equiv.Perm (Fin n)) = (n.factorial) ^ n := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_perm]
  have hsub : Set.range (fun P : Fin n → Equiv.Perm (Fin n) =>
      boundaryPartition (asm (s := 6 * n) (ext P))) ⊆ Set.range (boundaryPartition (s := 6 * n)) := by
    rintro _ ⟨P, rfl⟩
    exact ⟨_, rfl⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (F_injective n hn), Set.ncard_univ,
    hcard] at hle
  exact hle

lemma exists_big (K : ℕ) : ∃ n : ℕ, 0 < n ∧ K ^ n < n.factorial := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop (K : ℝ)
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, (K : ℝ) ^ n / (n.factorial : ℝ) < 1 :=
    h.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn1, hn2⟩ := (h1.and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨n, hn2, ?_⟩
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [div_lt_one hpos] at hn1
  exact_mod_cast hn1

end OMA.P53295

open OMA.P53295 OMA.S_mo_53295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53295.main) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn, hlt⟩ := exists_big (M ^ 36)
  have h1 := hM (6 * n)
  have h2 := lower n hn
  have h3 : M ^ ((6 * n) ^ 2) = ((M ^ 36) ^ n) ^ n := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have h4 : ((M ^ 36) ^ n) ^ n < (n.factorial) ^ n := Nat.pow_lt_pow_left hlt (by omega)
  rw [h3] at h1
  exact absurd (lt_of_lt_of_le h4 h2) (not_lt.2 h1)
