import OMAStatements.S_rainbow_partite_matching_exact_minimum_offset

/-!
# An explicit offset for rainbow partite matchings

Source: https://arxiv.org/html/2502.03105v2#S8
Source: https://arxiv.org/abs/2508.07331
Credit: @asieke

Coordinate compression reduces an arbitrary obstruction to one table of
Hall witnesses. Conversely each table realizes an obstruction. After a
common shift the sizes are polynomials in the width of the top rank with
natural coefficients. Their values at width one bound every coefficient.
Hence a single digit expansion at the pivot encodes the whole tail of
the answer, as reading its digits in any larger base preserves order.
-/

open OMA.S_rainbow_partite_matching_exact_minimum_offset

namespace OMA.S_rainbow_partite_matching_exact_minimum_offset

open Finset

variable {n s d : ℕ}

abbrev Point (n d : ℕ) := Fin (d + 1) → Fin n
abbrev Tail (n d : ℕ) := Fin d → Fin n
abbrev SystemOf (n s d : ℕ) := Fin s → Finset (Point n d)

lemma size_bound (I : Finset (Fin n)) : I.card ≤ n := by
  simpa only [Fintype.card_fin] using I.card_le_univ

/-- An injective list taking values below m on I uses at most m slots there. -/
lemma count_below (I : Finset (Fin s)) (f : Fin s → Fin n) (hf : Function.Injective f)
    {m : ℕ} (h : ∀ i ∈ I, (f i).val < m) : I.card ≤ m := by
  calc
    I.card ≤ (univ.filter fun a : Fin n => a.val < m).card :=
      card_le_card_of_injOn f (fun i hi => mem_filter.mpr ⟨mem_univ _, h i hi⟩) hf.injOn
    _ ≤ m := by rw [Fin.card_filter_val_lt]; exact min_le_right _ _

/-- A line parallel to the j-th axis, indexed by its other d entries. -/
def lineAt (A : Finset (Point n d)) (j : Fin (d + 1)) (x : Tail n d) : Finset (Fin n) :=
  univ.filter fun a => j.insertNth (α := fun _ => Fin n) a x ∈ A

lemma mem_lineAt {A : Finset (Point n d)} {j : Fin (d + 1)} {x : Tail n d} {a : Fin n} :
    a ∈ lineAt A j x ↔ j.insertNth (α := fun _ => Fin n) a x ∈ A := by
  simp [lineAt]

lemma card_lines (A : Finset (Point n d)) (j : Fin (d + 1)) :
    A.card = ∑ x, (lineAt A j x).card := by
  have h : (A : Set (Point n d)).MapsTo (j.removeNth (α := fun _ => Fin n))
      (↑(univ : Finset (Tail n d))) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise h]
  refine sum_congr rfl fun x _ => ?_
  symm
  refine card_bij (fun a _ => j.insertNth (α := fun _ => Fin n) a x) ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_lineAt.mp ha, Fin.removeNth_insertNth ..⟩
  · intro a _ b _ hab
    exact (Fin.insertNth_inj.mp hab).1
  · intro e he
    obtain ⟨heA, hex⟩ := mem_filter.mp he
    subst x
    refine ⟨e j, mem_lineAt.mpr ?_, Fin.insertNth_self_removeNth ..⟩
    rwa [Fin.insertNth_self_removeNth]

def pack (j : Fin (d + 1)) (A : Finset (Point n d)) : Finset (Point n d) :=
  univ.filter fun e => (e j).val < (lineAt A j (j.removeNth e)).card

lemma mem_pack {j : Fin (d + 1)} {A : Finset (Point n d)} {e : Point n d} :
    e ∈ pack j A ↔ (e j).val < (lineAt A j (j.removeNth e)).card := by
  simp [pack]

lemma card_pack (j : Fin (d + 1)) (A : Finset (Point n d)) : (pack j A).card = A.card := by
  rw [card_lines _ j, card_lines A j]
  refine sum_congr rfl fun x _ => ?_
  have he : lineAt (pack j A) j x =
      univ.filter fun a : Fin n => a.val < (lineAt A j x).card := by
    ext a
    simp only [mem_lineAt, mem_pack, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
      mem_filter, mem_univ, true_and]
  rw [he, Fin.card_filter_val_lt, min_eq_right (size_bound _)]

/-- Recover distinct representatives of the original lines from distinct positions
in their initial segments. -/
lemma restore (L : Fin s → Finset (Fin n)) (a : Fin s → Fin n)
    (ha : Function.Injective a) (h : ∀ i, (a i).val < (L i).card) :
    ∃ b : Fin s → Fin n, Function.Injective b ∧ ∀ i, b i ∈ L i := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp
  intro I
  apply count_below I a ha
  intro i hi
  apply lt_of_lt_of_le (h i)
  exact card_le_card (fun b hb => mem_biUnion.mpr ⟨i, hi, hb⟩)

lemma unpack_rainbow (F : SystemOf n s d) (j : Fin (d + 1))
    (h : Rainbow (fun i => pack j (F i))) : Rainbow F := by
  obtain ⟨e, he, hinj⟩ := h
  obtain ⟨b, hb, hmem⟩ := restore (fun i => lineAt (F i) j (j.removeNth (e i)))
    (fun i => e i j) (hinj j) (fun i => mem_pack.mp (he i))
  refine ⟨fun i => Function.update (e i) j (b i), ?_, ?_⟩
  · intro i
    simpa only [Fin.insertNth_removeNth] using mem_lineAt.mp (hmem i)
  · intro l
    by_cases hlj : l = j
    · subst l
      simpa only [Function.update_self] using hb
    · simpa only [Function.update_of_ne hlj] using hinj l

/-- Closure under decreasing any of the coordinates in S. -/
def DownOn (S : Finset (Fin (d + 1))) (A : Finset (Point n d)) : Prop :=
  ∀ e ∈ A, ∀ f : Point n d, f ≤ e → (∀ j, j ∉ S → f j = e j) → f ∈ A

lemma down_pack {S : Finset (Fin (d + 1))} {A : Finset (Point n d)}
    (j : Fin (d + 1)) (h : DownOn S A) : DownOn (insert j S) (pack j A) := by
  intro e he f hfe heq
  have hsub : lineAt A j (j.removeNth e) ⊆ lineAt A j (j.removeNth f) := by
    intro a ha
    rw [mem_lineAt, Fin.insertNth_removeNth] at ha ⊢
    refine h _ ha _ ?_ ?_
    · intro l
      by_cases hlj : l = j
      · subst l
        simp
      · simpa only [Function.update_of_ne hlj] using hfe l
    · intro l hl
      by_cases hlj : l = j
      · subst l
        simp
      · simpa only [Function.update_of_ne hlj] using heq l (by simp [hlj, hl])
  exact mem_pack.mpr (lt_of_le_of_lt (Fin.le_def.mp (hfe j))
    (lt_of_lt_of_le (mem_pack.mp he) (card_le_card hsub)))

lemma compress_on (F : SystemOf n s d) (hf : ¬ Rainbow F) (S : Finset (Fin (d + 1))) :
    ∃ G : SystemOf n s d, (∀ i, (G i).card = (F i).card) ∧
      (∀ i, DownOn S (G i)) ∧ ¬ Rainbow G := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F, fun _ => rfl, ?_, hf⟩
    intro i e he f _ heq
    rwa [show f = e from funext fun l => heq l (notMem_empty _)]
  | @insert j S _ ih =>
    obtain ⟨G, hc, hd, hg⟩ := ih
    exact ⟨fun i => pack j (G i), fun i => (card_pack j (G i)).trans (hc i),
      fun i => down_pack j (hd i), fun h => hg (unpack_rainbow G j h)⟩

/-- Project an entry onto the s ranks by grouping everything from s - 1 on. -/
def clip (hs : 1 ≤ s) (a : Fin n) : Fin s :=
  ⟨min a.val (s - 1), by omega⟩

lemma le_clip_iff (hs : 1 ≤ s) (b : Fin s) (a : Fin n) :
    b ≤ clip hs a ↔ b.val ≤ a.val := by
  rw [Fin.le_def]
  change b.val ≤ min a.val (s - 1) ↔ _
  omega

lemma card_clip (hs : 1 ≤ s) (hsn : s ≤ n) (b : Fin s) :
    (univ.filter fun a : Fin n => clip hs a = b).card = width n b := by
  unfold width
  split
  · have he : (univ.filter fun a : Fin n => clip hs a = b) = Ici (b.castLE hsn) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_Ici, Fin.le_def, Fin.val_castLE,
        Fin.ext_iff, clip]
      omega
    rw [he, Fin.card_Ici, Fin.val_castLE]
    omega
  · have he : (univ.filter fun a : Fin n => clip hs a = b) = {b.castLE hsn} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, clip,
        Fin.val_castLE]
      omega
    rw [he, card_singleton]

def clipped (hs : 1 ≤ s) (x : Tail n d) : Tail s d := fun j => clip hs (x j)

lemma card_clipped (hs : 1 ≤ s) (hsn : s ≤ n) (x : Tail s d) :
    (univ.filter fun y : Tail n d => clipped hs y = x).card = ∏ j, width n (x j) := by
  have he : (univ.filter fun y : Tail n d => clipped hs y = x) =
      Fintype.piFinset (fun j => univ.filter fun a : Fin n => clip hs a = x j) := by
    ext y
    simp [clipped, funext_iff, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset]
  exact prod_congr rfl fun j _ => card_clip hs hsn (x j)

lemma volume_eq_sum (hs : 1 ≤ s) (hsn : s ≤ n) (B : Table s d) (i : Fin s) :
    volume n B i = ∑ y : Tail n d, height n B i (clipped hs y) := by
  unfold volume
  rw [← Finset.sum_fiberwise' univ (clipped (n := n) hs) (height n B i)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const, smul_eq_mul, card_clipped hs hsn]

/-- Ranking distinct entries from zero gives a permutation bounded by the entries. -/
lemma rank_perm (a : Fin s → Fin n) (ha : Function.Injective a) :
    ∃ p : Equiv.Perm (Fin s), ∀ i, (p i).val ≤ (a i).val := by
  let L (i : Fin s) := univ.filter fun t => a t < a i
  have hlt (i : Fin s) : (L i).card < s := by
    have h : L i ⊂ univ := by
      refine ⟨subset_univ _, fun h => ?_⟩
      have hi : i ∈ L i := h (mem_univ _)
      simp [L] at hi
    simpa only [card_univ, Fintype.card_fin] using card_lt_card h
  let r (i : Fin s) : Fin s := ⟨(L i).card, hlt i⟩
  have hmono {i j : Fin s} (hij : a i < a j) : r i < r j := by
    apply Fin.lt_def.mpr
    change (L i).card < (L j).card
    apply card_lt_card
    constructor
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp ht).2 hij⟩
    · intro h
      have hi : i ∈ L i := h (mem_filter.mpr ⟨mem_univ _, hij⟩)
      simp [L] at hi
  have hr : Function.Injective r := by
    intro i j h
    rcases lt_trichotomy (a i) (a j) with hij | hij | hij
    · exact ((hmono hij).ne h).elim
    · exact ha hij
    · exact ((hmono hij).ne h.symm).elim
  refine ⟨Equiv.ofBijective r hr.bijective_of_finite, fun i => ?_⟩
  change (L i).card ≤ (a i).val
  exact count_below (L i) a ha fun t ht => Fin.lt_def.mp (mem_filter.mp ht).2

lemma height_le_n (hsn : s ≤ n) (B : Table s d) (i : Fin s) (x : Tail s d) :
    height n B i x ≤ n := by
  unfold height
  refine Finset.inf'_le_of_le _ (mem_univ (fun _ => Equiv.refl (Fin s))) ?_
  split
  · exact (Nat.sub_le _ _).trans ((size_bound _).trans hsn)
  · exact le_rfl

lemma height_at {B : Table s d} {p : Profile s d} {i : Fin s} {x : Tail s d}
    (hi : i ∈ (B p).val) (hx : ∀ j, p j i ≤ x j) :
    height n B i x ≤ (B p).val.card - 1 := by
  unfold height
  refine Finset.inf'_le_of_le _ (mem_univ p) ?_
  rw [if_pos ⟨hi, hx⟩]

/-- Realize a table by filling each first-coordinate line from zero. -/
def realize (n : ℕ) (hs : 1 ≤ s) (B : Table s d) : SystemOf n s d :=
  fun i => univ.filter fun e =>
    (e 0).val < height n B i (clipped hs ((0 : Fin (d + 1)).removeNth e))

lemma card_realize (hs : 1 ≤ s) (hsn : s ≤ n) (B : Table s d) (i : Fin s) :
    (realize n hs B i).card = volume n B i := by
  rw [volume_eq_sum hs hsn, card_lines _ 0]
  refine sum_congr rfl fun y _ => ?_
  have he : lineAt (realize n hs B i) 0 y =
      univ.filter fun a : Fin n => a.val < height n B i (clipped hs y) := by
    ext a
    simp only [mem_lineAt, realize, mem_filter, mem_univ, true_and,
      Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  rw [he, Fin.card_filter_val_lt, min_eq_right (height_le_n hsn B i _)]

lemma no_rainbow_realize (hs : 1 ≤ s) (B : Table s d) : ¬ Rainbow (realize n hs B) := by
  rintro ⟨e, he, hinj⟩
  let z : Fin (d + 1) := 0
  have hr (j : Fin d) := rank_perm (fun i => e i (z.succAbove j)) (hinj _)
  choose p hp using hr
  have hcount : (B p).val.card ≤ (B p).val.card - 1 := by
    apply count_below _ _ (hinj z)
    intro i hi
    have hx : ∀ j, p j i ≤ clipped hs (z.removeNth (e i)) j :=
      fun j => (le_clip_iff hs _ _).mpr (hp j i)
    exact lt_of_lt_of_le (mem_filter.mp (he i)).2 (height_at (B := B) hi hx)
  have hpos : 0 < (B p).val.card := card_pos.mpr (B p).property
  omega

/-- Increasing the fixed entries of a line can only shrink it in a down-set. -/
lemma line_anti {A : Finset (Point n d)} (hd : DownOn univ A)
    (j : Fin (d + 1)) {x y : Tail n d} (hxy : x ≤ y) :
    lineAt A j y ⊆ lineAt A j x := by
  intro a ha
  apply mem_lineAt.mpr
  refine hd _ (mem_lineAt.mp ha) _ ?_ (fun l hl => (hl (mem_univ l)).elim)
  rw [Fin.insertNth_le_iff]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, le_refl, true_and]
  exact hxy

def column (hsn : s ≤ n) (p : Profile s d) (i : Fin s) : Tail n d :=
  fun j => (p j i).castLE hsn

/-- A failure forces a Hall obstruction at every prescribed list of permutations. -/
lemma obstruction (hsn : s ≤ n) (G : SystemOf n s d) (hg : ¬ Rainbow G)
    (p : Profile s d) :
    ∃ I : {J : Finset (Fin s) // J.Nonempty},
      ∀ i ∈ I.val, (lineAt (G i) 0 (column hsn p i)).card ≤ I.val.card - 1 := by
  let L (i : Fin s) := lineAt (G i) 0 (column hsn p i)
  have hno : ¬ ∀ I : Finset (Fin s), I.card ≤ (I.biUnion L).card := by
    intro hall
    obtain ⟨a, ha, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hall
    apply hg
    let z : Fin (d + 1) := 0
    refine ⟨fun i => z.insertNth (α := fun _ => Fin n) (a i) (column hsn p i),
      fun i => mem_lineAt.mp (hmem i), ?_⟩
    refine (Fin.forall_iff_succAbove z).mpr ⟨?_, ?_⟩
    · simpa only [Fin.insertNth_apply_same] using ha
    · intro j i i' he
      simp only [Fin.insertNth_apply_succAbove, column] at he
      exact (p j).injective (Fin.ext (congrArg (@Fin.val n) he))
  obtain ⟨I, hI⟩ := not_forall.mp hno
  have hlt := lt_of_not_ge hI
  refine ⟨⟨I, card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)⟩, ?_⟩
  intro i hi
  have hsub : L i ⊆ I.biUnion L := fun a ha => mem_biUnion.mpr ⟨i, hi, ha⟩
  show (L i).card ≤ I.card - 1
  exact Nat.le_sub_one_of_lt (lt_of_le_of_lt (card_le_card hsub) hlt)

/-- The volumes of one table dominate the entire size vector of any failing system. -/
lemma dominated (hs : 1 ≤ s) (hsn : s ≤ n) (F : SystemOf n s d) (hf : ¬ Rainbow F) :
    ∃ B : Table s d, ∀ i, (F i).card ≤ volume n B i := by
  obtain ⟨G, hc, hd, hg⟩ := compress_on F hf univ
  choose B hB using obstruction hsn G hg
  refine ⟨B, fun i => ?_⟩
  rw [← hc i, card_lines _ 0, volume_eq_sum hs hsn]
  refine sum_le_sum fun y _ => ?_
  unfold height
  refine (Finset.le_inf'_iff ..).mpr fun p _ => ?_
  split
  · next h =>
      have hxy : column hsn p i ≤ y := fun j =>
        Fin.le_def.mpr ((le_clip_iff hs (p j i) (y j)).mp (h.2 j))
      exact (card_le_card (line_anti (hd i) 0 hxy)).trans (hB p i h.1)
  · exact size_bound _

open Polynomial

/-- Read the digits of a natural number at a new base, least significant first. -/
def readAt (b w t : ℕ) : ℕ := Nat.ofDigits w (Nat.digits b t)

lemma readAt_step {b : ℕ} (hb : 1 < b) (w t : ℕ) :
    readAt b w t = t % b + w * readAt b w (t / b) := by
  by_cases h : t = 0
  · simp [h, readAt]
  · unfold readAt
    rw [Nat.digits_eq_cons_digits_div hb h, Nat.ofDigits_cons]

lemma readAt_lt {b w : ℕ} (hb : 1 < b) (hw : b ≤ w) :
    StrictMono (readAt b w) := by
  have aux : ∀ y x : ℕ, x < y → readAt b w x < readAt b w y := by
    intro y
    induction y using Nat.strong_induction_on with
    | h y ih =>
      intro x hxy
      have hpos : 0 < b := by omega
      have hx := Nat.mod_lt x hpos
      have h1 := Nat.mod_add_div x b
      have h2 := Nat.mod_add_div y b
      rw [readAt_step hb w x, readAt_step hb w y]
      rcases (Nat.div_le_div_right hxy.le : x / b ≤ y / b).eq_or_lt with h | h
      · rw [h] at h1 ⊢
        omega
      · have h' := ih (y / b) (Nat.div_lt_self (by omega) hb) (x / b) h
        have h'' := Nat.mul_le_mul_left w (Nat.succ_le_of_lt h')
        rw [Nat.mul_succ] at h''
        omega
  exact fun x y h => aux y x h

lemma readAt_piece {b : ℕ} (hb : 1 < b) (w a t : ℕ) (ha : a < b) :
    readAt b w (a + b * t) = a + w * readAt b w t := by
  rw [readAt_step hb, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega),
    Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, zero_add]

lemma split_eval (p : ℕ[X]) (t : ℕ) :
    p.eval t = p.coeff 0 + t * p.divX.eval t := by
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using
    (congrArg (Polynomial.eval t) (Polynomial.X_mul_divX_add p)).symm

/-- For nonnegative coefficients a single value at one bounds each digit. -/
lemma readAt_eval {b : ℕ} (hb : 1 < b) (w : ℕ) (p : ℕ[X]) (h : p.eval 1 < b) :
    readAt b w (p.eval b) = p.eval w := by
  suffices ∀ m : ℕ, ∀ q : ℕ[X], q.natDegree ≤ m → q.eval 1 < b →
      readAt b w (q.eval b) = q.eval w from this _ p le_rfl h
  intro m
  induction m with
  | zero =>
    intro q hq h1
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)] at h1 ⊢
    simp only [eval_C] at h1 ⊢
    simpa [readAt] using readAt_piece hb w (q.coeff 0) 0 h1
  | succ m ih =>
    intro q hq h1
    rw [split_eval q 1, one_mul] at h1
    rw [split_eval q b, readAt_piece hb _ _ _ (by omega), split_eval q w,
      ih q.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) (by omega)]


/-- A constrained line has fixed length. An unconstrained line occupies
the entire part for every n. -/
lemma height_eq (hsn : s ≤ n) (B : Table s d) (i : Fin s) (x : Tail s d) :
    height n B i x = if height s B i x < s then height s B i x else n := by
  have hc : ∀ m : ℕ, height m B i x ≤ s → height m B i x ≤ height s B i x := by
    intro m hm
    refine (Finset.le_inf'_iff ..).mpr fun p _ => ?_
    split
    · next h => exact height_at h.1 h.2
    · exact hm
  have hbase : height s B i x ≤ height n B i x := by
    refine (Finset.le_inf'_iff ..).mpr fun p _ => ?_
    split
    · next h => exact height_at h.1 h.2
    · exact (height_le_n le_rfl B i x).trans hsn
  by_cases ha : ∃ p : Profile s d, i ∈ (B p).val ∧ ∀ j, p j i ≤ x j
  · obtain ⟨p, hi, hx⟩ := ha
    have hcard : (B p).val.card - 1 < s := by
      have := size_bound (B p).val
      have := i.isLt
      omega
    rw [if_pos ((height_at hi hx).trans_lt hcard)]
    exact le_antisymm (hc _ ((height_at hi hx).trans hcard.le)) hbase
  · have hn (m : ℕ) : height m B i x = m := by
      unfold height
      have hall (p : Profile s d) : ¬ (i ∈ (B p).val ∧ ∀ j, p j i ≤ x j) :=
        fun hp => ha ⟨p, hp⟩
      simp [hall]
    simp [hn]

/-- The score as a polynomial in the width of the top rank. -/
noncomputable def scorePoly (B : Table s d) (i : Fin s) : ℕ[X] :=
  (∑ x : Fin d → Fin s, (∏ j, if (x j).val + 1 = s then X else 1) *
    (if height s B i x < s then C (height s B i x) else C (s - 1) + X)) +
    C (s - 1 - i.val) * (C (s - 1) + X) ^ d

lemma eval_scorePoly (hs : 1 ≤ s) {w : ℕ} (hw : 1 ≤ w) (B : Table s d) (i : Fin s) :
    (scorePoly B i).eval w = score (s - 1 + w) B i := by
  unfold scorePoly score volume
  rw [eval_add, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_C, eval_finsetSum]
  refine congrArg (· + _) (sum_congr rfl fun x _ => ?_)
  rw [eval_mul, Polynomial.eval_prod, height_eq (by omega : s ≤ s - 1 + w)]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    unfold width
    split
    · rw [eval_X]; omega
    · rw [eval_one]
  · split
    · rw [eval_C]
    · rw [eval_add, eval_C, eval_X]

lemma score_lt (hs : 1 ≤ s) (hsn : s ≤ n) (B : Table s d) (i : Fin s) :
    score n B i < 2 * n ^ (d + 1) := by
  have hvol : volume n B i ≤ n ^ (d + 1) := by
    rw [← card_realize hs hsn]
    simpa [Point, Fintype.card_fun] using Finset.card_le_univ (realize n hs B i)
  have hshift : (s - 1 - i.val) * n ^ d < n ^ (d + 1) := by
    rw [pow_succ', Nat.mul_lt_mul_right (pow_pos (by omega : 0 < n) d)]
    omega
  unfold score
  omega

lemma pivot_gt (hs : 1 ≤ s) (d : ℕ) : 1 < pivot s d := by
  have := pow_pos (by omega : 0 < s) (d + 1)
  unfold pivot
  omega

lemma readAt_score (hs : 1 ≤ s) {w : ℕ} (hw : 1 ≤ w) (B : Table s d) (i : Fin s) :
    readAt (pivot s d) w (score (s - 1 + pivot s d) B i) = score (s - 1 + w) B i := by
  have hb := pivot_gt hs d
  rw [← eval_scorePoly hs hb.le, ← eval_scorePoly hs hw]
  apply readAt_eval hb
  rw [eval_scorePoly hs le_rfl, Nat.sub_add_cancel hs]
  exact score_lt hs le_rfl B i


lemma colors_nonempty (hs : 1 ≤ s) : (univ : Finset (Fin s)).Nonempty :=
  ⟨⟨0, hs⟩, mem_univ _⟩

/-- A finite maximum used only in the proof. -/
def best (s d m : ℕ) (hs : 1 ≤ s) : ℕ :=
  (univ : Finset (Table s d)).sup fun B =>
    univ.inf' (colors_nonempty hs) (score m B)

lemma lt_best_iff (hs : 1 ≤ s) {q : ℕ} :
    q < best s d n hs ↔ ∃ B : Table s d, ∀ i, q < score n B i := by
  simp [best, Finset.lt_sup_iff, Finset.lt_inf'_iff (colors_nonempty hs)]

lemma readAt_best (hs : 1 ≤ s) {w : ℕ} (hw : pivot s d ≤ w) :
    readAt (pivot s d) w (best s d (s - 1 + pivot s d) hs) = best s d (s - 1 + w) hs := by
  have hb := pivot_gt hs d
  have hm := (readAt_lt hb hw).monotone
  unfold best
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (by
    change readAt _ _ 0 = 0
    simp [readAt])]
  refine Finset.sup_congr rfl fun B _ => ?_
  rw [Function.comp_apply, Finset.apply_inf'_eq_inf'_comp _ _ hm.map_inf]
  refine Finset.inf'_congr _ rfl fun i _ => ?_
  exact readAt_score hs (hb.le.trans hw) B i

lemma countAt_ne_iff (hs : 1 ≤ s) {q : ℕ} :
    countAt s d n q ≠ 0 ↔ q < best s d n hs := by
  rw [lt_best_iff, countAt, Ne, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [not_forall, Finset.prod_ne_zero_iff]

lemma precalc_eq (hs : 1 ≤ s) (b : Fin (pivot s d + 1)) (hb : 1 ≤ b.val) :
    precalc s d b = best s d (s - 1 + b.val) hs := by
  let m := s - 1 + b.val
  let M := 2 * (s - 1 + pivot s d) ^ (d + 1)
  have hle : best s d m hs ≤ M := by
    by_contra! h
    obtain ⟨B, hB⟩ := (lt_best_iff hs).mp h
    let i : Fin s := ⟨0, hs⟩
    have hsmall := score_lt hs (by unfold m; omega : s ≤ m) B i
    have hlarge : 2 * m ^ (d + 1) ≤ M := by
      unfold M m
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact (hB i).not_ge (hsmall.le.trans hlarge)
  have hr : (range M).filter (fun q => q < best s d m hs) = range (best s d m hs) := by
    ext q
    simp only [mem_filter, mem_range]
    omega
  calc
    precalc s d b = ∑ q ∈ range M, if q < best s d m hs then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun q _ => ?_
      simp only [← countAt_ne_iff hs]
      change (if countAt s d m q = 0 then 0 else 1) = _
      split <;> simp_all only [ne_eq, not_true_eq_false, ↓reduceIte]
    _ = best s d m hs := by rw [Finset.sum_boole, hr, card_range, Nat.cast_id]

lemma offset_eq (hs : 1 ≤ s) (hsn : s ≤ n) :
    offset n s d = best s d n hs - (s - 1) * n ^ d := by
  let w := n + 1 - s
  let b : Fin (pivot s d + 1) := ⟨min w (pivot s d), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hw : 1 ≤ w := by unfold w; omega
  have hb : 1 ≤ b.val := le_min hw (pivot_gt hs d).le
  have he : s - 1 + w = n := by unfold w; omega
  change readAt b.val w (precalc s d b) - _ = _
  rw [precalc_eq hs b hb]
  change readAt (min w (pivot s d)) w (best s d (s - 1 + min w (pivot s d)) hs) - _ = _
  rcases le_total w (pivot s d) with h | h
  · rw [min_eq_left h, readAt, Nat.ofDigits_digits, he]
  · rw [min_eq_right h, readAt_best hs h, he]

/-- Test all strict thresholds at once, also at zero offset. -/
lemma lt_offset_iff (hs : 1 ≤ s) (hsn : s ≤ n) {c : ℕ} :
    c < offset n s d ↔
      ∃ B : Table s d, ∀ i : Fin s, c + i.val * n ^ d < volume n B i := by
  rw [offset_eq hs hsn, Nat.lt_sub_iff_add_lt, lt_best_iff]
  refine exists_congr fun B => forall_congr' fun i => ?_
  have h : i.val + (s - 1 - i.val) = s - 1 := by omega
  have hh := congrArg (· * n ^ d) h
  rw [Nat.add_mul] at hh
  unfold score
  omega


end OMA.S_rainbow_partite_matching_exact_minimum_offset

theorem OMA.solution : type_of% @OMA.S_rainbow_partite_matching_exact_minimum_offset.main := by
  intro n s k hk hs hsn
  cases k with
  | zero => omega
  | succ d =>
    change IsLeast {c : ℕ | ∀ F : SystemOf n s d,
      (∀ i, c + i.val * n ^ d < (F i).card) → Rainbow F} (offset n s d)
    constructor
    · intro F hF
      by_contra hf
      obtain ⟨B, hB⟩ := dominated hs hsn F hf
      exact (lt_irrefl (offset n s d)) ((lt_offset_iff hs hsn).mpr
        ⟨B, fun i => lt_of_lt_of_le (hF i) (hB i)⟩)
    · intro c hc
      apply le_of_not_gt
      intro h
      obtain ⟨B, hB⟩ := (lt_offset_iff hs hsn).mp h
      apply no_rainbow_realize (n := n) hs B
      apply hc
      intro i
      rw [card_realize hs hsn]
      exact hB i

