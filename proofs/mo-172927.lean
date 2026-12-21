import OMAStatements.S_mo_172927

namespace OMA.P_mo_172927

open OMA.S_mo_172927

def mass (x : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∑ i ∈ s, x i

lemma mass_nonneg {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ℕ) :
    0 ≤ mass x s := Finset.sum_nonneg (fun i _ => hx i)

lemma mass_add (x y : ℕ → ℝ) (s : Finset ℕ) :
    mass (fun i => x i + y i) s = mass x s + mass y s := Finset.sum_add_distrib

lemma mass_div (x : ℕ → ℝ) (s : Finset ℕ) (c : ℝ) :
    mass (fun i => x i / c) s = mass x s / c := by
  simp only [mass, div_eq_mul_inv, Finset.sum_mul]

lemma mass_mul (x : ℕ → ℝ) (s : Finset ℕ) (c : ℝ) :
    mass (fun i => c * x i) s = c * mass x s := (Finset.mul_sum _ _ _).symm

lemma mass_mono {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {s t : Finset ℕ} (h : s ⊆ t) :
    mass x s ≤ mass x t := Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hx i)

lemma mass_biUnion_le {ι : Type} (u : Finset ι) (s : ι → Finset ℕ)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    mass x (u.biUnion s) ≤ ∑ t ∈ u, mass x (s t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [mass]
  | insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h : mass x (s a ∪ u.biUnion s) + mass x (s a ∩ u.biUnion s) =
        mass x (s a) + mass x (u.biUnion s) := Finset.sum_union_inter
    linarith [mass_nonneg hx (s a ∩ u.biUnion s)]

lemma family_subset {j : ℕ} {a s : Fin j → Finset ℕ} (h : ∀ t, a t ⊆ s t) :
    familyUnion a ⊆ familyUnion s := by
  intro i hi
  obtain ⟨t, ht, hi⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨t, ht, h t hi⟩

lemma mass_family {j : ℕ} {s : Fin j → Finset ℕ} (hs : Successive s) (x : ℕ → ℝ) :
    mass x (familyUnion s) = ∑ t, mass x (s t) := by
  apply Finset.sum_biUnion
  intro t _ u _ htu
  apply Finset.disjoint_left.mpr
  intro i ht hu
  rcases lt_or_gt_of_ne htu with hlt | hgt
  · exact (lt_irrefl i) (hs t u hlt i ht i hu)
  · exact (lt_irrefl i) (hs u t hgt i hu i ht)

/-- A cover for the coordinates reached at bounded depth. Allowing overlaps
makes the mass estimate applicable to every cover needed below. -/
inductive Shallow : ℕ → Finset ℕ → Prop
  | empty (d : ℕ) : Shallow d ∅
  | single (d i : ℕ) : Shallow d {i}
  | union {d j : ℕ} (s : Fin j → Finset ℕ) (ha : Admissible s)
      (hs : ∀ t, Shallow d (s t)) : Shallow (d + 1) (familyUnion s)

lemma norming_le_mass {s : Finset ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Norming s f)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) : f x ≤ mass x s := by
  induction hf with
  | empty => simp [mass]
  | leaf i => simp [mass]
  | branch s f hs ha ht ih =>
    change (∑ t, f t x) / 2 ≤ mass x (familyUnion s)
    have h := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => ih t)
    rw [← mass_family hs] at h
    linarith [mass_nonneg hx (familyUnion s)]

lemma shallow_estimate {s : Finset ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Norming s f)
    {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (d : ℕ) :
    ∃ a : Finset ℕ, a ⊆ s ∧ Shallow d a ∧
      f x ≤ mass x a + mass x s / (2 : ℝ) ^ d := by
  induction hf generalizing d with
  | empty => exact ⟨∅, Finset.Subset.rfl, .empty d, by simp [mass]⟩
  | leaf i =>
    refine ⟨{i}, Finset.Subset.rfl, .single d i, ?_⟩
    have h := div_nonneg (hx i) (by positivity : (0 : ℝ) ≤ 2 ^ d)
    simpa [mass] using le_add_of_nonneg_right (a := x i) h
  | branch s f hs ha ht ih =>
    cases d with
    | zero =>
      refine ⟨∅, Finset.empty_subset _, .empty 0, ?_⟩
      simpa [mass] using norming_le_mass (.branch s f hs ha ht) hx
    | succ d =>
      choose a hsub hsh hbound using fun t => ih t d
      have hsa : Successive a :=
        fun t u h i hi k hk => hs t u h i (hsub t hi) k (hsub u hk)
      have haa : Admissible a := fun t i hi => ha t i (hsub t hi)
      refine ⟨familyUnion a, family_subset hsub, .union a haa hsh, ?_⟩
      change (∑ t, f t x) / 2 ≤ mass x (familyUnion a) +
        mass x (familyUnion s) / (2 : ℝ) ^ (d + 1)
      have h := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hbound t)
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← mass_family hsa, ← mass_family hs] at h
      rw [pow_succ, ← div_div]
      linarith [mass_nonneg hx (familyUnion a)]

def blockSupport (n : ℕ → ℕ) (p q : ℕ) : Finset ℕ :=
  (Finset.Ico p q).image n

abbrev Data := ℕ × (ℕ → ℝ)

structure Block (n : ℕ → ℕ) (p : ℕ) (b : Data) (total : ℝ) : Prop where
  ordered : p ≤ b.1
  nonneg : ∀ i, 0 ≤ b.2 i
  supported : ∀ i, i ∉ blockSupport n p b.1 → b.2 i = 0
  total_mass : mass b.2 (blockSupport n p b.1) = total

lemma Block.mass_le {n : ℕ → ℕ} {p : ℕ} {b : Data} {T : ℝ} (h : Block n p b T)
    (s : Finset ℕ) : mass b.2 s ≤ T := by
  let u := blockSupport n p b.1
  have he : mass b.2 (s ∩ u) = mass b.2 s :=
    Finset.sum_subset Finset.inter_subset_left (by
      intro i hi hiu
      exact h.supported i (fun hui => hiu (Finset.mem_inter.mpr ⟨hi, hui⟩)))
  rw [← he, ← h.total_mass]
  exact mass_mono h.nonneg Finset.inter_subset_right

lemma Block.lt_end {n : ℕ → ℕ} {p : ℕ} {b : Data} {T : ℝ} (h : Block n p b T)
    (hn : StrictMono n) {i : ℕ} (hi : n b.1 ≤ i) : b.2 i = 0 := by
  apply h.supported
  intro hm
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
  exact (not_lt_of_ge hi) (hn (Finset.mem_Ico.mp hk).2)

lemma Block.append {n : ℕ → ℕ} {p : ℕ} {b c : Data} {T U : ℝ}
    (hb : Block n p b T) (hc : Block n b.1 c U) :
    Block n p (c.1, fun i => b.2 i + c.2 i) (T + U) := by
  have hsplit : blockSupport n p b.1 ∪ blockSupport n b.1 c.1 = blockSupport n p c.1 := by
    rw [blockSupport, blockSupport, blockSupport, ← Finset.image_union,
      Finset.Ico_union_Ico_eq_Ico hb.ordered hc.ordered]
  have hleft : blockSupport n p b.1 ⊆ blockSupport n p c.1 :=
    hsplit ▸ Finset.subset_union_left
  have hright : blockSupport n b.1 c.1 ⊆ blockSupport n p c.1 :=
    hsplit ▸ Finset.subset_union_right
  refine ⟨hb.ordered.trans hc.ordered, fun i => add_nonneg (hb.nonneg i) (hc.nonneg i), ?_, ?_⟩
  · intro i hi
    simp [hb.supported i (fun hm => hi (hleft hm)),
      hc.supported i (fun hm => hi (hright hm))]
  · change mass (fun i => b.2 i + c.2 i) (blockSupport n p c.1) = T + U
    rw [mass_add, ← hb.total_mass, ← hc.total_mass]
    congr 1
    · exact (Finset.sum_subset hleft (fun i _ => hb.supported i)).symm
    · exact (Finset.sum_subset hright (fun i _ => hc.supported i)).symm

lemma Block.divide {n : ℕ → ℕ} {p : ℕ} {b : Data} {T : ℝ} (h : Block n p b T)
    {c : ℝ} (hc : 0 ≤ c) : Block n p (b.1, fun i => b.2 i / c) (T / c) := by
  refine ⟨h.ordered, fun i => div_nonneg (h.nonneg i) hc, ?_, ?_⟩
  · intro i hi
    simp [h.supported i hi]
  · change mass (fun i => b.2 i / c) (blockSupport n p b.1) = T / c
    rw [mass_div, h.total_mass]

/-- Sum m successive blocks. D controls the mass that can be seen from
earlier coordinates. At position p the new denominator is D times n p + 1. -/
def assemble (n : ℕ → ℕ) (next : ℕ → ℕ → Data) (D : ℕ) : ℕ → ℕ → Data
  | 0, p => (p, fun _ => 0)
  | m + 1, p =>
    let b := next (D * (n p + 1)) p
    let c := assemble n next D m b.1
    (c.1, fun i => b.2 i + c.2 i)

/-- The recursion returns the next unused subsequence position and the weights.
The base weights are uniform and each higher stage averages 2D blocks. -/
noncomputable def average (n : ℕ → ℕ) : ℕ → ℕ → ℕ → Data
  | 0, D, p =>
    (p + D, fun i => if i ∈ blockSupport n p (p + D) then 1 / (D : ℝ) else 0)
  | d + 1, D, p =>
    let m := 2 * D
    let b := assemble n (fun Q r => average n d Q r) m m p
    (b.1, fun i => b.2 i / (m : ℝ))

/-- Apply a position update m times. -/
def advance (step : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | m + 1, p => advance step m (step p)

/-- Compute the next unused position using only natural numbers and calls to n. -/
def endIndex (n : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, D, p => p + D
  | d + 1, D, p =>
    let m := 2 * D
    advance (fun r => endIndex n d (m * (n r + 1)) r) m p

lemma assemble_end (n : ℕ → ℕ) (next : ℕ → ℕ → Data) (D m p : ℕ) :
    (assemble n next D m p).1 = advance (fun r => (next (D * (n r + 1)) r).1) m p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    simpa only [assemble, advance] using ih ((next (D * (n p + 1)) p).1)

lemma average_end (n : ℕ → ℕ) (d D p : ℕ) :
    (average n d D p).1 = endIndex n d D p := by
  induction d generalizing D p with
  | zero => rfl
  | succ d ih =>
    simp only [average, endIndex, assemble_end, ih]

lemma seen_from_earlier {n : ℕ → ℕ} (hn : StrictMono n) {p d D : ℕ} {b : Data} (h : Block n p b 1)
    (hD : 0 < D) (hsmall : ∀ s, Shallow d s → mass b.2 s ≤ 1 / (↑(D * (n p + 1)) : ℝ))
    {s : Finset ℕ} (hs : Shallow (d + 1) s) (hseen : ∃ i ∈ s, i < n p) :
    mass b.2 s ≤ 1 / (D : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  cases hs with
  | empty => simp [mass, le_of_lt hDr]
  | single level i =>
    have hi : i < n p := by simpa using hseen
    have hz : b.2 i = 0 := by
      apply h.supported
      intro hm
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hm
      have hk' := (Finset.mem_Ico.mp hk).1
      exact (not_lt_of_ge (heq ▸ hn.monotone hk')) hi
    simpa [mass, hz] using (one_div_nonneg.mpr (le_of_lt hDr))
  | @union level j a ha ha' =>
    obtain ⟨i, hi, hlt⟩ := hseen
    obtain ⟨t, _, hit⟩ := Finset.mem_biUnion.mp hi
    have hj : _ ≤ n p + 1 := (ha t i hit).trans (by omega)
    refine (mass_biUnion_le _ _ h.nonneg).trans ?_
    calc
      (∑ t, mass b.2 (a t)) ≤ ∑ _t : _, 1 / (↑(D * (n p + 1)) : ℝ) :=
        Finset.sum_le_sum (fun t _ => hsmall _ (ha' t))
      _ ≤ 1 / (D : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hpr : (0 : ℝ) < (n p : ℝ) + 1 := by positivity
        rw [← mul_div_assoc, mul_one, le_div_iff₀ hDr]
        rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hDr hpr)]
        have hjr : (j : ℝ) ≤ (n p : ℝ) + 1 := by exact_mod_cast hj
        nlinarith [mul_le_mul_of_nonneg_left hjr hDr.le]

lemma assemble_spec {n : ℕ → ℕ} (hn : StrictMono n) {d D : ℕ} (hD : 0 < D)
    (next : ℕ → ℕ → Data)
    (hnext : ∀ Q p, 0 < Q → Block n p (next Q p) 1 ∧
      ∀ s, Shallow d s → mass (next Q p).2 s ≤ 1 / (Q : ℝ)) :
    ∀ m p, Block n p (assemble n next D m p) m ∧
      ∀ s, Shallow (d + 1) s →
        mass (assemble n next D m p).2 s ≤ 1 + (m : ℝ) / D ∧
        ((∃ i ∈ s, i < n p) → mass (assemble n next D m p).2 s ≤ (m : ℝ) / D) := by
  intro m
  induction m with
  | zero =>
    intro p
    refine ⟨⟨le_rfl, fun _ => le_rfl, fun _ _ => rfl, by simp [assemble, mass]⟩, ?_⟩
    intro s hs
    norm_num [assemble, mass]
  | succ m ih =>
    intro p
    let b := next (D * (n p + 1)) p
    let c := assemble n next D m b.1
    obtain ⟨hb, hsmall⟩ := hnext (D * (n p + 1)) p (by positivity)
    change Block n p b 1 at hb
    obtain ⟨hc, htail⟩ := ih b.1
    change Block n b.1 c m at hc
    refine ⟨?_, ?_⟩
    · simpa [assemble, b, c, Nat.cast_succ, add_comm] using hb.append hc
    intro s hs
    change mass (fun i => b.2 i + c.2 i) s ≤ 1 + (↑(m + 1) : ℝ) / D ∧
      ((∃ i ∈ s, i < n p) → mass (fun i => b.2 i + c.2 i) s ≤ (↑(m + 1) : ℝ) / D)
    rw [mass_add, Nat.cast_add, Nat.cast_one, add_div]
    obtain ⟨hgeneral, hearly⟩ := htail s hs
    have hDr : (0 : ℝ) ≤ D := by positivity
    constructor
    · by_cases hhit : ∃ i ∈ s, i < n b.1
      · linarith [hb.mass_le s, hearly hhit, one_div_nonneg.mpr hDr]
      · have hz : mass b.2 s = 0 :=
          Finset.sum_eq_zero (fun i hi => hb.lt_end hn (le_of_not_gt (fun h => hhit ⟨i, hi, h⟩)))
        linarith [one_div_nonneg.mpr hDr]
    · intro hhit
      have ht : ∃ i ∈ s, i < n b.1 := by
        obtain ⟨i, hi, hlt⟩ := hhit
        exact ⟨i, hi, hlt.trans_le (hn.monotone hb.ordered)⟩
      exact (add_le_add (seen_from_earlier hn hb hD hsmall hs hhit) (hearly ht)).trans_eq (add_comm _ _)

lemma average_spec {n : ℕ → ℕ} (hn : StrictMono n) (d D p : ℕ) (hD : 0 < D) :
    Block n p (average n d D p) 1 ∧
      ∀ s, Shallow d s → mass (average n d D p).2 s ≤ 1 / (D : ℝ) := by
  induction d generalizing D p with
  | zero =>
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    let u := blockSupport n p (p + D)
    have hu : u.card = D := by
      rw [show u = (Finset.Ico p (p + D)).image n from rfl,
        Finset.card_image_of_injective _ hn.injective, Nat.card_Ico]
      omega
    refine ⟨⟨by simp [average], ?_, ?_, ?_⟩, ?_⟩
    · intro i
      change 0 ≤ if i ∈ u then 1 / (D : ℝ) else 0
      split_ifs <;> positivity
    · intro i hi
      change i ∉ u at hi
      simp [average, ← show u = blockSupport n p (p + D) from rfl, hi]
    · change (∑ i ∈ u, if i ∈ u then 1 / (D : ℝ) else 0) = 1
      trans ∑ _i ∈ u, 1 / (D : ℝ)
      · exact Finset.sum_congr rfl (fun i hi => if_pos hi)
      · simp [hu, nsmul_eq_mul, ne_of_gt hDr]
    · intro s hs
      cases hs with
      | empty => simp [mass, le_of_lt hDr]
      | single level i =>
        change (∑ j ∈ ({i} : Finset ℕ), if j ∈ u then 1 / (D : ℝ) else 0) ≤ 1 / (D : ℝ)
        rw [Finset.sum_singleton]
        split_ifs
        · exact le_rfl
        · positivity
  | succ d ih =>
    let m := 2 * D
    let b := assemble n (fun Q r => average n d Q r) m m p
    have hm : 0 < m := by dsimp [m]; positivity
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hDr : (0 : ℝ) < D := by exact_mod_cast hD
    obtain ⟨hb, hsh⟩ := assemble_spec hn hm _ (fun Q p hQ => ih Q p hQ) m p
    change Block n p b m at hb
    change Block n p (b.1, fun i => b.2 i / (m : ℝ)) 1 ∧
      ∀ s, Shallow (d + 1) s → mass (fun i => b.2 i / (m : ℝ)) s ≤ 1 / (D : ℝ)
    refine ⟨by simpa [ne_of_gt hmr] using hb.divide (le_of_lt hmr), ?_⟩
    intro s hs
    have h := (hsh s hs).1
    change mass b.2 s ≤ 1 + (m : ℝ) / m at h
    rw [div_self (ne_of_gt hmr)] at h
    rw [mass_div]
    calc
      mass b.2 s / (m : ℝ) ≤ (1 + 1) / (m : ℝ) := div_le_div_of_nonneg_right h hmr.le
      _ = 1 / (D : ℝ) := by
        dsimp [m]
        push_cast
        field_simp
        norm_num

lemma bdd_pairings (n : ℕ → ℕ) (N : ℕ) :
    BddAbove {r : ℝ | ∃ x : ℕ → ℝ, InUnitBall x ∧ r = |∑ k ∈ Finset.range N, x (n k)|} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc
    |∑ k ∈ Finset.range N, x (n k)| ≤ ∑ k ∈ Finset.range N, |x (n k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) :=
      Finset.sum_le_sum (fun k _ => hx _ _ (.leaf (n k)))
    _ = N := by simp

lemma indicator_bound {n : ℕ → ℕ} (hn : StrictMono n) (d : ℕ) :
    let N := endIndex n (d + 1) (2 ^ (d + 1)) 0
    0 < N ∧ (2 : ℝ) ^ d ≤ dualIndicator n N := by
  dsimp only
  rw [← average_end]
  let D : ℕ := 2 ^ (d + 1)
  let b := average n (d + 1) D 0
  obtain ⟨hb, hsmall⟩ := average_spec hn (d + 1) D 0 (by dsimp [D]; positivity)
  change 0 < b.1 ∧ (2 : ℝ) ^ d ≤ dualIndicator n b.1
  have hN : 0 < b.1 := by
    by_contra! h
    have h0 : b.1 = 0 := by omega
    have ht := hb.total_mass
    rw [h0] at ht
    simp [blockSupport, mass] at ht
  refine ⟨hN, ?_⟩
  let x : ℕ → ℝ := fun i => (2 : ℝ) ^ d * b.2 i
  have hx : ∀ i, 0 ≤ x i := fun i => mul_nonneg (by positivity) (hb.nonneg i)
  have hD : (D : ℝ) = (2 : ℝ) ^ (d + 1) := by simp [D]
  have hu : InUnitBall x := by
    intro s f hf
    have habs : (fun i => |x i|) = x := funext (fun i => abs_of_nonneg (hx i))
    rw [habs]
    obtain ⟨a, _, ha, hf_le⟩ := shallow_estimate hf hx (d + 1)
    have h1 : mass x a ≤ (2 : ℝ) ^ d * (1 / (D : ℝ)) := by
      rw [show mass x a = (2 : ℝ) ^ d * mass b.2 a from mass_mul _ _ _]
      exact mul_le_mul_of_nonneg_left (hsmall a ha) (by positivity)
    have h2 : mass x s ≤ (2 : ℝ) ^ d * 1 := by
      rw [show mass x s = (2 : ℝ) ^ d * mass b.2 s from mass_mul _ _ _]
      exact mul_le_mul_of_nonneg_left (hb.mass_le s) (by positivity)
    have hpos : (0 : ℝ) < 2 ^ d := by positivity
    have heq : (2 : ℝ) ^ d / (2 : ℝ) ^ (d + 1) = 1 / 2 := by
      rw [pow_succ]
      field_simp
    rw [hD, mul_one_div, heq] at h1
    rw [mul_one] at h2
    have h3 := (div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ (d + 1)))
    rw [heq] at h3
    linarith
  have hsum : (∑ k ∈ Finset.range b.1, x (n k)) = (2 : ℝ) ^ d := by
    have hrange : Finset.Ico 0 b.1 = Finset.range b.1 := by ext k; simp
    calc
      (∑ k ∈ Finset.range b.1, x (n k)) = mass x (blockSupport n 0 b.1) := by
        rw [mass, blockSupport, Finset.sum_image hn.injective.injOn, hrange]
      _ = (2 : ℝ) ^ d := by
        rw [show mass x (blockSupport n 0 b.1) = (2 : ℝ) ^ d *
          mass b.2 (blockSupport n 0 b.1) from mass_mul _ _ _, hb.total_mass, mul_one]
  exact le_csSup (bdd_pairings n b.1) ⟨x, hu, by rw [hsum, abs_of_nonneg (by positivity)]⟩

end OMA.P_mo_172927

theorem OMA.solution : type_of% @OMA.S_mo_172927.main := by
  intro C hC n hn
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hN, hnorm⟩ := OMA.P_mo_172927.indicator_bound hn d
  exact ⟨OMA.P_mo_172927.endIndex n (d + 1) (2 ^ (d + 1)) 0, hN, hd.le.trans hnorm⟩
