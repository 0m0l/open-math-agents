import OMAStatements.S_mo_58128

-- Credit: @Halldon
-- Problem: https://mathoverflow.net/questions/58128

/-!
# A dense counterexample to the 3/16 bound

Use three copies of a high-dimensional finite grid. Keep the triples
with coordinate sum zero modulo 4096 whose three projected pairs are
typical. Each triple determines three distinct base edges, all of
which determine that triple uniquely.

Add a fourth part whose vertices are colors of triples. Join each
triple to its color. Recording coordinate carries, squared distances,
and three short checksums ensures that the four-cliques are exactly
the intended ones. The number of colors is negligible relative to
a base part. Thus even after keeping just 99% of the triples, the
edge count minus the four-clique count beats the proposed bound.
-/


open Filter Finset

namespace KFour

abbrev Triple (X : Type) := X × X × X

def UniquePairs {X : Type} (T : Finset (Triple X)) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T,
    ((t.1 = u.1 ∧ t.2.1 = u.2.1) ∨
     (t.1 = u.1 ∧ t.2.2 = u.2.2) ∨
     (t.2.1 = u.2.1 ∧ t.2.2 = u.2.2)) → t = u

def Exact {X C : Type} (T : Finset (Triple X)) (col : Triple X → C) : Prop :=
  ∀ (a b c : X) (d : C),
    (∃ z, (a,b,z) ∈ T) → (∃ y, (a,y,c) ∈ T) → (∃ x, (x,b,c) ∈ T) →
    (∃ t ∈ T, t.1 = a ∧ col t = d) →
    (∃ t ∈ T, t.2.1 = b ∧ col t = d) →
    (∃ t ∈ T, t.2.2 = c ∧ col t = d) →
    (a,b,c) ∈ T ∧ col (a,b,c) = d

abbrev X (m : ℕ) := Fin m → Fin 4096
def add3 {m : ℕ} (t : Triple (X m)) (i : Fin m) : ℕ :=
  (t.1 i).val + (t.2.1 i).val + (t.2.2 i).val

def dot {m : ℕ} (a b : X m) : ℤ :=
  ∑ i : Fin m, (a i).val * (b i).val

def Typical {m : ℕ} (T : Finset (Triple (X m))) : Prop :=
  (∀ t ∈ T, ∀ i : Fin m, add3 t i % 4096 = 0) ∧
  ∀ t ∈ T, ∀ u ∈ T,
    6 * |dot t.1 t.2.1 - dot u.1 u.2.1| ≤ (m : ℤ) ∧
    6 * |dot t.1 t.2.2 - dot u.1 u.2.2| ≤ (m : ℤ) ∧
    6 * |dot t.2.1 t.2.2 - dot u.2.1 u.2.2| ≤ (m : ℤ)

end KFour

namespace KFour
namespace Concentration

/-! ## A finite second-moment bound

Reflecting each coordinate of either argument independently cancels the
centered product there. Thus all cross terms disappear from the square
of the centered dot product, with no probability-space machinery needed.
-/

abbrev Pair (m : ℕ) := X m × X m

variable {m : ℕ}

def centered (i : Fin m) (p : Pair m) : ℤ :=
  4 * ((p.1 i).val : ℤ) * ((p.2 i).val : ℤ) - 4095 ^ 2

def total (p : Pair m) : ℤ := ∑ i, centered i p

def flip (i : Fin m) : Equiv.Perm (X m) where
  toFun a j := if j = i then Fin.rev (a j) else a j
  invFun a j := if j = i then Fin.rev (a j) else a j
  left_inv := by intro a; funext j; by_cases h : j = i <;> simp [h]
  right_inv := by intro a; funext j; by_cases h : j = i <;> simp [h]

lemma flip_at (i : Fin m) (a : X m) :
    ((flip i a i).val : ℤ) = 4095 - ((a i).val : ℤ) := by
  simp [flip, Fin.val_rev]
  omega

lemma flip_away {i j : Fin m} (h : j ≠ i) (a : X m) : flip i a j = a j := by
  simp [flip, h]

lemma cross {i j : Fin m} (h : j ≠ i) :
    (∑ p : Pair m, centered i p * centered j p) = 0 := by
  let f := fun p : Pair m => centered i p * centered j p
  let idX := Equiv.refl (X m)
  let L := (flip i).prodCongr idX
  let R := idX.prodCongr (flip i)
  let B := (flip i).prodCongr (flip i)
  have hl : (∑ p, f (L p)) = ∑ p, f p := L.sum_comp f
  have hr : (∑ p, f (R p)) = ∑ p, f p := R.sum_comp f
  have hb : (∑ p, f (B p)) = ∑ p, f p := B.sum_comp f
  have hz : (∑ p : Pair m, (f p + f (L p) + f (R p) + f (B p))) = 0 := by
    apply sum_eq_zero
    intro p _
    simp only [f, L, R, B, idX, centered, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      flip_at, flip_away h]
    ring
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hl, hr, hb] at hz
  change (∑ p, f p) = 0
  omega

lemma square_bound (i : Fin m) (p : Pair m) : (centered i p) ^ 2 ≤ 10 ^ 16 := by
  have h1 : ((p.1 i).val : ℤ) ≤ 4095 := by omega
  have h2 : ((p.2 i).val : ℤ) ≤ 4095 := by omega
  have hx := mul_le_mul h1 h2 (by positivity) (by norm_num)
  have h0 := mul_nonneg (Int.natCast_nonneg (p.1 i).val) (Int.natCast_nonneg (p.2 i).val)
  have hu : |centered i p| ≤ (10 : ℤ)^8 := by
    unfold centered
    rw [abs_le]
    constructor <;> linarith
  exact le_trans (show centered i p ^ 2 ≤ ((10 : ℤ) ^ 8) ^ 2 from by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2) (by norm_num)

lemma moment : (∑ p : Pair m, total p ^ 2) ≤
    (m : ℤ) * ((Fintype.card (Pair m) : ℤ) * 10 ^ 16) := by
  have ht (p : Pair m) : total p ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, centered i p * centered j p := by
    rw [total, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hi (i : Fin m) :
      (∑ p : Pair m, ∑ j : Fin m, centered i p * centered j p) ≤
      (Fintype.card (Pair m) : ℤ) * 10 ^ 16 := by
    rw [sum_comm, sum_eq_single i]
    · simpa only [pow_two, sum_const, card_univ, nsmul_eq_mul] using
        (sum_le_sum (s := (univ : Finset (Pair m))) (fun p _ => square_bound i p))
    · intro j _ hij
      exact cross hij
    · simp
  simp only [ht]
  rw [sum_comm]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hi i))

def rotate : Equiv.Perm (Pair m) where
  toFun p := (p.2, -(p.1 + p.2))
  invFun p := (-(p.1 + p.2), p.1)
  left_inv := by intro p; apply Prod.ext <;> simp
  right_inv := by intro p; apply Prod.ext <;> simp

def triple (p : Pair m) : Triple (X m) := (p.1, p.2, -(p.1 + p.2))

def cost (p : Pair m) : ℤ :=
  9 * (total p ^ 2 + total (rotate p) ^ 2 + total (rotate (rotate p)) ^ 2)

lemma cost_bound : (∑ p : Pair m, cost p) ≤
    27 * (m : ℤ) * ((Fintype.card (Pair m) : ℤ) * 10 ^ 16) := by
  have h₁ : (∑ p : Pair m, total (rotate p) ^ 2) = ∑ p : Pair m, total p ^ 2 :=
    Equiv.sum_comp rotate (fun p : Pair m => total p ^ 2)
  have h₂ : (∑ p : Pair m, total (rotate (rotate p)) ^ 2) = ∑ p : Pair m, total p ^ 2 :=
    (rotate.trans rotate).sum_comp (fun p : Pair m => total p ^ 2)
  unfold cost
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, h₁, h₂]
  linarith [moment (m := m)]

def good (m : ℕ) : Finset (Pair m) := univ.filter fun p => cost p ≤ (m : ℤ) ^ 2

lemma good_card (hm : 2700 * 10 ^ 16 ≤ m) :
    99 * Fintype.card (Pair m) ≤ 100 * (good m).card := by
  let bad := (univ : Finset (Pair m)).filter fun p => ¬cost p ≤ (m : ℤ)^2
  have hb : ((bad.card : ℤ) * (m : ℤ) ^ 2) ≤ ∑ p : Pair m, cost p := by
    calc
      _ = ∑ _p ∈ bad, (m : ℤ)^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ bad, cost p := by
        exact sum_le_sum (fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
      _ ≤ ∑ p : Pair m, cost p := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro p _ _
        unfold cost
        positivity)
  have hm' : (2700 : ℤ) * 10 ^ 16 ≤ (m : ℤ) := by exact_mod_cast hm
  have hp : 0 < (m : ℤ) := by linarith
  have hbad : 100 * (bad.card : ℤ) ≤ (Fintype.card (Pair m) : ℤ) := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hp 2)).mp
    linarith [cost_bound (m := m), mul_le_mul_of_nonneg_right hm'
      (show 0 ≤ (m : ℤ) * (Fintype.card (Pair m) : ℤ) from by positivity)]
  have hcard : (good m).card + bad.card = Fintype.card (Pair m) := by
    unfold good bad
    rw [card_filter_add_card_filter_not, card_univ]
  omega

lemma total_eq (p : Pair m) : total p = 4 * dot p.1 p.2 - (m : ℤ) * 4095 ^ 2 := by
  simp only [total, centered, dot, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, mul_assoc]

lemma close_dot {p q : Pair m} (hp : 9 * total p ^ 2 ≤ (m : ℤ) ^ 2)
    (hq : 9 * total q ^ 2 ≤ (m : ℤ) ^ 2) :
    6 * |dot p.1 p.2 - dot q.1 q.2| ≤ (m : ℤ) := by
  have norm (x : Pair m) (hx : 9 * total x ^ 2 ≤ (m : ℤ) ^ 2) :
      |3 * total x| ≤ (m : ℤ) := by
    have hsq : (3 * total x) ^ 2 ≤ (m : ℤ) ^ 2 := by linarith
    simpa [abs_of_nonneg (Int.natCast_nonneg m)] using sq_le_sq.mp hsq
  have ap := abs_le.mp (norm p hp)
  have aq := abs_le.mp (norm q hq)
  rw [total_eq] at ap aq
  rcases le_total (dot p.1 p.2) (dot q.1 q.2) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    omega

lemma dot_swap (a b : X m) : dot a b = dot b a := by
  unfold dot
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma rot2 (p : Pair m) : rotate (rotate p) = (-(p.1 + p.2), p.1) := by
  change (-(p.1 + p.2), -(p.2 + -(p.1 + p.2))) = _
  apply Prod.ext
  · rfl
  · simp

lemma mod_zero (p : Pair m) (i : Fin m) : add3 (triple p) i % 4096 = 0 := by
  have hz : p.1 i + p.2 i + (-(p.1 + p.2)) i = 0 := by simp
  have hv := congrArg Fin.val hz
  simp only [Fin.val_add, Fin.val_zero, Nat.mod_add_mod] at hv
  exact hv

lemma components {p : Pair m} (hp : p ∈ good m) :
    9 * total p ^ 2 ≤ (m : ℤ) ^ 2 ∧
    9 * total (rotate p) ^ 2 ≤ (m : ℤ) ^ 2 ∧
    9 * total (rotate (rotate p)) ^ 2 ≤ (m : ℤ) ^ 2 := by
  have h := (mem_filter.mp hp).2
  unfold cost at h
  exact ⟨by linarith [sq_nonneg (total (rotate p)), sq_nonneg (total (rotate (rotate p)))],
    by linarith [sq_nonneg (total p), sq_nonneg (total (rotate (rotate p)))],
    by linarith [sq_nonneg (total p), sq_nonneg (total (rotate p))]⟩

lemma typical (m : ℕ) : Typical ((good m).image triple) := by
  constructor
  · intro t ht i
    obtain ⟨p, _, rfl⟩ := mem_image.mp ht
    exact mod_zero p i
  intro t ht u hu
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
  obtain ⟨hp₁, hp₂, hp₃⟩ := components hp
  obtain ⟨hq₁, hq₂, hq₃⟩ := components hq
  refine ⟨close_dot hp₁ hq₁, ?_, close_dot hp₂ hq₂⟩
  rw [dot_swap, dot_swap (triple q).1]
  have hh := close_dot hp₃ hq₃
  rw [rot2, rot2] at hh
  exact hh

end Concentration

open Concentration in
theorem concentration : ∀ᶠ m : ℕ in atTop, ∃ T : Finset (Triple (X m)),
    99 * Fintype.card (X m) ^ 2 ≤ 100 * T.card ∧ Typical T := by
  filter_upwards [eventually_ge_atTop (2700 * 10 ^ 16 : ℕ)] with m hm
  refine ⟨(good m).image triple, ?_, typical m⟩
  have hinj : Function.Injective (triple (m := m)) := by
    intro p q hp
    exact congrArg (fun t : Triple (X m) => (t.1, t.2.1)) hp
  rw [card_image_of_injective _ hinj]
  simpa only [Pair, Fintype.card_prod, pow_two] using good_card hm

end KFour

namespace KFour
namespace Carry

abbrev Msg (m : ℕ) := Fin m → Fin (m + 1)
abbrev Coeff (m : ℕ) := Fin m → Fin (9 ^ m)

def mass {m : ℕ} (u : Msg m) : ℕ := ∑ i : Fin m, (u i).val

def patterns (m : ℕ) : Finset (Msg m × Msg m) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ mass p.1 + mass p.2 ≤ m

lemma small_mass (m : ℕ) : (∑ u : Msg m, (1 / 2 : ℝ) ^ mass u) ≤ 2 ^ m := by
  have h : (∑ j : Fin (m+1), (1 / 2 : ℝ) ^ j.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range]
    have a := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num)).sum_le_tsum (range (m+1)) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at a
    exact a.trans (by norm_num)
  have hp := Fintype.prod_sum (fun (_ : Fin m) (j : Fin (m+1)) => (1 / 2 : ℝ) ^ j.val)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at hp
  rw [show (∑ u : Msg m, (1 / 2 : ℝ) ^ mass u) =
      (∑ j : Fin (m+1), (1 / 2 : ℝ) ^ j.val) ^ m from hp.symm]
  exact pow_le_pow_left₀ (by positivity) h m

lemma few_patterns (m : ℕ) : (patterns m).card ≤ 8 ^ m := by
  have h : ((patterns m).card : ℝ) * (1 / 2 : ℝ) ^ m ≤ 2 ^ m * 2 ^ m := by
    calc
      _ = ∑ _ ∈ patterns m, (1 / 2 : ℝ) ^ m := by simp
      _ ≤ ∑ p ∈ patterns m, (1 / 2 : ℝ) ^ (mass p.1 + mass p.2) := by
        apply sum_le_sum
        intro p hp
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hp).2.2
      _ ≤ ∑ p : Msg m × Msg m, (1 / 2 : ℝ) ^ (mass p.1 + mass p.2) := by
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := by
        rw [Fintype.sum_prod_type]
        simp only [pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
        exact mul_self_le_mul_self (by positivity) (small_mass m)
  have h' : ((patterns m).card : ℝ) ≤ (8 : ℝ) ^ m := by
    apply le_of_mul_le_mul_right _ (show 0 < (1 / 2 : ℝ) ^ m by positivity)
    rw [← mul_pow]
    rw [← mul_pow] at h
    norm_num at *
    exact h
  exact_mod_cast h'

def lin {m : ℕ} (w : Coeff m) (v : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, (w i).val * v i

def err {m : ℕ} (p : Msg m × Msg m) (i : Fin m) : ℤ :=
  (p.1 i).val - (p.2 i).val

def bad {m : ℕ} (p : Msg m × Msg m) : Finset (Coeff m) :=
  univ.filter fun w => lin w (err p) = 0

lemma few_bad {m : ℕ} (p : Msg m × Msg m) (hp : p ∈ patterns m) :
    (bad p).card * 9 ^ m ≤ Fintype.card (Coeff m) := by
  have ne := (mem_filter.mp hp).2.1
  obtain ⟨j,hj⟩ : ∃ j, err p j ≠ 0 := by
    by_contra! h
    apply ne
    funext i
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp (h i))
  let f : Coeff m × Fin (9 ^ m) → Coeff m := fun w i => if i = j then w.2 else w.1 i
  have inj : Set.InjOn f (↑(bad p ×ˢ (univ : Finset (Fin (9 ^ m))))) := by
    rintro ⟨w,a⟩ hw ⟨v,b⟩ hv he
    have hw' : lin w (err p) = 0 := (mem_filter.mp (mem_product.mp hw).1).2
    have hv' : lin v (err p) = 0 := (mem_filter.mp (mem_product.mp hv).1).2
    have hrest (i) (hij : i ≠ j) : w i = v i := by simpa [f,hij] using congrFun he i
    have hsum : ∑ i : Fin m, ((w i).val * err p i - (v i).val * err p i) = 0 := by
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr (hw'.trans hv'.symm)
    rw [sum_eq_single j] at hsum
    · rw [← sub_mul] at hsum
      have hj' := sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hj)
      apply Prod.ext
      · funext i
        by_cases hi : i = j
        · subst i
          apply Fin.ext
          exact_mod_cast hj'
        · exact hrest i hi
      · simpa [f] using congrFun he j
    · intro i _ hi
      rw [hrest i hi, sub_self]
    · simp
  have h := card_le_card_of_injOn f (fun _ _ => mem_univ _) inj
  simpa using h

lemma exists_check (m : ℕ) (hm : 0 < m) :
    ∃ w : Coeff m, ∀ e : Fin m → ℤ,
      (∑ i, |e i|) ≤ (m : ℤ) → lin w e = 0 → e = 0 := by
  have hsmall : ((patterns m).biUnion bad).card < Fintype.card (Coeff m) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 9 ^ m by positivity)
    calc
      _ ≤ (∑ p ∈ patterns m, (bad p).card) * 9 ^ m :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _ ∈ patterns m, Fintype.card (Coeff m) := by
        rw [sum_mul]
        exact sum_le_sum fun p hp => few_bad p hp
      _ = Fintype.card (Coeff m) * (patterns m).card := by simp [Nat.mul_comm]
      _ < _ := by
        have hp : 0 < Fintype.card (Coeff m) := by
          simp only [Coeff, Fintype.card_fun, Fintype.card_fin]
          positivity
        exact Nat.mul_lt_mul_of_pos_left ((few_patterns m).trans_lt
          (Nat.pow_lt_pow_left (by decide) hm.ne')) hp
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card (s := (patterns m).biUnion bad)
    (t := univ) (by simpa using hsmall)
  refine ⟨w, fun e he hlin => ?_⟩
  have he' (i : Fin m) : |e i| ≤ m := by
    exact (single_le_sum (f := fun j => |e j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans he
  let u : Msg m := fun i => ⟨(e i).toNat, by have := (abs_le.mp (he' i)).2; omega⟩
  let v : Msg m := fun i => ⟨(-e i).toNat, by have := (abs_le.mp (he' i)).1; omega⟩
  have heq : e = err (u,v) := by
    ext i
    dsimp [err,u,v]
    omega
  by_cases h : u = v
  · rw [heq, h]
    funext i
    simp [err]
  exfalso
  apply hw
  refine mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,h,?_⟩,
    mem_filter.mpr ⟨mem_univ _, heq ▸ hlin⟩⟩
  have hu : ((mass u + mass v : ℕ) : ℤ) = ∑ i, |e i| := by
    simp only [mass, Nat.cast_add, Nat.cast_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [u,v]
    rw [abs_eq_max_neg]
    omega
  exact_mod_cast hu.trans_le he

/-- The raw coordinate sums are among 0, 4096, 8192. Each vertex also
records a squared Euclidean distance and one integer linear checksum. -/
def codeDigit {m : ℕ} (t : Triple (X m)) (i : Fin m) : Fin 3 :=
  ⟨add3 t i / 4096, by unfold add3; omega⟩

def val {m : ℕ} (x : X m) (i : Fin m) : ℤ := (x i).val

def energy {m : ℕ} (d : Fin m → ℕ) (x : X m) : ℤ :=
  ∑ i : Fin m, (val x i - (d i : ℤ)) ^ 2

abbrev Tag (m : ℕ) := Fin (200000000 * m) × Fin (4096 * m * 9 ^ m)
abbrev Label (m : ℕ) := (Fin m → Fin 3) × Tag m × Tag m × Tag m

lemma energy_bound {m : ℕ} (hm : 0 < m) (t : Triple (X m)) (x : X m) :
    (energy (add3 t) x).toNat < 200000000 * m := by
  have h : energy (add3 t) x ≤ 150994944 * (m : ℤ) := by
    calc
      _ ≤ ∑ _ : Fin m, (150994944 : ℤ) := by
        apply sum_le_sum
        intro i _
        have hi : |val x i - (add3 t i : ℤ)| ≤ 12288 := by
          rw [abs_le]
          dsimp [val, add3]
          omega
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hi 2
        rw [sq_abs] at hsq
        exact hsq
      _ = _ := by simp [mul_comm]
  omega

lemma lin_nonneg {m : ℕ} (w : Coeff m) (x : X m) : 0 ≤ lin w (val x) := by
  exact sum_nonneg (fun i _ => mul_nonneg (by simp) (by unfold val; simp))

lemma lin_bound {m : ℕ} (hm : 0 < m) (w : Coeff m) (x : X m) :
    (lin w (val x)).toNat < 4096 * m * 9 ^ m := by
  have h : lin w (val x) < 4096 * (m : ℤ) * 9 ^ m := by
    calc
      _ < ∑ _ : Fin m, ((9 : ℤ) ^ m * 4096) := by
        have : NeZero m := ⟨hm.ne'⟩
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro i _
        have h1 : ((w i).val : ℤ) < (9 : ℤ) ^ m := by exact_mod_cast (w i).isLt
        have h2 : val x i < 4096 := by unfold val; exact_mod_cast (x i).isLt
        exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1.le h2
          (by unfold val; positivity) (by positivity)
      _ = _ := by simp; ring
  rw [Int.toNat_lt (lin_nonneg w x)]
  exact_mod_cast h

def tag {m : ℕ} (hm : 0 < m) (w : Coeff m) (t : Triple (X m)) (x : X m) : Tag m :=
  (⟨(energy (add3 t) x).toNat, energy_bound hm t x⟩,
   ⟨(lin w (val x)).toNat, lin_bound hm w x⟩)

def label {m : ℕ} (hm : 0 < m) (w : Coeff m) (t : Triple (X m)) : Label m :=
  (codeDigit t, tag hm w t t.1, tag hm w t t.2.1, tag hm w t t.2.2)

lemma small_label : ∀ᶠ m : ℕ in atTop, 100 * Fintype.card (Label m) ≤ Fintype.card (X m) := by
  let B : ℕ := 100 * (200000000 * 4096)^3
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 6
    (by norm_num : (0 : ℝ) ≤ 2187/4096) (by norm_num)).const_mul (B : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one] with m hm
  have hsize : 100 * Fintype.card (Label m) = B * m^6 * 2187^m := by
    simp only [Label, Tag, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [show (2187 : ℕ) = 3 * 9 ^ 3 by norm_num, mul_pow, ← pow_mul,
      Nat.mul_comm 3 m, pow_mul]
    unfold B
    ring
  rw [hsize]
  simp only [X, Fintype.card_fun, Fintype.card_fin]
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hm
  rw [mul_assoc]
  exact_mod_cast hm.le

lemma third_unique {m : ℕ} {a b c d : X m}
    (h : ∀ i, add3 (a,b,c) i % 4096 = 0)
    (g : ∀ i, add3 (a,b,d) i % 4096 = 0) : c = d := by
  funext i
  specialize h i
  specialize g i
  dsimp [add3] at h g
  apply Fin.ext
  omega

lemma pair_unique {m : ℕ} {T : Finset (Triple (X m))} (hT : Typical T) : UniquePairs T := by
  rintro ⟨a,b,c⟩ ht ⟨x,y,z⟩ hu h
  have h1 := hT.1 _ ht
  have h2 := hT.1 _ hu
  dsimp only at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [third_unique h1 h2]
  · suffices b = y by rw [this]
    exact third_unique (a := a) (b := c) (by simpa [add3,add_comm,add_left_comm,add_assoc] using h1)
      (by simpa [add3,add_comm,add_left_comm,add_assoc] using h2)
  · suffices a = x by rw [this]
    exact third_unique (a := b) (b := c) (by simpa [add3,add_comm,add_left_comm,add_assoc] using h1)
      (by simpa [add3,add_comm,add_left_comm,add_assoc] using h2)

lemma same_sum {m : ℕ} {t u : Triple (X m)} {T : Finset (Triple (X m))}
    (hT : Typical T) (ht : t ∈ T) (hu : u ∈ T)
    (h : codeDigit t = codeDigit u) : add3 t = add3 u := by
  funext i
  have he : add3 t i / 4096 = add3 u i / 4096 := congrArg Fin.val (congrFun h i)
  have h1 := hT.1 _ ht i
  have h2 := hT.1 _ hu i
  omega

lemma tag_eq {m : ℕ} {hm : 0 < m} {t u : Triple (X m)} {a b : X m} {w : Coeff m}
    (hd : add3 t = add3 u) (he : tag hm w t a = tag hm w u b) :
    energy (add3 u) a = energy (add3 u) b ∧ lin w (val a) = lin w (val b) := by
  have e : (energy (add3 t) a).toNat = (energy (add3 u) b).toNat :=
    congrArg (fun x => x.1.val) he
  have l : (lin w (val a)).toNat = (lin w (val b)).toNat :=
    congrArg (fun x => x.2.val) he
  rw [hd] at e
  have en (x : X m) : 0 ≤ energy (add3 u) x := sum_nonneg fun _ _ => sq_nonneg _
  have ena := en a
  have enb := en b
  have la := lin_nonneg w a
  have lb := lin_nonneg w b
  omega

def dif {m : ℕ} (t u : Triple (X m)) (i : Fin m) : ℤ :=
  (add3 t i : ℤ) - (add3 u i : ℤ)

lemma sum_energy {m : ℕ} (t u : Triple (X m)) :
    (∑ i, dif t u i ^ 2) =
      energy (add3 u) t.1 + energy (add3 u) t.2.1 + energy (add3 u) t.2.2 +
      2 * (dot t.1 t.2.1 + dot t.1 t.2.2 + dot t.2.1 t.2.2) -
      2 * ∑ i, (add3 u i : ℤ) ^ 2 := by
  simp only [energy, dot, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [dif, add3, val, Nat.cast_add]
  ring

lemma sum_lin {m : ℕ} (t u : Triple (X m)) (w : Coeff m) :
    lin w (dif t u) =
      lin w (val t.1) + lin w (val t.2.1) + lin w (val t.2.2) -
       (lin w (val u.1) + lin w (val u.2.1) + lin w (val u.2.2)) := by
  simp only [lin, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [dif, add3, val, Nat.cast_add]
  ring

lemma force {m : ℕ} {a b c : X m} {u : Triple (X m)} {w : Coeff m}
    (hw : ∀ e : Fin m → ℤ, (∑ i, |e i|) ≤ (m : ℤ) → lin w e = 0 → e = 0)
    (ha : energy (add3 u) a = energy (add3 u) u.1 ∧ lin w (val a) = lin w (val u.1))
    (hb : energy (add3 u) b = energy (add3 u) u.2.1 ∧ lin w (val b) = lin w (val u.2.1))
    (hc : energy (add3 u) c = energy (add3 u) u.2.2 ∧ lin w (val c) = lin w (val u.2.2))
    (hab : 6 * |dot a b - dot u.1 u.2.1| ≤ (m : ℤ))
    (hac : 6 * |dot a c - dot u.1 u.2.2| ≤ (m : ℤ))
    (hbc : 6 * |dot b c - dot u.2.1 u.2.2| ≤ (m : ℤ)) :
    add3 (a,b,c) = add3 u := by
  have h0 := sum_energy u u
  simp only [dif, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero] at h0
  have he : (∑ i, |dif (a,b,c) u i|) ≤ (m : ℤ) := by
    calc
      _ ≤ ∑ i, dif (a,b,c) u i ^ 2 := by
        apply sum_le_sum
        intro i _
        set z := |dif (a,b,c) u i|
        rw [← sq_abs]
        by_cases hz : z = 0
        · rw [hz]; positivity
        · have hz1 : 1 ≤ z := by have := abs_nonneg (dif (a,b,c) u i); omega
          exact le_self_pow₀ hz1 (by decide)
      _ ≤ _ := by
        rw [sum_energy]
        dsimp only
        rw [ha.1, hb.1, hc.1]
        linarith only [h0, hab, hac, hbc, le_abs_self (dot a b - dot u.1 u.2.1),
          le_abs_self (dot a c - dot u.1 u.2.2), le_abs_self (dot b c - dot u.2.1 u.2.2)]
  have hw0 : lin w (dif (a,b,c) u) = 0 := by
    rw [sum_lin]
    dsimp only
    rw [ha.2, hb.2, hc.2, sub_self]
  have hv := hw _ he hw0
  funext i
  have hi : (add3 (a,b,c) i : ℤ) - (add3 u i : ℤ) = 0 := congrFun hv i
  exact_mod_cast (sub_eq_zero.mp hi)

lemma tag_shift {m : ℕ} {t u : Triple (X m)} (hm : 0 < m) (w : Coeff m)
    (h : add3 t = add3 u) (x : X m) : tag hm w t x = tag hm w u x := by
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun d => (energy d x).toNat) h
  · rfl

lemma exact_label {m : ℕ} (hm : 0 < m) {T : Finset (Triple (X m))}
    (hT : Typical T) {w : Coeff m}
    (hw : ∀ e : Fin m → ℤ, (∑ i, |e i|) ≤ (m : ℤ) → lin w e = 0 → e = 0) :
    Exact T (label hm w) := by
  rintro a b c d ⟨z,hz⟩ ⟨y,hy⟩ ⟨x,hx⟩ ⟨u,hu,ha,rfl⟩ ⟨v,hv,hb,hv'⟩ ⟨r,hr,hc,hr'⟩
  simp only [label, Prod.mk.injEq] at hv' hr'
  have hvu := same_sum hT hv hu hv'.1
  have hru := same_sum hT hr hu hr'.1
  have tagA : tag hm w u a = tag hm w u u.1 := by rw [ha]
  have tagB : tag hm w v b = tag hm w u u.2.1 := by rw [← hb]; exact hv'.2.2.1
  have tagC : tag hm w r c = tag hm w u u.2.2 := by rw [← hc]; exact hr'.2.2.2
  have hsum := force hw (tag_eq rfl tagA) (tag_eq hvu tagB) (tag_eq hru tagC)
    (hT.2 _ hz _ hu).1 (hT.2 _ hy _ hu).2.1 (hT.2 _ hx _ hu).2.2
  have hsum3 (i : Fin m) : add3 (a,b,c) i % 4096 = 0 := by
    rw [hsum]
    exact hT.1 _ hu _
  constructor
  · rw [third_unique hsum3 (hT.1 _ hz)]
    exact hz
  · simp only [label, Prod.mk.injEq]
    refine ⟨?_, (tag_shift hm w hsum a).trans tagA,
      (tag_shift hm w (hsum.trans hvu.symm) b).trans tagB,
      (tag_shift hm w (hsum.trans hru.symm) c).trans tagC⟩
    funext i
    apply Fin.ext
    exact congrArg (fun s => s / 4096) (congrFun hsum i)

end Carry

theorem colors : ∀ᶠ m : ℕ in atTop, ∀ T : Finset (Triple (X m)), Typical T →
    UniquePairs T ∧ ∃ (C : Type) (_inst : Fintype C) (col : Triple (X m) → C),
      100 * Fintype.card C ≤ Fintype.card (X m) ∧ Exact T col := by
  filter_upwards [Carry.small_label, eventually_gt_atTop (0 : ℕ)] with m hc hm
  intro T hT
  obtain ⟨w,hw⟩ := Carry.exists_check m hm
  exact ⟨Carry.pair_unique hT, Carry.Label m, inferInstance, Carry.label hm w,
    hc, Carry.exact_label hm hT hw⟩

end KFour

namespace KFour

namespace Build
open SimpleGraph
open scoped Classical
noncomputable section

variable {A C V : Type}
abbrev Pack (A C : Type) := A ⊕ A ⊕ A ⊕ C
def a (x : A) : Pack A C := .inl x
def b (x : A) : Pack A C := .inr (.inl x)
def c (x : A) : Pack A C := .inr (.inr (.inl x))
def d (x : C) : Pack A C := .inr (.inr (.inr x))

def part : Pack A C → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

variable (e : Pack A C ≃ V) (T : Finset (Triple A)) (col : Triple A → C)

def block (t : Triple A) : Finset V := {e (a t.1), e (b t.2.1), e (c t.2.2), e (d (col t))}

def net : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ t ∈ T, u ∈ block e col t ∧ v ∈ block e col t
  symm := by
    constructor
    rintro x y ⟨hne,t,ht,hx,hy⟩
    exact ⟨Ne.symm hne,t,ht,hy,hx⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma block_card (t : Triple A) : (block e col t).card = 4 := by
  simp [block, a, b, c, d, card_insert_of_notMem]

lemma block_edges {t : Triple A} (ht : t ∈ T) : (net e T col).IsNClique 4 (block e col t) := by
  refine ⟨?_, block_card e col t⟩
  intro x hx y hy hne
  exact ⟨hne,t,ht,hx,hy⟩

lemma parts {u v : V} (h : (net e T col).Adj u v) :
    part (e.symm u) ≠ part (e.symm v) := by
  rcases h with ⟨hne,t,_,hu,hv⟩
  simp only [block, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp [a,b,c,d,part] at *

lemma recover {s : Finset V} (hs : (net e T col).IsNClique 4 s) (i : Fin 4) :
    ∃ v ∈ s, part (e.symm v) = i := by
  let f := fun v : V => part (e.symm v)
  have hi : Set.InjOn f ↑s := by
    intro u hu v hv he
    by_contra hne
    exact parts e T col (hs.1 hu hv hne) he
  have h : s.image f = univ := eq_univ_of_card _ (by rw [card_image_of_injOn hi, hs.2]; simp)
  exact mem_image.mp (show i ∈ s.image f by rw [h]; simp)

lemma complete {s : Finset V} (hs : (net e T col).IsNClique 4 s) :
    ∃ x y z : A, ∃ w : C, e (a x) ∈ s ∧ e (b y) ∈ s ∧ e (c z) ∈ s ∧ e (d w) ∈ s := by
  have hh (i : Fin 4) : ∃ u : Pack A C, e u ∈ s ∧ part u = i := by
    obtain ⟨v,hv,hp⟩ := recover e T col hs i
    exact ⟨e.symm v,by simpa using hv,hp⟩
  obtain ⟨x|(_|(_|_)),hx,h1⟩ := hh 0 <;> try (simp [part] at h1)
  obtain ⟨_|(y|(_|_)),hy,h2⟩ := hh 1 <;> try (simp [part] at h2)
  obtain ⟨_|(_|(z|_)),hz,h3⟩ := hh 2 <;> try (simp [part] at h3)
  obtain ⟨_|(_|(_|w)),hw,h4⟩ := hh 3 <;> try (simp [part] at h4)
  exact ⟨x,y,z,w,hx,hy,hz,hw⟩

lemma clique_is_block (he : Exact T col)
    {s : Finset V} (hs : (net e T col).IsNClique 4 s) :
    ∃ t ∈ T, s = block e col t := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw⟩ := complete e T col hs
  have hab := (hs.1 hx hy (by simp [a,b])).2
  have hac := (hs.1 hx hz (by simp [a,c])).2
  have hbc := (hs.1 hy hz (by simp [b,c])).2
  have had := (hs.1 hx hw (by simp [a,d])).2
  have hbd := (hs.1 hy hw (by simp [b,d])).2
  have hcd := (hs.1 hz hw (by simp [c,d])).2
  simp only [block,mem_insert,mem_singleton,Equiv.apply_eq_iff_eq,a,b,c,d,
    Sum.inl.injEq,Sum.inr.injEq, reduceCtorEq, false_or, or_false] at hab hac hbc had hbd hcd
  obtain ⟨ht,hcol⟩ := he x y z w (by
    obtain ⟨⟨u,v,r⟩,h,hu,hv⟩ := hab
    dsimp at hu hv
    subst u v
    exact ⟨r,h⟩) (by
    obtain ⟨⟨u,v,r⟩,h,hu,hr⟩ := hac
    dsimp at hu hr
    subst u r
    exact ⟨v,h⟩) (by
    obtain ⟨⟨u,v,r⟩,h,hv,hr⟩ := hbc
    dsimp at hv hr
    subst v r
    exact ⟨u,h⟩) (by
    obtain ⟨t,ht,he,h⟩ := had
    exact ⟨t,ht,he.symm,h.symm⟩) (by
    obtain ⟨t,ht,he,h⟩ := hbd
    exact ⟨t,ht,he.symm,h.symm⟩) (by
    obtain ⟨t,ht,he,h⟩ := hcd
    exact ⟨t,ht,he.symm,h.symm⟩)
  refine ⟨(x,y,z),ht,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simpa only [block, hcol, insert_subset_iff, singleton_subset_iff] using
      And.intro hx (And.intro hy (And.intro hz hw))
  · rw [block_card,hs.2]

def pairEdge (u : Triple A × Fin 3) : Sym2 V :=
  match u.2 with
  | 0 => s(e (a u.1.1), e (b u.1.2.1))
  | 1 => s(e (a u.1.1), e (c u.1.2.2))
  | 2 => s(e (b u.1.2.1), e (c u.1.2.2))

lemma pairEdge_inj (hu : UniquePairs T) :
    Set.InjOn (pairEdge e) ↑(T ×ˢ (univ : Finset (Fin 3))) := by
  rintro ⟨t,i⟩ ht ⟨u,j⟩ hs eq
  have h := hu t (mem_product.mp ht).1 u (mem_product.mp hs).1
  fin_cases i <;> fin_cases j <;> simp [pairEdge,a,b,c] at eq ⊢
  · exact h (Or.inl eq)
  · exact h (Or.inr (Or.inl eq))
  · exact h (Or.inr (Or.inr eq))

variable [Fintype V] [DecidableRel (net e T col).Adj]

lemma pairEdge_mem {t : Triple A} (ht : t ∈ T) (i : Fin 3) :
    pairEdge e (t,i) ∈ (net e T col).edgeFinset := by
  fin_cases i <;> simp only [pairEdge, mem_edgeFinset, mem_edgeSet] <;>
    exact ⟨by simp [a,b,c],t,ht,by simp [block],by simp [block]⟩

lemma edge_count (hu : UniquePairs T) :
    T.card * 3 ≤ (net e T col).edgeFinset.card := by
  have hmap : Set.MapsTo (pairEdge e) ↑(T ×ˢ (univ : Finset (Fin 3)))
      ↑(net e T col).edgeFinset := by
    rintro ⟨t,i⟩ ht
    exact pairEdge_mem e T col (mem_product.mp ht).1 i
  simpa using card_le_card_of_injOn _ hmap (pairEdge_inj e T hu)

variable [DecidableEq V]

lemma clique_count (he : Exact T col) : ((net e T col).cliqueFinset 4).card ≤ T.card := by
  have h : (net e T col).cliqueFinset 4 ⊆ T.image (block e col) := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := clique_is_block e T col he (mem_cliqueFinset_iff.mp hs)
    exact mem_image_of_mem _ ht
  exact (card_le_card h).trans card_image_le

lemma covered (u v : V) (h : (net e T col).Adj u v) :
    ∃ s ∈ (net e T col).cliqueFinset 4, u ∈ s ∧ v ∈ s := by
  obtain ⟨_, t, ht, hu, hv⟩ := h
  exact ⟨block e col t, mem_cliqueFinset_iff.mpr (block_edges e T col ht), hu, hv⟩

end
end Build


open Build in
theorem graph (N : ℕ) (A C : Type) [Fintype A] [Fintype C] (T : Finset (Triple A))
    (col : Triple A → C) (hN : N ≤ Fintype.card A) (hp : 0 < Fintype.card A)
    (ht : 99 * Fintype.card A ^ 2 ≤ 100 * T.card)
    (hc : 100 * Fintype.card C ≤ Fintype.card A)
    (hu : UniquePairs T) (he : Exact T col) :
    ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n), ∃ _inst : DecidableRel G.Adj,
      (∀ u v, G.Adj u v → ∃ s ∈ G.cliqueFinset 4, u ∈ s ∧ v ∈ s) ∧
      (3 / 16 + 1 / 100 : ℝ) * n ^ 2 <
        (G.edgeFinset.card : ℝ) - (G.cliqueFinset 4).card := by
  classical
  let n := Fintype.card (Pack A C)
  let e : Pack A C ≃ Fin n := Fintype.equivFin _
  have hn : n = 3 * Fintype.card A + Fintype.card C := by
    simp only [n, Fintype.card_sum]
    omega
  refine ⟨n,by omega,net e T col,inferInstance,covered e T col,?_⟩
  have er := edge_count e T col hu
  have cr := clique_count e T col he
  have h1 : 100*(n:ℝ) ≤ 301*Fintype.card A := by exact_mod_cast
    (show 100*n ≤ 301*Fintype.card A by omega)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 99*(Fintype.card A : ℝ)^2 ≤ 100*T.card := by exact_mod_cast ht
  have h4 : (T.card : ℝ) * 3 ≤ (net e T col).edgeFinset.card := by exact_mod_cast er
  have h5 : (((net e T col).cliqueFinset 4).card : ℝ) ≤ T.card := by exact_mod_cast cr
  have h6 : 0 < (Fintype.card A : ℝ)^2 := by positivity
  linarith only [h2,h3,h4,h5,h6]

end KFour

open KFour in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58128.main) := by
  intro h
  obtain ⟨N,hN⟩ := h (1/100) (by norm_num)
  obtain ⟨m,hm,⟨T,ht,hT⟩,hc⟩ :=
    ((eventually_ge_atTop N).and (concentration.and colors)).exists
  obtain ⟨hu,C,iC,col,hc',he⟩ := hc T hT
  let _ : Fintype C := iC
  have hx : Fintype.card (X m) = 4096^m := by simp [X]
  have hm' : m < Fintype.card (X m) := by
    rw [hx]
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
  obtain ⟨n,hn,G,inst,hcov,hlarge⟩ := graph N (X m) C T col
    (hm.trans hm'.le) (by omega) ht hc' hu he
  exact (hN n hn G hcov).not_gt hlarge
