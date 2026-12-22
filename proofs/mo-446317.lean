import OMAStatements.S_mo_446317

open OMA.S_mo_446317

namespace OMA.P_mo_446317
open Set Filter Topology Classical

/-! Section 1: Elementary 2D vector algebra on `ℝ × ℝ` -/

def dot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2
def normSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2
noncomputable def len (p : ℝ × ℝ) : ℝ := Real.sqrt (normSq p)
def rot90 (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)

lemma dot_comm (p q : ℝ × ℝ) : dot p q = dot q p := by
  unfold dot; ring

lemma dot_add_left (p q r : ℝ × ℝ) : dot (p + q) r = dot p r + dot q r := by
  unfold dot; simp; ring

lemma dot_add_right (p q r : ℝ × ℝ) : dot p (q + r) = dot p q + dot p r := by
  unfold dot; simp; ring

lemma dot_sub_left (p q r : ℝ × ℝ) : dot (p - q) r = dot p r - dot q r := by
  unfold dot; simp; ring

lemma dot_sub_right (p q r : ℝ × ℝ) : dot p (q - r) = dot p q - dot p r := by
  unfold dot; simp; ring

lemma dot_smul_left (a : ℝ) (p q : ℝ × ℝ) : dot (a • p) q = a * dot p q := by
  unfold dot; simp; ring

lemma dot_smul_right (a : ℝ) (p q : ℝ × ℝ) : dot p (a • q) = a * dot p q := by
  unfold dot; simp; ring

lemma dot_self (p : ℝ × ℝ) : dot p p = normSq p := by
  unfold dot normSq; ring

lemma normSq_nonneg (p : ℝ × ℝ) : 0 ≤ normSq p := by
  unfold normSq; positivity

lemma len_nonneg (p : ℝ × ℝ) : 0 ≤ len p := Real.sqrt_nonneg _

lemma len_sq (p : ℝ × ℝ) : (len p) ^ 2 = normSq p :=
  Real.sq_sqrt (normSq_nonneg p)

lemma normSq_pos_iff (p : ℝ × ℝ) : 0 < normSq p ↔ p ≠ 0 := by
  constructor
  · intro h hp; subst hp; simp [normSq] at h
  · intro h
    unfold normSq
    rcases p with ⟨x, y⟩
    by_contra hle
    push_neg at hle
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact h (Prod.ext hx hy)

lemma len_pos_iff (p : ℝ × ℝ) : 0 < len p ↔ p ≠ 0 := by
  rw [len, Real.sqrt_pos, normSq_pos_iff]

lemma dot_rot90_self (p : ℝ × ℝ) : dot p (rot90 p) = 0 := by
  unfold dot rot90; ring

lemma dot_self_rot90 (p : ℝ × ℝ) : dot (rot90 p) p = 0 := by
  unfold dot rot90; ring

lemma dot_rot90_rot90 (p q : ℝ × ℝ) : dot (rot90 p) (rot90 q) = dot p q := by
  unfold dot rot90; ring

lemma dot_rot90_skew (p q : ℝ × ℝ) : dot p (rot90 q) + dot q (rot90 p) = 0 := by
  unfold dot rot90; ring

lemma normSq_rot90 (p : ℝ × ℝ) : normSq (rot90 p) = normSq p := by
  unfold normSq rot90; ring

lemma normSq_smul (a : ℝ) (p : ℝ × ℝ) : normSq (a • p) = a ^ 2 * normSq p := by
  unfold normSq; simp; ring

lemma len_smul (a : ℝ) (p : ℝ × ℝ) : len (a • p) = |a| * len p := by
  rw [len, normSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, len]

lemma cauchy_schwarz (p q : ℝ × ℝ) : (dot p q) ^ 2 ≤ normSq p * normSq q := by
  unfold dot normSq
  nlinarith [sq_nonneg (p.1 * q.2 - p.2 * q.1)]

lemma abs_dot_le (p q : ℝ × ℝ) : |dot p q| ≤ len p * len q := by
  have h1 : (dot p q) ^ 2 ≤ (len p * len q) ^ 2 := by
    rw [mul_pow, len_sq, len_sq]
    exact cauchy_schwarz p q
  have h2 : 0 ≤ len p * len q := mul_nonneg (len_nonneg p) (len_nonneg q)
  nlinarith [sq_abs (dot p q), abs_nonneg (dot p q)]

lemma len_add_le (p q : ℝ × ℝ) : len (p + q) ≤ len p + len q := by
  have h1 : normSq (p + q) ≤ (len p + len q) ^ 2 := by
    have hcs := abs_dot_le p q
    have hle : dot p q ≤ len p * len q := (abs_le.mp hcs).2
    have hns : normSq (p + q) = normSq p + 2 * dot p q + normSq q := by
      unfold normSq dot; simp; ring
    rw [hns, add_sq, len_sq, len_sq]
    linarith
  have h2 : 0 ≤ len p + len q := add_nonneg (len_nonneg p) (len_nonneg q)
  exact Real.sqrt_le_iff.mpr ⟨h2, h1⟩

lemma abs_fst_le_len (p : ℝ × ℝ) : |p.1| ≤ len p := by
  have h : p.1 ^ 2 ≤ normSq p := by unfold normSq; linarith [sq_nonneg p.2]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

lemma abs_snd_le_len (p : ℝ × ℝ) : |p.2| ≤ len p := by
  have h : p.2 ^ 2 ≤ normSq p := by unfold normSq; linarith [sq_nonneg p.1]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

lemma dist_le_len_sub (p q : ℝ × ℝ) : dist p q ≤ len (p - q) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (abs_fst_le_len (p - q)) (abs_snd_le_len (p - q))

lemma len_sub_le_two_dist (p q : ℝ × ℝ) : len (p - q) ≤ 2 * dist p q := by
  have h1 : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq]; exact le_max_left _ _
  have h2 : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq]; exact le_max_right _ _
  have hsq : normSq (p - q) ≤ (2 * dist p q) ^ 2 := by
    unfold normSq
    simp only [Prod.fst_sub, Prod.snd_sub]
    have h1' : (p.1 - q.1) ^ 2 ≤ (dist p q) ^ 2 := by
      rw [← sq_abs (p.1 - q.1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2' : (p.2 - q.2) ^ 2 ≤ (dist p q) ^ 2 := by
      rw [← sq_abs (p.2 - q.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg (dist p q)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

lemma decomp_orthonormal (e v : ℝ × ℝ) (he : normSq e = 1) :
    v = dot v e • e + dot v (rot90 e) • rot90 e := by
  simp only [normSq] at he
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dot, rot90]
  · conv_lhs => rw [← mul_one v.1, ← he]
    ring
  · conv_lhs => rw [← mul_one v.2, ← he]
    ring

/-! Section 2: Uniform piecewise linear interpolation on `[0, 1]` -/

noncomputable def plInterp {α : Type*} [AddCommGroup α] [Module ℝ α]
    (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → α) (t : ℝ) : α :=
  let x := max 0 (min (m : ℝ) (t * (m : ℝ)))
  let k := min (m - 1) ⌊x⌋₊
  let lam := x - (k : ℝ)
  (1 - lam) • v ⟨k, by omega⟩ + lam • v ⟨k + 1, by omega⟩

lemma plInterp_seg {α : Type*} [AddCommGroup α] [Module ℝ α]
    (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → α)
    (i : Fin m) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    plInterp m hm v (((i : ℝ) + lam) / (m : ℝ)) =
      (1 - lam) • v ⟨i.1, by omega⟩ + lam • v ⟨i.1 + 1, by omega⟩ := by
  unfold plInterp
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_eq : ((i : ℝ) + lam) / (m : ℝ) * (m : ℝ) = (i : ℝ) + lam := div_mul_cancel₀ _ hmpos.ne'
  have hx0 : 0 ≤ (i : ℝ) + lam := by positivity
  have hxm : (i : ℝ) + lam ≤ (m : ℝ) := by
    have hi : (i.1 + 1 : ℕ) ≤ m := i.2
    have hi' : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
    linarith
  have hx : max 0 (min (m : ℝ) (((i : ℝ) + lam) / (m : ℝ) * (m : ℝ))) = (i : ℝ) + lam := by
    rw [hx_eq, min_eq_right hxm, max_eq_right hx0]
  simp only [hx]
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · by_cases him : i.1 + 1 < m
    · have hfl : ⌊(i : ℝ) + 1⌋₊ = i.1 + 1 := by
        rw [show (i : ℝ) + 1 = ((i.1 + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      have hmin : min (m - 1) (i.1 + 1) = i.1 + 1 := min_eq_right (by omega)
      simp only [hfl, hmin, Nat.cast_add, Nat.cast_one, sub_self, sub_zero, one_smul, zero_smul,
        add_zero, zero_add]
    · have hi_eq : i.1 = m - 1 := by omega
      have hfl : ⌊(i : ℝ) + 1⌋₊ = m := by
        rw [show (i : ℝ) + 1 = (m : ℝ) by exact_mod_cast (by omega : i.1 + 1 = m),
          Nat.floor_natCast]
      have hmin : min (m - 1) m = m - 1 := min_eq_left (by omega)
      simp only [hfl, hmin]
      have hsub : (i : ℝ) + 1 - ((m - 1 : ℕ) : ℝ) = 1 := by
        rw [← hi_eq]; ring
      rw [hsub]
      have heq : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨i.1 + 1, by omega⟩ := by
        ext; dsimp; try omega
      simp [heq]
  · have hfl : ⌊(i : ℝ) + lam⌋₊ = i.1 := by
      rw [Nat.floor_eq_iff hx0]
      exact ⟨by linarith, by linarith⟩
    have hmin : min (m - 1) i.1 = i.1 := min_eq_right (by omega)
    simp only [hfl, hmin, add_sub_cancel_left]

lemma plInterp_grid {α : Type*} [AddCommGroup α] [Module ℝ α]
    (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → α) (k : Fin (m + 1)) :
    plInterp m hm v ((k : ℝ) / (m : ℝ)) = v k := by
  by_cases hk : k.1 < m
  · have h := plInterp_seg m hm v ⟨k.1, hk⟩ 0 (le_refl 0) (by norm_num)
    simp only [add_zero, sub_zero, one_smul, zero_smul, add_zero] at h
    exact h
  · have hkm : k.1 = m := by omega
    have h := plInterp_seg m hm v ⟨m - 1, by omega⟩ 1 (by norm_num) (le_refl 1)
    have hnum : ((m - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = k.1)
    rw [hnum] at h
    simp only [sub_self, zero_smul, one_smul, zero_add] at h
    have hfin : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = k := by ext; dsimp; try omega
    rwa [hfin] at h

lemma plInterp_zero {α : Type*} [AddCommGroup α] [Module ℝ α]
    (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → α) :
    plInterp m hm v 0 = v ⟨0, by omega⟩ := by
  simpa using plInterp_grid m hm v ⟨0, by omega⟩

lemma plInterp_one {α : Type*} [AddCommGroup α] [Module ℝ α]
    (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → α) :
    plInterp m hm v 1 = v ⟨m, by omega⟩ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := plInterp_grid m hm v ⟨m, by omega⟩
  rwa [div_self hm0] at h

lemma plInterp_fst (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → ℝ × ℝ) (t : ℝ) :
    (plInterp m hm v t).1 = plInterp m hm (fun k => (v k).1) t := by
  simp [plInterp]

lemma plInterp_snd (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → ℝ × ℝ) (t : ℝ) :
    (plInterp m hm v t).2 = plInterp m hm (fun k => (v k).2) t := by
  simp [plInterp]

lemma plInterp_continuousOn_seg {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → α) (i : Fin m) :
    ContinuousOn (plInterp m hm v) (Icc ((i : ℝ) / m) (((i.1 + 1 : ℕ) : ℝ) / m)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfun : EqOn (plInterp m hm v)
      (fun t => (1 - (t * m - i)) • v ⟨i.1, by omega⟩ + (t * m - i) • v ⟨i.1 + 1, by omega⟩)
      (Icc ((i : ℝ) / m) (((i.1 + 1 : ℕ) : ℝ) / m)) := by
    intro t ht
    have h0 : 0 ≤ t * m - i := by
      have := (div_le_iff₀ hmpos).mp ht.1; linarith
    have h1 : t * m - i ≤ 1 := by
      have := (le_div_iff₀ hmpos).mp ht.2
      push_cast at this; linarith
    have ht_eq : t = ((i : ℝ) + (t * m - i)) / m := by field_simp; ring
    conv_lhs => rw [ht_eq]
    exact plInterp_seg m hm v i (t * m - i) h0 h1
  refine ContinuousOn.congr ?_ hfun
  fun_prop

lemma plInterp_continuousOn {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → α) :
    ContinuousOn (plInterp m hm v) (Icc 0 1) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices ∀ k : ℕ, k ≤ m → ContinuousOn (plInterp m hm v) (Icc 0 ((k : ℝ) / m)) by
    simpa [div_self hmpos.ne'] using this m (le_refl m)
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_div, Icc_self]
    exact continuousOn_singleton _ _
  | succ k ih =>
    have hsub : Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) / m) =
        Icc 0 ((k : ℝ) / m) ∪ Icc ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m) := by
      ext t
      simp only [mem_Icc, mem_union]
      have hkm : (k : ℝ) / m ≤ ((k + 1 : ℕ) : ℝ) / m := by
        apply div_le_div_of_nonneg_right _ hmpos.le
        push_cast; linarith
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
      constructor
      · intro ⟨h0, h1⟩
        by_cases ht : t ≤ (k : ℝ) / m
        · exact Or.inl ⟨h0, ht⟩
        · exact Or.inr ⟨le_of_not_ge ht, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · exact ⟨h0, h1.trans hkm⟩
        · exact ⟨hk0.trans h0, h1⟩
    rw [hsub]
    exact (ih (by omega)).union_of_isClosed (plInterp_continuousOn_seg m hm v ⟨k, by omega⟩)
      isClosed_Icc isClosed_Icc

lemma plInterp_real_lipschitz (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → ℝ) :
    ∃ L ≥ 0, ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      |plInterp m hm v a - plInterp m hm v b| ≤ L * |a - b| := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let M := ∑ i : Fin m, |v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hseg : ∀ (i : Fin m) (x y : ℝ),
      x ∈ Icc ((i : ℝ) / m) (((i.1 + 1 : ℕ) : ℝ) / m) →
      y ∈ Icc ((i : ℝ) / m) (((i.1 + 1 : ℕ) : ℝ) / m) →
      |plInterp m hm v x - plInterp m hm v y| ≤ (m : ℝ) * M * |x - y| := by
    intro i x y hx hy
    have hx0 : 0 ≤ x * m - i := by have := (div_le_iff₀ hmpos).mp hx.1; linarith
    have hx1 : x * m - i ≤ 1 := by
      have := (le_div_iff₀ hmpos).mp hx.2; push_cast at this; linarith
    have hy0 : 0 ≤ y * m - i := by have := (div_le_iff₀ hmpos).mp hy.1; linarith
    have hy1 : y * m - i ≤ 1 := by
      have := (le_div_iff₀ hmpos).mp hy.2; push_cast at this; linarith
    have hfx : plInterp m hm v x =
        (1 - (x * m - i)) * v ⟨i.1, by omega⟩ + (x * m - i) * v ⟨i.1 + 1, by omega⟩ := by
      have heq : x = ((i : ℝ) + (x * m - i)) / m := by field_simp; ring
      conv_lhs => rw [heq]
      simpa [smul_eq_mul] using plInterp_seg m hm v i (x * m - i) hx0 hx1
    have hfy : plInterp m hm v y =
        (1 - (y * m - i)) * v ⟨i.1, by omega⟩ + (y * m - i) * v ⟨i.1 + 1, by omega⟩ := by
      have heq : y = ((i : ℝ) + (y * m - i)) / m := by field_simp; ring
      conv_lhs => rw [heq]
      simpa [smul_eq_mul] using plInterp_seg m hm v i (y * m - i) hy0 hy1
    rw [hfx, hfy]
    have hdiff : (1 - (x * m - i)) * v ⟨i.1, by omega⟩ + (x * m - i) * v ⟨i.1 + 1, by omega⟩ -
        ((1 - (y * m - i)) * v ⟨i.1, by omega⟩ + (y * m - i) * v ⟨i.1 + 1, by omega⟩) =
        (m : ℝ) * (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) * (x - y) := by ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos hmpos]
    have hle : |v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩| ≤ M :=
      Finset.single_le_sum (f := fun j : Fin m => |v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hmpos.le) (abs_nonneg _)
  refine ⟨(m : ℝ) * M, by positivity, ?_⟩
  suffices hmono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      |plInterp m hm v b - plInterp m hm v a| ≤ (m : ℝ) * M * (b - a) by
    intro a b ha hb
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm (plInterp m hm v a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hmono a b ha.1 hab hb.2
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hmono b a hb.1 hba ha.2
  suffices ∀ k : ℕ, k ≤ m → ∀ a b, 0 ≤ a → a ≤ b → b ≤ (k : ℝ) / m →
      |plInterp m hm v b - plInterp m hm v a| ≤ (m : ℝ) * M * (b - a) by
    intro a b ha hab hb
    exact this m (le_refl m) a b ha hab (by rwa [div_self hmpos.ne'])
  intro k hk
  induction k with
  | zero =>
    intro a b ha hab hb
    simp only [Nat.cast_zero, zero_div] at hb
    have : a = b := by linarith
    subst this; simp
  | succ k ih =>
    intro a b ha hab hb
    let c : ℝ := (k : ℝ) / m
    by_cases hbc : b ≤ c
    · exact ih (by omega) a b ha hab hbc
    · push_neg at hbc
      by_cases hac : a ≤ c
      · have h1 := ih (by omega) a c ha hac (le_refl c)
        have h2 := hseg ⟨k, by omega⟩ b c ⟨hbc.le, hb⟩ ⟨le_refl c, by
          apply div_le_div_of_nonneg_right _ hmpos.le; push_cast; linarith⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hbc.le)] at h2
        calc |plInterp m hm v b - plInterp m hm v a|
            = |(plInterp m hm v b - plInterp m hm v c) +
                (plInterp m hm v c - plInterp m hm v a)| := by ring_nf
          _ ≤ |plInterp m hm v b - plInterp m hm v c| +
                |plInterp m hm v c - plInterp m hm v a| := abs_add_le _ _
          _ ≤ (m : ℝ) * M * (b - c) + (m : ℝ) * M * (c - a) := add_le_add h2 h1
          _ = (m : ℝ) * M * (b - a) := by ring
      · push_neg at hac
        have h2 := hseg ⟨k, by omega⟩ b a ⟨hbc.le, hb⟩ ⟨hac.le, hab.trans hb⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h2

lemma plInterp_osc_ge (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → ℝ)
    (hne : ∀ i : Fin m, v ⟨i.1 + 1, by omega⟩ ≠ v ⟨i.1, by omega⟩) :
    ∃ κ > 0, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      sSup (plInterp m hm v '' Icc a b) - sInf (plInterp m hm v '' Icc a b) ≥ κ * (b - a) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let sMin := Finset.inf' Finset.univ hne_fin (fun i => |v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩|)
  have hsMin_pos : 0 < sMin := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact abs_pos.mpr (sub_ne_zero.mpr (hne i))
  refine ⟨sMin / 2, by positivity, ?_⟩
  intro a b ha hab hb
  have hcont : ContinuousOn (plInterp m hm v) (Icc a b) :=
    (plInterp_continuousOn m hm v).mono (Icc_subset_Icc ha hb)
  have hcomp : IsCompact (plInterp m hm v '' Icc a b) := isCompact_Icc.image_of_continuousOn hcont
  have hbddA : BddAbove (plInterp m hm v '' Icc a b) := hcomp.bddAbove
  have hbddB : BddBelow (plInterp m hm v '' Icc a b) := hcomp.bddBelow
  have hpair : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |plInterp m hm v x - plInterp m hm v y| ≤
        sSup (plInterp m hm v '' Icc a b) - sInf (plInterp m hm v '' Icc a b) := by
    intro x hx y hy
    have hx1 := le_csSup hbddA (mem_image_of_mem _ hx)
    have hx2 := csInf_le hbddB (mem_image_of_mem _ hx)
    have hy1 := le_csSup hbddA (mem_image_of_mem _ hy)
    have hy2 := csInf_le hbddB (mem_image_of_mem _ hy)
    rw [abs_le]; constructor <;> linarith
  have hseg_diff : ∀ (i : Fin m) (x y : ℝ),
      x ∈ Icc ((i : ℝ) / m) (((i.1 + 1 : ℕ) : ℝ) / m) →
      y ∈ Icc ((i : ℝ) / m) (((i.1 + 1 : ℕ) : ℝ) / m) →
      |plInterp m hm v x - plInterp m hm v y| ≥ sMin * |x - y| := by
    intro i x y hx hy
    have hx0 : 0 ≤ x * m - i := by have := (div_le_iff₀ hmpos).mp hx.1; linarith
    have hx1 : x * m - i ≤ 1 := by
      have := (le_div_iff₀ hmpos).mp hx.2; push_cast at this; linarith
    have hy0 : 0 ≤ y * m - i := by have := (div_le_iff₀ hmpos).mp hy.1; linarith
    have hy1 : y * m - i ≤ 1 := by
      have := (le_div_iff₀ hmpos).mp hy.2; push_cast at this; linarith
    have hfx : plInterp m hm v x =
        (1 - (x * m - i)) * v ⟨i.1, by omega⟩ + (x * m - i) * v ⟨i.1 + 1, by omega⟩ := by
      have heq : x = ((i : ℝ) + (x * m - i)) / m := by field_simp; ring
      conv_lhs => rw [heq]
      simpa [smul_eq_mul] using plInterp_seg m hm v i (x * m - i) hx0 hx1
    have hfy : plInterp m hm v y =
        (1 - (y * m - i)) * v ⟨i.1, by omega⟩ + (y * m - i) * v ⟨i.1 + 1, by omega⟩ := by
      have heq : y = ((i : ℝ) + (y * m - i)) / m := by field_simp; ring
      conv_lhs => rw [heq]
      simpa [smul_eq_mul] using plInterp_seg m hm v i (y * m - i) hy0 hy1
    rw [hfx, hfy]
    have hdiff : (1 - (x * m - i)) * v ⟨i.1, by omega⟩ + (x * m - i) * v ⟨i.1 + 1, by omega⟩ -
        ((1 - (y * m - i)) * v ⟨i.1, by omega⟩ + (y * m - i) * v ⟨i.1 + 1, by omega⟩) =
        (m : ℝ) * (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) * (x - y) := by ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos hmpos]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hge : sMin ≤ |v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩| :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hge' : sMin ≤ (m : ℝ) * |v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩| :=
      hge.trans (le_mul_of_one_le_left (abs_nonneg _) hm1)
    exact mul_le_mul_of_nonneg_right hge' (abs_nonneg _)
  let ka := min (m - 1) ⌊a * (m : ℝ)⌋₊
  let kb := min (m - 1) ⌊b * (m : ℝ)⌋₊
  have ha_ge : (ka : ℝ) / m ≤ a := by
    rw [div_le_iff₀ hmpos]
    have h1 : (ka : ℝ) ≤ (⌊a * m⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    exact h1.trans (Nat.floor_le (by positivity))
  have ha_le : a ≤ ((ka + 1 : ℕ) : ℝ) / m := by
    rw [le_div_iff₀ hmpos]
    by_cases h : ⌊a * m⌋₊ ≤ m - 1
    · have hka : ka = ⌊a * m⌋₊ := min_eq_right h
      rw [hka]; push_cast; exact (Nat.lt_floor_add_one _).le
    · have hka : ka = m - 1 := min_eq_left (by omega)
      rw [hka]
      have : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
      rw [this]; nlinarith
  have hb0 : 0 ≤ b := ha.trans hab
  have hb_ge : (kb : ℝ) / m ≤ b := by
    rw [div_le_iff₀ hmpos]
    have h1 : (kb : ℝ) ≤ (⌊b * m⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    exact h1.trans (Nat.floor_le (mul_nonneg hb0 hmpos.le))
  have hb_le : b ≤ ((kb + 1 : ℕ) : ℝ) / m := by
    rw [le_div_iff₀ hmpos]
    by_cases h : ⌊b * m⌋₊ ≤ m - 1
    · have hkb : kb = ⌊b * m⌋₊ := min_eq_right h
      rw [hkb]; push_cast; exact (Nat.lt_floor_add_one _).le
    · have hkb : kb = m - 1 := min_eq_left (by omega)
      rw [hkb]
      have : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
      rw [this]; nlinarith
  have hkakb : ka ≤ kb := min_le_min (le_refl _) (Nat.floor_mono (by nlinarith))
  by_cases h1 : ka = kb
  · have h := hseg_diff ⟨ka, by omega⟩ b a
      ⟨by dsimp only; rw [h1]; exact hb_ge, by dsimp only; rw [h1]; exact hb_le⟩ ⟨ha_ge, ha_le⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    have hp := hpair b ⟨hab, le_refl b⟩ a ⟨le_refl a, hab⟩
    have hhalf : sMin / 2 * (b - a) ≤ sMin * (b - a) := by
      nlinarith [hsMin_pos, sub_nonneg.mpr hab]
    linarith
  · by_cases h2 : ka + 1 = kb
    · let c : ℝ := ((ka + 1 : ℕ) : ℝ) / m
      have hc_mem : c ∈ Icc a b := ⟨ha_le, by rwa [← h2] at hb_ge⟩
      have hleft := hseg_diff ⟨ka, by omega⟩ c a
        ⟨by apply div_le_div_of_nonneg_right _ hmpos.le; push_cast; linarith, le_refl c⟩
        ⟨ha_ge, ha_le⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hc_mem.1)] at hleft
      have hright := hseg_diff ⟨kb, by omega⟩ b c ⟨hb_ge, hb_le⟩
        ⟨by dsimp only; rw [← h2], by
          dsimp only; rw [← h2]; apply div_le_div_of_nonneg_right _ hmpos.le; push_cast; linarith⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hc_mem.2)] at hright
      have hp1 := hpair c hc_mem a ⟨le_refl a, hab⟩
      have hp2 := hpair b ⟨hab, le_refl b⟩ c hc_mem
      have hsum : sMin * (c - a) + sMin * (b - c) = 2 * (sMin / 2 * (b - a)) := by ring
      linarith
    · have hlt : ka + 2 ≤ kb := by omega
      let c1 : ℝ := ((ka + 1 : ℕ) : ℝ) / m
      let c2 : ℝ := ((ka + 2 : ℕ) : ℝ) / m
      have hc1_mem : c1 ∈ Icc a b := ⟨ha_le, by
        calc c1 ≤ (kb : ℝ) / m := by
              apply div_le_div_of_nonneg_right _ hmpos.le; exact_mod_cast (by omega : ka + 1 ≤ kb)
          _ ≤ b := hb_ge⟩
      have hc2_mem : c2 ∈ Icc a b := ⟨by
        calc a ≤ c1 := ha_le
          _ ≤ c2 := by apply div_le_div_of_nonneg_right _ hmpos.le; push_cast; linarith, by
        calc c2 ≤ (kb : ℝ) / m := by
              apply div_le_div_of_nonneg_right _ hmpos.le; exact_mod_cast hlt
          _ ≤ b := hb_ge⟩
      have hp := hpair c2 hc2_mem c1 hc1_mem
      have hgc1 : plInterp m hm v c1 = v ⟨ka + 1, by omega⟩ := plInterp_grid m hm v ⟨ka + 1, by omega⟩
      have hgc2 : plInterp m hm v c2 = v ⟨ka + 2, by omega⟩ := plInterp_grid m hm v ⟨ka + 2, by omega⟩
      rw [hgc1, hgc2] at hp
      have hge : sMin ≤ |v ⟨ka + 2, by omega⟩ - v ⟨ka + 1, by omega⟩| :=
        Finset.inf'_le _ (Finset.mem_univ (⟨ka + 1, by omega⟩ : Fin m))
      have hba1 : b - a ≤ 1 := by linarith
      have hhalf : sMin / 2 * (b - a) ≤ sMin := by nlinarith [hsMin_pos, sub_nonneg.mpr hab]
      linarith

/-! Section 3: Discrete crooked lists and continuous crooked maps -/

def crookedList : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2]
  | n + 3 =>
    crookedList (n + 2) ++
    (crookedList (n + 1)).reverse.tail.map (· + 1) ++
    (crookedList (n + 2)).tail.map (· + 1)

lemma crookedList_ne_nil (n : ℕ) : crookedList n ≠ [] := by
  cases n with
  | zero => simp [crookedList]
  | succ n =>
    cases n with
    | zero => simp [crookedList]
    | succ n =>
      cases n with
      | zero => simp [crookedList]
      | succ n =>
        simp [crookedList, crookedList_ne_nil (n + 2)]

lemma crookedList_length_pos (n : ℕ) : 0 < (crookedList n).length :=
  List.length_pos_iff.mpr (crookedList_ne_nil n)

lemma crookedList_head (n : ℕ) :
    (crookedList n)[0]'(crookedList_length_pos n) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [crookedList, List.append_assoc]
        rw [List.getElem_append_left (crookedList_length_pos (n + 2))]
        exact crookedList_head (n + 2)

lemma crookedList_length_ge_two (n : ℕ) (hn : 1 ≤ n) : 2 ≤ (crookedList n).length := by
  match n with
  | 1 => simp [crookedList]
  | 2 => simp [crookedList]
  | k + 3 =>
    have h := crookedList_length_ge_two (k + 2) (by omega)
    simp only [crookedList, List.length_append]
    omega

lemma crookedList_last (n : ℕ) :
    (crookedList n)[(crookedList n).length - 1]'(by have := crookedList_length_pos n; omega) = n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 =>
    have hlen : 2 ≤ (crookedList (k + 2)).length := crookedList_length_ge_two (k + 2) (by omega)
    have htail_pos : 0 < ((crookedList (k + 2)).tail.map (· + 1)).length := by
      simp only [List.length_map, List.length_tail]; omega
    simp only [crookedList]
    rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
    simp only [List.length_append, List.getElem_map, List.getElem_tail]
    have hidx : (crookedList (k + 2)).length + ((crookedList (k + 1)).reverse.tail.map (· + 1)).length +
        ((crookedList (k + 2)).tail.map (· + 1)).length - 1 -
        ((crookedList (k + 2)).length + ((crookedList (k + 1)).reverse.tail.map (· + 1)).length) + 1 =
        (crookedList (k + 2)).length - 1 := by
      simp only [List.length_map, List.length_tail]; omega
    simp only [hidx, crookedList_last (k + 2)]

lemma crookedList_le (n : ℕ) : ∀ x ∈ crookedList n, x ≤ n := by
  match n with
  | 0 => intro x hx; simp [crookedList] at hx; omega
  | 1 => intro x hx; simp [crookedList] at hx; omega
  | 2 => intro x hx; simp [crookedList] at hx; omega
  | k + 3 =>
    intro x hx
    simp only [crookedList, List.mem_append, List.mem_map] at hx
    rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · have := crookedList_le (k + 2) x hx; omega
    · have hy' : y ∈ crookedList (k + 1) := List.mem_reverse.mp (List.mem_of_mem_tail hy)
      have := crookedList_le (k + 1) y hy'; omega
    · have hy' : y ∈ crookedList (k + 2) := List.mem_of_mem_tail hy
      have := crookedList_le (k + 2) y hy'; omega

def IsUnitStep (L : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < L.length), L[i] + 1 = L[i + 1] ∨ L[i + 1] + 1 = L[i]

lemma isUnitStep_reverse {L : List ℕ} (h : IsUnitStep L) : IsUnitStep L.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hstep := h (L.length - 1 - (i + 1)) (by omega)
  have h1 : L.length - 1 - (i + 1) + 1 = L.length - 1 - i := by omega
  simp only [h1] at hstep
  exact hstep.symm

lemma isUnitStep_tail {L : List ℕ} (h : IsUnitStep L) : IsUnitStep L.tail := by
  intro i hi
  rw [List.length_tail] at hi
  rw [List.getElem_tail, List.getElem_tail]
  exact h (i + 1) (by omega)

lemma isUnitStep_map_succ {L : List ℕ} (h : IsUnitStep L) : IsUnitStep (L.map (· + 1)) := by
  intro i hi
  rw [List.length_map] at hi
  rw [List.getElem_map, List.getElem_map]
  rcases h i hi with h1 | h1
  · left; omega
  · right; omega

lemma isUnitStep_append {L₁ L₂ : List ℕ} (h1 : IsUnitStep L₁) (h2 : IsUnitStep L₂)
    (h1ne : 0 < L₁.length) (h2ne : 0 < L₂.length)
    (hjoin : L₁[L₁.length - 1] + 1 = L₂[0] ∨ L₂[0] + 1 = L₁[L₁.length - 1]) :
    IsUnitStep (L₁ ++ L₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1 i hlt
  · by_cases heq : i + 1 = L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hi1 : i = L₁.length - 1 := by omega
      have hi2 : i + 1 - L₁.length = 0 := by omega
      simp only [hi2]
      simp only [hi1]
      exact hjoin
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
      simpa [hidx] using h2 (i - L₁.length) (by omega)

lemma crookedList_unitStep (n : ℕ) : IsUnitStep (crookedList n) := by
  match n with
  | 0 => intro i hi; simp [crookedList] at hi
  | 1 => intro i hi; simp [crookedList] at hi; rcases hi with rfl; left; rfl
  | 2 =>
    intro i hi; simp [crookedList] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> (left; rfl)
  | k + 3 =>
    have h1 := crookedList_unitStep (k + 2)
    have h2 := crookedList_unitStep (k + 1)
    have hlen1 := crookedList_length_ge_two (k + 2) (by omega)
    have hlen2 := crookedList_length_ge_two (k + 1) (by omega)
    let P1 := crookedList (k + 2)
    have hP1_len : P1.length = (crookedList (k + 2)).length := rfl
    let P2 := (crookedList (k + 1)).reverse.tail.map (· + 1)
    let P3 := (crookedList (k + 2)).tail.map (· + 1)
    have hP2_pos : 0 < P2.length := by
      simp only [P2, List.length_map, List.length_tail, List.length_reverse]; omega
    have hP3_pos : 0 < P3.length := by
      simp only [P3, List.length_map, List.length_tail]; omega
    have hP2_step : IsUnitStep P2 := isUnitStep_map_succ (isUnitStep_tail (isUnitStep_reverse h2))
    have hP3_step : IsUnitStep P3 := isUnitStep_map_succ (isUnitStep_tail h1)
    have hP1_last : P1[P1.length - 1]'(by omega) = k + 2 := crookedList_last (k + 2)
    have hP2_head : P2[0]'hP2_pos + 1 = k + 2 ∨ k + 2 + 1 = P2[0]'hP2_pos := by
      have hs := (isUnitStep_reverse h2) 0 (by rw [List.length_reverse]; omega)
      have hrev0 : (crookedList (k + 1)).reverse[0]'(by rw [List.length_reverse]; omega) = k + 1 := by
        rw [List.getElem_reverse]; simpa using crookedList_last (k + 1)
      have hP2_0 : P2[0]'hP2_pos = (crookedList (k + 1)).reverse[1]'(by rw [List.length_reverse]; omega) + 1 := by
        simp [P2]
      simp only [Nat.zero_add] at hs
      rw [hrev0] at hs
      rw [hP2_0]
      omega
    have h12 : IsUnitStep (P1 ++ P2) :=
      isUnitStep_append h1 hP2_step (by omega) hP2_pos (by rw [hP1_last]; exact hP2_head.symm)
    have hP2_last : P2[P2.length - 1]'(by omega) = 1 := by
      simp only [P2, List.getElem_map, List.getElem_tail, List.getElem_reverse,
        List.length_map, List.length_tail, List.length_reverse]
      have hidx : (crookedList (k + 1)).length - 1 - ((crookedList (k + 1)).length - 1 - 1 + 1) = 0 := by omega
      simp [hidx, crookedList_head (k + 1)]
    have hP3_head : P3[0]'hP3_pos = 2 := by
      have hs := h1 0 (by omega)
      have h0 := crookedList_head (k + 2)
      simp only [P3, List.getElem_map, List.getElem_tail]
      omega
    have h12_last : (P1 ++ P2)[(P1 ++ P2).length - 1]'(by simp; omega) = 1 := by
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : (P1 ++ P2).length - 1 - P1.length = P2.length - 1 := by simp; omega
      simp only [hidx, hP2_last]
    exact isUnitStep_append h12 hP3_step (by simp; omega) hP3_pos (by rw [h12_last, hP3_head]; left; rfl)

lemma unitStep_ivt {L : List ℕ} (h : IsUnitStep L) {i j : ℕ} (hij : i ≤ j) (hj : j < L.length)
    {v : ℕ} (hv : (L[i] ≤ v ∧ v ≤ L[j]) ∨ (L[j] ≤ v ∧ v ≤ L[i])) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ ∃ hk : k < L.length, L[k]'hk = v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing i with
  | zero =>
    refine ⟨i, le_refl _, le_refl _, hj, ?_⟩
    simp only [Nat.add_zero] at hv
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | succ d ih =>
    by_cases hvi : L[i] = v
    · exact ⟨i, le_refl _, by omega, by omega, hvi⟩
    · have hstep := h i (by omega)
      have hv' : (L[i + 1]'(by omega) ≤ v ∧ v ≤ L[i + (d + 1)]'hj) ∨
          (L[i + (d + 1)]'hj ≤ v ∧ v ≤ L[i + 1]'(by omega)) := by
        rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hstep with hs | hs
        · left; omega
        · left; omega
        · right; omega
        · right; omega
      have hidx : i + 1 + d = i + (d + 1) := by omega
      obtain ⟨k, hk1, hk2, hkl, hkv⟩ := ih (i := i + 1) (by omega) (by omega) (by simpa [hidx] using hv')
      exact ⟨k, by omega, by omega, hkl, hkv⟩

def IsCrookedList (L : List ℕ) : Prop :=
  ∀ i j (hij : i < j) (hj : j < L.length),
    L[i] + 3 ≤ L[j] ∨ L[j] + 3 ≤ L[i] →
    ∃ k l, i < k ∧ k < l ∧ l < j ∧
      ∃ hk : k < L.length, ∃ hl : l < L.length,
        Int.natAbs ((L[k]'hk : ℤ) - L[j]) ≤ 1 ∧ Int.natAbs ((L[l]'hl : ℤ) - L[i]) ≤ 1

lemma isCrookedList_reverse {L : List ℕ} (h : IsCrookedList L) : IsCrookedList L.reverse := by
  intro i j hij hj hgap
  rw [List.length_reverse] at hj
  rw [List.getElem_reverse, List.getElem_reverse] at hgap
  let i' := L.length - 1 - j
  let j' := L.length - 1 - i
  have hi'j' : i' < j' := by omega
  have hj' : j' < L.length := by omega
  obtain ⟨k', l', hk1, hkl, hl2, hk', hl', hkj, hli⟩ := h i' j' hi'j' hj' hgap.symm
  refine ⟨L.length - 1 - l', L.length - 1 - k', by omega, by omega, by omega,
    by rw [List.length_reverse]; omega, by rw [List.length_reverse]; omega, ?_, ?_⟩
  · rw [List.getElem_reverse, List.getElem_reverse]
    have : L.length - 1 - (L.length - 1 - l') = l' := by omega
    simpa [this, i'] using hli
  · rw [List.getElem_reverse, List.getElem_reverse]
    have : L.length - 1 - (L.length - 1 - k') = k' := by omega
    simpa [this, j'] using hkj

lemma isCrookedList_map_succ {L : List ℕ} (h : IsCrookedList L) :
    IsCrookedList (L.map (· + 1)) := by
  intro i j hij hj hgap
  rw [List.length_map] at hj
  rw [List.getElem_map, List.getElem_map] at hgap
  obtain ⟨k, l, hk1, hkl, hl2, hk, hl, hkj, hli⟩ := h i j hij hj (by omega)
  refine ⟨k, l, hk1, hkl, hl2, by rw [List.length_map]; exact hk,
    by rw [List.length_map]; exact hl, ?_, ?_⟩
  · rw [List.getElem_map, List.getElem_map]
    push_cast; simpa [add_sub_add_right_eq_sub] using hkj
  · rw [List.getElem_map, List.getElem_map]
    push_cast; simpa [add_sub_add_right_eq_sub] using hli

set_option maxHeartbeats 800000 in
lemma crookedList_crooked (n : ℕ) : IsCrookedList (crookedList n) := by
  match n with
  | 0 => intro i j hij hj; simp [crookedList] at hj; omega
  | 1 =>
    intro i j hij hj hgap; simp [crookedList] at hj
    have hi : i < 2 := by omega
    interval_cases i <;> interval_cases j <;> simp [crookedList] at hij hgap
  | 2 =>
    intro i j hij hj hgap; simp [crookedList] at hj
    have hi : i < 3 := by omega
    interval_cases i <;> interval_cases j <;> simp [crookedList] at hij hgap
  | m + 3 =>
    intro i j hij hj hgap
    let L := crookedList (m + 3)
    have hL_len_eq : L.length = (crookedList (m + 3)).length := rfl
    change j < L.length at hj
    change L[i]'(by omega) + 3 ≤ L[j]'hj ∨ L[j]'hj + 3 ≤ L[i]'(by omega) at hgap
    let P1 := crookedList (m + 2)
    have hP1_len : P1.length = (crookedList (m + 2)).length := rfl
    let P2t := (crookedList (m + 1)).reverse.tail.map (· + 1)
    let P3t := (crookedList (m + 2)).tail.map (· + 1)
    have hL : L = P1 ++ P2t ++ P3t := rfl
    have hlen1 : 2 ≤ P1.length := crookedList_length_ge_two (m + 2) (by omega)
    have hlen2r : 2 ≤ (crookedList (m + 1)).length := crookedList_length_ge_two (m + 1) (by omega)
    let n1 := P1.length - 1
    have hn1_def : n1 = P1.length - 1 := rfl
    let n2 := n1 + P2t.length
    have hn2_def : n2 = n1 + P2t.length := rfl
    have hP2t_len : P2t.length = (crookedList (m + 1)).length - 1 := by
      simp [P2t]
    have hP3t_len : P3t.length = P1.length - 1 := by
      simp [P3t, P1]
    have hL_len_raw : (crookedList (m + 3)).length = P1.length + P2t.length + P3t.length := by
      simp [crookedList, P1, P2t, P3t]; omega
    have hL_len : L.length = n2 + P3t.length + 1 := by omega
    -- Helper: relate L on [0, n1] to P1
    have hL_part1 : ∀ t (ht : t ≤ n1), L[t]'(by omega) = P1[t]'(by omega) := by
      intro t ht
      simp only [L, crookedList, List.append_assoc]
      rw [List.getElem_append_left (by omega)]
    -- Helper: relate L on [n1, n2] to Q2 = (crookedList (m + 1)).reverse.map (· + 1)
    let Q2 := (crookedList (m + 1)).reverse.map (· + 1)
    have hQ2_len : Q2.length = P2t.length + 1 := by simp [Q2, P2t]; omega
    have hL_part2 : ∀ t (ht1 : n1 ≤ t) (ht2 : t ≤ n2),
        L[t]'(by omega) = Q2[t - n1]'(by omega) := by
      intro t ht1 ht2
      by_cases hteq : t = n1
      · subst hteq
        rw [hL_part1 n1 (le_refl _)]
        simp only [Nat.sub_self, Q2, List.getElem_map, List.getElem_reverse]
        have h1 : P1[n1]'(by omega) = m + 2 := crookedList_last (m + 2)
        have h2 : (crookedList (m + 1))[(crookedList (m + 1)).length - 1]'(by omega) = m + 1 :=
          crookedList_last (m + 1)
        simp [h1, h2]
      · simp only [L, crookedList]
        rw [List.getElem_append_left (by simp only [List.length_append, List.length_map, List.length_tail, List.length_reverse]; omega)]
        rw [List.getElem_append_right (by omega)]
        simp only [P2t, Q2, List.getElem_map, List.getElem_tail]
        congr 2; omega
    -- Helper: relate L on [n2, L.length - 1] to Q3 = P1.map (· + 1)
    let Q3 := P1.map (· + 1)
    have hQ3_len : Q3.length = P3t.length + 1 := by simp [Q3, P3t]; omega
    have hL_part3 : ∀ t (ht1 : n2 ≤ t) (ht2 : t < L.length),
        L[t]'ht2 = Q3[t - n2]'(by omega) := by
      intro t ht1 ht2
      by_cases hteq : t = n2
      · subst hteq
        rw [hL_part2 n2 (by omega) (le_refl _)]
        simp only [Nat.sub_self, Q2, Q3, P1, List.getElem_map, List.getElem_reverse]
        have hidx : (crookedList (m + 1)).length - 1 - (n2 - n1) = 0 := by omega
        simp [hidx, crookedList_head (m + 1), crookedList_head (m + 2)]
      · simp only [L, crookedList]
        rw [List.getElem_append_right (by simp only [List.length_append, List.length_map, List.length_tail, List.length_reverse]; omega)]
        simp only [P3t, Q3, P1, List.getElem_map, List.getElem_tail, List.length_append, List.length_map, List.length_tail, List.length_reverse]
        congr 2; omega
    have hC1 : IsCrookedList P1 := crookedList_crooked (m + 2)
    have hC2 : IsCrookedList Q2 := isCrookedList_map_succ (isCrookedList_reverse (crookedList_crooked (m + 1)))
    have hC3 : IsCrookedList Q3 := isCrookedList_map_succ (crookedList_crooked (m + 2))
    have hStepL : IsUnitStep L := crookedList_unitStep (m + 3)
    have hL_n1 : L[n1]'(by omega) = m + 2 := by rw [hL_part1 n1 (le_refl _)]; exact crookedList_last (m + 2)
    have hL_n2 : L[n2]'(by omega) = 1 := by
      rw [hL_part3 n2 (le_refl _) (by omega)]
      simp [Q3, P1, crookedList_head (m + 2)]
    -- Helper to lift crookedness from Part 1, Part 2, Part 3
    have solve1 : ∀ a b (hia : i ≤ a) (hab : a < b) (hbj : b ≤ j) (hbn1 : b ≤ n1),
        L[a]'(by omega) = L[i]'(by omega) → L[b]'(by omega) = L[j]'hj →
        ∃ k l, i < k ∧ k < l ∧ l < j ∧ ∃ hk : k < L.length, ∃ hl : l < L.length,
          Int.natAbs ((L[k]'hk : ℤ) - L[j]'hj) ≤ 1 ∧ Int.natAbs ((L[l]'hl : ℤ) - L[i]'(by omega)) ≤ 1 := by
      intro a b hia hab hbj hbn1 hae hbe
      have hgap' : P1[a]'(by omega) + 3 ≤ P1[b]'(by omega) ∨ P1[b]'(by omega) + 3 ≤ P1[a]'(by omega) := by
        rw [← hL_part1 a (by omega), ← hL_part1 b hbn1, hae, hbe]; exact hgap
      obtain ⟨k, l, hk1, hkl, hl2, hk, hl, hkj, hli⟩ := hC1 a b hab (by omega) hgap'
      refine ⟨k, l, by omega, hkl, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hL_part1 k (by omega), ← hbe, hL_part1 b hbn1]; exact hkj
      · rw [hL_part1 l (by omega), ← hae, hL_part1 a (by omega)]; exact hli
    have solve2 : ∀ a b (hia : i ≤ a) (hab : a < b) (hbj : b ≤ j) (han1 : n1 ≤ a) (hbn2 : b ≤ n2),
        L[a]'(by omega) = L[i]'(by omega) → L[b]'(by omega) = L[j]'hj →
        ∃ k l, i < k ∧ k < l ∧ l < j ∧ ∃ hk : k < L.length, ∃ hl : l < L.length,
          Int.natAbs ((L[k]'hk : ℤ) - L[j]'hj) ≤ 1 ∧ Int.natAbs ((L[l]'hl : ℤ) - L[i]'(by omega)) ≤ 1 := by
      intro a b hia hab hbj han1 hbn2 hae hbe
      have hgap' : Q2[a - n1]'(by omega) + 3 ≤ Q2[b - n1]'(by omega) ∨
          Q2[b - n1]'(by omega) + 3 ≤ Q2[a - n1]'(by omega) := by
        rw [← hL_part2 a han1 (by omega), ← hL_part2 b (by omega) hbn2, hae, hbe]; exact hgap
      obtain ⟨k, l, hk1, hkl, hl2, hk, hl, hkj, hli⟩ := hC2 (a - n1) (b - n1) (by omega) (by omega) hgap'
      refine ⟨k + n1, l + n1, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hL_part2 (k + n1) (by omega) (by omega), ← hbe, hL_part2 b (by omega) hbn2]
        simpa using hkj
      · rw [hL_part2 (l + n1) (by omega) (by omega), ← hae, hL_part2 a han1 (by omega)]
        simpa using hli
    have solve3 : ∀ a b (hia : i ≤ a) (hab : a < b) (hbj : b ≤ j) (han2 : n2 ≤ a),
        L[a]'(by omega) = L[i]'(by omega) → L[b]'(by omega) = L[j]'hj →
        ∃ k l, i < k ∧ k < l ∧ l < j ∧ ∃ hk : k < L.length, ∃ hl : l < L.length,
          Int.natAbs ((L[k]'hk : ℤ) - L[j]'hj) ≤ 1 ∧ Int.natAbs ((L[l]'hl : ℤ) - L[i]'(by omega)) ≤ 1 := by
      intro a b hia hab hbj han2 hae hbe
      have hgap' : Q3[a - n2]'(by omega) + 3 ≤ Q3[b - n2]'(by omega) ∨
          Q3[b - n2]'(by omega) + 3 ≤ Q3[a - n2]'(by omega) := by
        rw [← hL_part3 a han2 (by omega), ← hL_part3 b (by omega) (by omega), hae, hbe]; exact hgap
      obtain ⟨k, l, hk1, hkl, hl2, hk, hl, hkj, hli⟩ := hC3 (a - n2) (b - n2) (by omega) (by omega) hgap'
      refine ⟨k + n2, l + n2, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hL_part3 (k + n2) (by omega) (by omega), ← hbe, hL_part3 b (by omega) (by omega)]
        simpa using hkj
      · rw [hL_part3 (l + n2) (by omega) (by omega), ← hae, hL_part3 a han2 (by omega)]
        simpa using hli
    -- Value bounds in each part
    have hval1 : ∀ t (ht : t ≤ n1), L[t]'(by omega) ≤ m + 2 := by
      intro t ht; rw [hL_part1 t ht]
      exact crookedList_le (m + 2) _ (List.getElem_mem _)
    have hval2 : ∀ t (ht1 : n1 ≤ t) (ht2 : t ≤ n2), 1 ≤ L[t]'(by omega) ∧ L[t]'(by omega) ≤ m + 2 := by
      intro t ht1 ht2; rw [hL_part2 t ht1 ht2]
      simp only [Q2, List.getElem_map]
      have hmem : (crookedList (m + 1)).reverse[t - n1]'(by rw [List.length_reverse]; omega) ∈
          (crookedList (m + 1)).reverse := List.getElem_mem _
      have hle := crookedList_le (m + 1) _ (List.mem_reverse.mp hmem)
      omega
    have hval3 : ∀ t (ht1 : n2 ≤ t) (ht2 : t < L.length), 1 ≤ L[t]'ht2 ∧ L[t]'ht2 ≤ m + 3 := by
      intro t ht1 ht2; rw [hL_part3 t ht1 ht2]
      simp only [Q3, P1, List.getElem_map]
      have hmem : (crookedList (m + 2))[t - n2]'(by omega) ∈ crookedList (m + 2) := List.getElem_mem _
      have hle := crookedList_le (m + 2) _ hmem
      omega
    -- Case split on where i and j lie
    by_cases hj1 : j ≤ n1
    · exact solve1 i j (le_refl i) hij (le_refl j) hj1 rfl rfl
    · by_cases hi2 : n2 ≤ i
      · exact solve3 i j (le_refl i) hij (le_refl j) hi2 rfl rfl
      · by_cases hi1 : n1 ≤ i
        · by_cases hj2 : j ≤ n2
          · exact solve2 i j (le_refl i) hij (le_refl j) hi1 hj2 rfl rfl
          · -- i in Part 2, j in Part 3
            have hvi := hval2 i hi1 (by omega)
            have hvj := hval3 j (by omega) hj
            rcases hgap with hlt | hgt
            · -- L[i] < L[j], Part 3 starts at 1 ≤ L[i] < L[j]
              obtain ⟨a, ha1, ha2, _, hae⟩ := unitStep_ivt (v := L[i]'(by omega)) hStepL (by omega : n2 ≤ j) hj
                (Or.inl ⟨by rw [hL_n2]; omega, by omega⟩)
              exact solve3 a j (by omega) (by by_contra h; have heq : a = j := (by omega); subst heq; omega)
                (le_refl j) ha1 hae rfl
            · -- L[j] < L[i], Part 2 ends at 1 ≤ L[j] < L[i]
              obtain ⟨b, hb1, hb2, _, hbe⟩ := unitStep_ivt (v := L[j]'hj) hStepL (by omega : i ≤ n2) (by omega)
                (Or.inr ⟨by rw [hL_n2]; omega, by omega⟩)
              exact solve2 i b (le_refl i) (by by_contra h; have heq : i = b := (by omega); subst heq; omega)
                (by omega) hi1 hb2 rfl hbe
        · by_cases hj2 : j ≤ n2
          · -- i in Part 1, j in Part 2
            have hvi := hval1 i (by omega)
            have hvj := hval2 j (by omega) hj2
            rcases hgap with hlt | hgt
            · -- L[i] < L[j] ≤ m + 2 = L[n1]
              obtain ⟨b, hb1, hb2, _, hbe⟩ := unitStep_ivt (v := L[j]'hj) hStepL (by omega : i ≤ n1) (by omega)
                (Or.inl ⟨by omega, by rw [hL_n1]; omega⟩)
              exact solve1 i b (le_refl i) (by by_contra h; have heq : i = b := (by omega); subst heq; omega)
                (by omega) hb2 rfl hbe
            · -- L[j] < L[i] ≤ m + 2 = L[n1]
              obtain ⟨a, ha1, ha2, _, hae⟩ := unitStep_ivt (v := L[i]'(by omega)) hStepL (by omega : n1 ≤ j) hj
                (Or.inr ⟨by omega, by rw [hL_n1]; omega⟩)
              exact solve2 a j (by omega) (by by_contra h; have heq : a = j := (by omega); subst heq; omega)
                (le_refl j) ha1 hj2 hae rfl
          · -- i in Part 1, j in Part 3
            have hvi := hval1 i (by omega)
            have hvj := hval3 j (by omega) hj
            by_cases h0n : L[i]'(by omega) = 0 ∧ L[j]'hj = m + 3
            · refine ⟨n1, n2, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
              · rw [hL_n1, h0n.2]; omega
              · rw [hL_n2, h0n.1]; omega
            · rcases hgap with hlt | hgt
              · -- L[i] + 3 ≤ L[j]
                by_cases hi0 : 1 ≤ L[i]'(by omega)
                · obtain ⟨a, ha1, ha2, _, hae⟩ := unitStep_ivt (v := L[i]'(by omega)) hStepL (by omega : n2 ≤ j) hj
                    (Or.inl ⟨by rw [hL_n2]; omega, by omega⟩)
                  exact solve3 a j (by omega) (by by_contra h; have heq : a = j := (by omega); subst heq; omega)
                    (le_refl j) ha1 hae rfl
                · have hjle : L[j]'hj ≤ m + 2 := by omega
                  obtain ⟨b, hb1, hb2, _, hbe⟩ := unitStep_ivt (v := L[j]'hj) hStepL (by omega : i ≤ n1) (by omega)
                    (Or.inl ⟨by omega, by rw [hL_n1]; omega⟩)
                  exact solve1 i b (le_refl i) (by by_contra h; have heq : i = b := (by omega); subst heq; omega)
                    (by omega) hb2 rfl hbe
              · -- L[j] + 3 ≤ L[i] ≤ m + 2, and 1 ≤ L[j]
                obtain ⟨a, ha1, ha2, _, hae⟩ := unitStep_ivt (v := L[i]'(by omega)) hStepL (by omega : n1 ≤ n2) (by omega)
                  (Or.inr ⟨by rw [hL_n2]; omega, by rw [hL_n1]; omega⟩)
                obtain ⟨b, hb1, hb2, _, hbe⟩ := unitStep_ivt (v := L[j]'hj) hStepL (by omega : a ≤ n2) (by omega)
                  (Or.inr ⟨by rw [hL_n2]; omega, by rw [hae]; omega⟩)
                exact solve2 a b (by omega) (by by_contra h; have heq : a = b := (by omega); subst heq; omega)
                  (by omega) ha1 hb2 hae hbe

-- Continuous crooked map from `crookedList N` mapped into `[1/(N+2), (N+1)/(N+2)]`
noncomputable def crookedPts (N : ℕ) : Fin (crookedList N).length → ℝ :=
  fun k => (((crookedList N)[k.1]'k.2 + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)

noncomputable def crookedMap (N : ℕ) (hN : 1 ≤ N) : ℝ → ℝ :=
  plInterp ((crookedList N).length - 1) (by have := crookedList_length_ge_two N hN; omega)
    (fun k => crookedPts N ⟨k.1, by have := crookedList_length_ge_two N hN; omega⟩)

lemma crookedMap_mem_Icc (N : ℕ) (hN : 1 ≤ N) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    crookedMap N hN u ∈ Icc (1 / ((N + 2 : ℕ) : ℝ)) (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) := by
  let M := (crookedList N).length - 1
  have hM : 1 ≤ M := by have := crookedList_length_ge_two N hN; omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
  let k := min (M - 1) ⌊u * (M : ℝ)⌋₊
  have hk_ge : (k : ℝ) / M ≤ u := by
    rw [div_le_iff₀ hMpos]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hu.1 (Nat.cast_nonneg _)))
  have hk_le : u ≤ ((k + 1 : ℕ) : ℝ) / M := by
    rw [le_div_iff₀ hMpos]
    by_cases h : ⌊u * M⌋₊ ≤ M - 1
    · have hk : k = ⌊u * M⌋₊ := min_eq_right h
      rw [hk]; push_cast; exact (Nat.lt_floor_add_one _).le
    · have hk : k = M - 1 := min_eq_left (by omega)
      rw [hk]
      have : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
      rw [this]; nlinarith [hu.2]
  let lam := u * M - k
  have hlam0 : 0 ≤ lam := by have := (div_le_iff₀ hMpos).mp hk_ge; linarith
  have hlam1 : lam ≤ 1 := by have := (le_div_iff₀ hMpos).mp hk_le; push_cast at this; linarith
  have hu_eq : u = ((k : ℝ) + lam) / M := by field_simp [hMpos.ne']; ring
  have hval : crookedMap N hN u =
      (1 - lam) * crookedPts N ⟨k, by omega⟩ + lam * crookedPts N ⟨k + 1, by omega⟩ := by
    unfold crookedMap
    conv_lhs => rw [hu_eq]
    simpa [smul_eq_mul] using plInterp_seg M hM
      (fun j => crookedPts N ⟨j.1, by omega⟩) ⟨k, by omega⟩ lam hlam0 hlam1
  rw [hval]
  have hpt : ∀ j : Fin (crookedList N).length,
      1 / ((N + 2 : ℕ) : ℝ) ≤ crookedPts N j ∧
      crookedPts N j ≤ ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by
    intro j
    unfold crookedPts
    have hle := crookedList_le N _ (List.getElem_mem j.2)
    constructor
    · apply div_le_div_of_nonneg_right _ hNpos.le; exact_mod_cast (by omega : 1 ≤ (crookedList N)[j.1]'j.2 + 1)
    · apply div_le_div_of_nonneg_right _ hNpos.le; exact_mod_cast (by omega : (crookedList N)[j.1]'j.2 + 1 ≤ N + 1)
  have hp1 := hpt ⟨k, by omega⟩
  have hp2 := hpt ⟨k + 1, by omega⟩
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
lemma crookedMap_crooked (N : ℕ) (hN : 1 ≤ N) (u v : ℝ)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hgap : 5 / ((N + 2 : ℕ) : ℝ) ≤ |crookedMap N hN u - crookedMap N hN v|) :
    ∃ w₁ w₂, u < w₁ ∧ w₁ < w₂ ∧ w₂ < v ∧
      |crookedMap N hN w₁ - crookedMap N hN v| ≤ 2 / ((N + 2 : ℕ) : ℝ) ∧
      |crookedMap N hN w₂ - crookedMap N hN u| ≤ 2 / ((N + 2 : ℕ) : ℝ) := by
  let L := crookedList N
  have hLlen : L.length = (crookedList N).length := rfl
  let M := L.length - 1
  have hM : 1 ≤ M := by have := crookedList_length_ge_two N hN; omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
  -- Nearest grid point inside (u, v): i = ⌊u * M⌋₊ + 1, j = ⌈v * M⌉₊ - 1
  let ku := min (M - 1) ⌊u * (M : ℝ)⌋₊
  let kv := min (M - 1) ⌊v * (M : ℝ)⌋₊
  -- First, for any t in [0, 1] and its segment k = min (M-1) ⌊t*M⌋₊, |g(t) - pts(k)| ≤ 1/(N+2)
  -- and |g(t) - pts(k+1)| ≤ 1/(N+2)
  have hstep_pts : ∀ k (hk : k + 1 < L.length),
      |crookedPts N ⟨k, by omega⟩ - crookedPts N ⟨k + 1, hk⟩| = 1 / ((N + 2 : ℕ) : ℝ) := by
    intro k hk
    unfold crookedPts
    rw [← sub_div, abs_div, abs_of_pos hNpos]
    congr 1
    rcases crookedList_unitStep N k hk with hs | hs
    · have : (((L[k] + 1 : ℕ) : ℝ) - ((L[k + 1] + 1 : ℕ) : ℝ)) = -1 := by
        have : (L[k + 1] : ℝ) = (L[k] : ℝ) + 1 := by exact_mod_cast hs.symm
        push_cast; linarith
      rw [this, abs_neg, abs_one]
    · have : (((L[k] + 1 : ℕ) : ℝ) - ((L[k + 1] + 1 : ℕ) : ℝ)) = 1 := by
        have : (L[k] : ℝ) = (L[k + 1] : ℝ) + 1 := by exact_mod_cast hs.symm
        push_cast; linarith
      rw [this, abs_one]
  have happrox : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      let k := min (M - 1) ⌊t * (M : ℝ)⌋₊
      |crookedMap N hN t - crookedPts N ⟨k, by omega⟩| ≤ 1 / ((N + 2 : ℕ) : ℝ) ∧
      |crookedMap N hN t - crookedPts N ⟨k + 1, by omega⟩| ≤ 1 / ((N + 2 : ℕ) : ℝ) := by
    intro t ht
    dsimp only
    let k := min (M - 1) ⌊t * (M : ℝ)⌋₊
    have hk_ge : (k : ℝ) / M ≤ t := by
      rw [div_le_iff₀ hMpos]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg _)))
    have hk_le : t ≤ ((k + 1 : ℕ) : ℝ) / M := by
      rw [le_div_iff₀ hMpos]
      by_cases h : ⌊t * M⌋₊ ≤ M - 1
      · have hk : k = ⌊t * M⌋₊ := min_eq_right h
        rw [hk]; push_cast; exact (Nat.lt_floor_add_one _).le
      · have hk : k = M - 1 := min_eq_left (by omega)
        rw [hk]
        have : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
        rw [this]; nlinarith [ht.2]
    let lam := t * M - k
    have hlam0 : 0 ≤ lam := by have := (div_le_iff₀ hMpos).mp hk_ge; linarith
    have hlam1 : lam ≤ 1 := by have := (le_div_iff₀ hMpos).mp hk_le; push_cast at this; linarith
    have ht_eq : t = ((k : ℝ) + lam) / M := by field_simp [hMpos.ne']; ring
    have hval : crookedMap N hN t =
        (1 - lam) * crookedPts N ⟨k, by omega⟩ + lam * crookedPts N ⟨k + 1, by omega⟩ := by
      unfold crookedMap
      conv_lhs => rw [ht_eq]
      simpa [smul_eq_mul] using plInterp_seg M hM
        (fun j => crookedPts N ⟨j.1, by omega⟩) ⟨k, by omega⟩ lam hlam0 hlam1
    have hs := hstep_pts k (by omega)
    rw [hval]
    constructor
    · have : (1 - lam) * crookedPts N ⟨k, by omega⟩ + lam * crookedPts N ⟨k + 1, by omega⟩ -
          crookedPts N ⟨k, by omega⟩ = lam * (crookedPts N ⟨k + 1, by omega⟩ - crookedPts N ⟨k, by omega⟩) := by ring
      rw [this, abs_mul, abs_of_nonneg hlam0, abs_sub_comm, hs]
      exact mul_le_of_le_one_left (by positivity) hlam1
    · have : (1 - lam) * crookedPts N ⟨k, by omega⟩ + lam * crookedPts N ⟨k + 1, by omega⟩ -
          crookedPts N ⟨k + 1, by omega⟩ = (1 - lam) * (crookedPts N ⟨k, by omega⟩ - crookedPts N ⟨k + 1, by omega⟩) := by ring
      rw [this, abs_mul, abs_of_nonneg (by linarith), hs]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hau := happrox u ⟨hu, huv.le.trans hv⟩
  have hav := happrox v ⟨hu.trans huv.le, hv⟩
  dsimp only at hau hav
  -- So |pts(ku + 1) - pts(kv)| ≥ 3/(N+2), which also forces ku + 1 < kv
  have hpts_gap : 3 / ((N + 2 : ℕ) : ℝ) ≤ |crookedPts N ⟨ku + 1, by omega⟩ - crookedPts N ⟨kv, by omega⟩| := by
    have htri : |crookedMap N hN u - crookedMap N hN v| ≤
        |crookedMap N hN u - crookedPts N ⟨ku + 1, by omega⟩| +
        |crookedPts N ⟨ku + 1, by omega⟩ - crookedPts N ⟨kv, by omega⟩| +
        |crookedPts N ⟨kv, by omega⟩ - crookedMap N hN v| := by
      have h1 := abs_sub_le (crookedMap N hN u) (crookedPts N ⟨ku + 1, by omega⟩) (crookedMap N hN v)
      have h2 := abs_sub_le (crookedPts N ⟨ku + 1, by omega⟩) (crookedPts N ⟨kv, by omega⟩) (crookedMap N hN v)
      linarith
    rw [abs_sub_comm (crookedPts N ⟨kv, by omega⟩)] at htri
    have hau2 : |crookedMap N hN u - crookedPts N ⟨ku + 1, by omega⟩| ≤ 1 / ((N + 2 : ℕ) : ℝ) := hau.2
    have hav1 : |crookedMap N hN v - crookedPts N ⟨kv, by omega⟩| ≤ 1 / ((N + 2 : ℕ) : ℝ) := hav.1
    have hsum5 : 1 / ((N + 2 : ℕ) : ℝ) + 3 / ((N + 2 : ℕ) : ℝ) + 1 / ((N + 2 : ℕ) : ℝ) =
        5 / ((N + 2 : ℕ) : ℝ) := by ring
    linarith
  have hku_lt_kv : ku + 1 < kv := by
    by_contra hle
    push_neg at hle
    have hkukv : ku ≤ kv := min_le_min (le_refl _) (Nat.floor_mono (by nlinarith))
    rcases (by omega : ku = kv ∨ ku + 1 = kv) with h | h
    · have h1 : |crookedPts N ⟨ku + 1, by omega⟩ - crookedPts N ⟨kv, by omega⟩| =
          1 / ((N + 2 : ℕ) : ℝ) := by
        have hst := hstep_pts kv (by omega)
        rw [abs_sub_comm] at hst
        have hfin : (⟨ku + 1, by omega⟩ : Fin (crookedList N).length) = ⟨kv + 1, by omega⟩ := by
          ext; dsimp; try omega
        rw [hfin]
        exact hst
      rw [h1] at hpts_gap
      have : (3 : ℝ) ≤ 1 := (div_le_div_iff_of_pos_right hNpos).mp hpts_gap
      linarith
    · have hfin : (⟨ku + 1, by omega⟩ : Fin (crookedList N).length) = ⟨kv, by omega⟩ := by
        ext; dsimp; try omega
      rw [hfin, sub_self, abs_zero] at hpts_gap
      have : (3 : ℝ) ≤ 0 := by
        have := (div_le_iff₀ hNpos).mp hpts_gap; linarith
      linarith
  have hnat_gap : L[ku + 1]'(by omega) + 3 ≤ L[kv]'(by omega) ∨
      L[kv]'(by omega) + 3 ≤ L[ku + 1]'(by omega) := by
    unfold crookedPts at hpts_gap
    rw [← sub_div, abs_div, abs_of_pos hNpos, div_le_div_iff_of_pos_right hNpos] at hpts_gap
    have hcast : (3 : ℝ) ≤ |((L[ku + 1]'(by omega) : ℝ) - (L[kv]'(by omega) : ℝ))| := by
      push_cast at hpts_gap; simpa using hpts_gap
    rcases le_or_gt (L[ku + 1]'(by omega)) (L[kv]'(by omega)) with h | h
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub] at hcast
      have : ((L[ku + 1]'(by omega) + 3 : ℕ) : ℝ) ≤ (L[kv]'(by omega) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · right
      rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))] at hcast
      have : ((L[kv]'(by omega) + 3 : ℕ) : ℝ) ≤ (L[ku + 1]'(by omega) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  obtain ⟨k, l, hk1, hkl, hl2, hk, hl, hkj, hli⟩ :=
    crookedList_crooked N (ku + 1) kv hku_lt_kv (by omega) hnat_gap
  refine ⟨(k : ℝ) / M, (l : ℝ) / M, ?_, ?_, ?_, ?_, ?_⟩
  · -- u < k / M
    have hu_le : u ≤ ((ku + 1 : ℕ) : ℝ) / M := by
      rw [le_div_iff₀ hMpos]
      by_cases h : ⌊u * M⌋₊ ≤ M - 1
      · have hku : ku = ⌊u * M⌋₊ := min_eq_right h
        rw [hku]; push_cast; exact (Nat.lt_floor_add_one _).le
      · have hku : ku = M - 1 := min_eq_left (by omega)
        omega
    calc u ≤ ((ku + 1 : ℕ) : ℝ) / M := hu_le
      _ < (k : ℝ) / M := by
          apply div_lt_div_of_pos_right _ hMpos; exact_mod_cast hk1
  · apply div_lt_div_of_pos_right _ hMpos; exact_mod_cast hkl
  · -- l / M < v
    have hv_ge : (kv : ℝ) / M ≤ v := by
      rw [div_le_iff₀ hMpos]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg (hu.trans huv.le) (Nat.cast_nonneg _)))
    calc (l : ℝ) / M < (kv : ℝ) / M := by
          apply div_lt_div_of_pos_right _ hMpos; exact_mod_cast hl2
      _ ≤ v := hv_ge
  · -- |g(k/M) - g(v)| ≤ 2/(N+2)
    have hgk : crookedMap N hN ((k : ℝ) / M) = crookedPts N ⟨k, hk⟩ :=
      plInterp_grid M hM (fun j => crookedPts N ⟨j.1, by omega⟩) ⟨k, by omega⟩
    rw [hgk]
    have h1 : |crookedPts N ⟨k, hk⟩ - crookedPts N ⟨kv, by omega⟩| ≤ 1 / ((N + 2 : ℕ) : ℝ) := by
      unfold crookedPts
      rw [← sub_div, abs_div, abs_of_pos hNpos, div_le_div_iff_of_pos_right hNpos]
      have hle1 : (crookedList N)[k]'hk ≤ (crookedList N)[kv]'(by omega) + 1 := by omega
      have hle2 : (crookedList N)[kv]'(by omega) ≤ (crookedList N)[k]'hk + 1 := by omega
      have hr1 : ((crookedList N)[k]'hk : ℝ) ≤ ((crookedList N)[kv]'(by omega) : ℝ) + 1 := by exact_mod_cast hle1
      have hr2 : ((crookedList N)[kv]'(by omega) : ℝ) ≤ ((crookedList N)[k]'hk : ℝ) + 1 := by exact_mod_cast hle2
      push_cast; rw [abs_le]; constructor <;> linarith
    have htri := abs_sub_le (crookedPts N ⟨k, hk⟩) (crookedPts N ⟨kv, by omega⟩) (crookedMap N hN v)
    rw [abs_sub_comm (crookedPts N ⟨kv, by omega⟩)] at htri
    have hav1 : |crookedMap N hN v - crookedPts N ⟨kv, by omega⟩| ≤ 1 / ((N + 2 : ℕ) : ℝ) := hav.1
    have hsum2 : 1 / ((N + 2 : ℕ) : ℝ) + 1 / ((N + 2 : ℕ) : ℝ) = 2 / ((N + 2 : ℕ) : ℝ) := by ring
    linarith
  · -- |g(l/M) - g(u)| ≤ 2/(N+2)
    have hgl : crookedMap N hN ((l : ℝ) / M) = crookedPts N ⟨l, hl⟩ :=
      plInterp_grid M hM (fun j => crookedPts N ⟨j.1, by omega⟩) ⟨l, by omega⟩
    rw [hgl]
    have h1 : |crookedPts N ⟨l, hl⟩ - crookedPts N ⟨ku + 1, by omega⟩| ≤ 1 / ((N + 2 : ℕ) : ℝ) := by
      unfold crookedPts
      rw [← sub_div, abs_div, abs_of_pos hNpos, div_le_div_iff_of_pos_right hNpos]
      have hle1 : (crookedList N)[l]'hl ≤ (crookedList N)[ku + 1]'(by omega) + 1 := by omega
      have hle2 : (crookedList N)[ku + 1]'(by omega) ≤ (crookedList N)[l]'hl + 1 := by omega
      have hr1 : ((crookedList N)[l]'hl : ℝ) ≤ ((crookedList N)[ku + 1]'(by omega) : ℝ) + 1 := by exact_mod_cast hle1
      have hr2 : ((crookedList N)[ku + 1]'(by omega) : ℝ) ≤ ((crookedList N)[l]'hl : ℝ) + 1 := by exact_mod_cast hle2
      push_cast; rw [abs_le]; constructor <;> linarith
    have htri := abs_sub_le (crookedPts N ⟨l, hl⟩) (crookedPts N ⟨ku + 1, by omega⟩) (crookedMap N hN u)
    rw [abs_sub_comm (crookedPts N ⟨ku + 1, by omega⟩)] at htri
    have hau2 : |crookedMap N hN u - crookedPts N ⟨ku + 1, by omega⟩| ≤ 1 / ((N + 2 : ℕ) : ℝ) := hau.2
    have hsum2 : 1 / ((N + 2 : ℕ) : ℝ) + 1 / ((N + 2 : ℕ) : ℝ) = 2 / ((N + 2 : ℕ) : ℝ) := by ring
    linarith

/-! Section 4: Piecewise linear arcs and miter tubular neighborhoods -/

structure PLArc where
  m : ℕ
  hm : 1 ≤ m
  pts : Fin (m + 1) → ℝ × ℝ
  h_inj : InjOn (plInterp m hm pts) (Icc 0 1)
  h_xne : ∀ i : Fin m, (pts ⟨i.1 + 1, by omega⟩).1 ≠ (pts ⟨i.1, by omega⟩).1

namespace PLArc

noncomputable def eval (γ : PLArc) (t : ℝ) : ℝ × ℝ :=
  plInterp γ.m γ.hm γ.pts t

def segVec (γ : PLArc) (i : Fin γ.m) : ℝ × ℝ :=
  γ.pts ⟨i.1 + 1, by omega⟩ - γ.pts ⟨i.1, by omega⟩

lemma segVec_ne_zero (γ : PLArc) (i : Fin γ.m) : γ.segVec i ≠ 0 := by
  intro h
  have h1 : (γ.segVec i).1 = 0 := by rw [h]; rfl
  simp [segVec, sub_eq_zero] at h1
  exact γ.h_xne i h1

lemma segLen_pos (γ : PLArc) (i : Fin γ.m) : 0 < len (γ.segVec i) :=
  (len_pos_iff _).mpr (γ.segVec_ne_zero i)

noncomputable def unitDir (γ : PLArc) (i : Fin γ.m) : ℝ × ℝ :=
  (len (γ.segVec i))⁻¹ • γ.segVec i

noncomputable def unitNorm (γ : PLArc) (i : Fin γ.m) : ℝ × ℝ :=
  rot90 (γ.unitDir i)

lemma normSq_unitDir (γ : PLArc) (i : Fin γ.m) : normSq (γ.unitDir i) = 1 := by
  unfold unitDir
  rw [normSq_smul, inv_pow, ← len_sq]
  have hpos := γ.segLen_pos i
  field_simp [hpos.ne']

lemma len_unitDir (γ : PLArc) (i : Fin γ.m) : len (γ.unitDir i) = 1 := by
  rw [len, γ.normSq_unitDir, Real.sqrt_one]

lemma segVec_eq_len_smul (γ : PLArc) (i : Fin γ.m) :
    γ.segVec i = len (γ.segVec i) • γ.unitDir i := by
  unfold unitDir
  rw [smul_smul, mul_inv_cancel₀ (γ.segLen_pos i).ne', one_smul]

lemma dot_segVec_unitNorm (γ : PLArc) (i : Fin γ.m) : dot (γ.segVec i) (γ.unitNorm i) = 0 := by
  rw [γ.segVec_eq_len_smul, unitNorm, dot_smul_left, dot_rot90_self, mul_zero]

lemma dot_segVec_unitDir (γ : PLArc) (i : Fin γ.m) :
    dot (γ.segVec i) (γ.unitDir i) = len (γ.segVec i) := by
  conv_lhs => rw [γ.segVec_eq_len_smul]
  rw [dot_smul_left, dot_self, γ.normSq_unitDir, mul_one]

lemma one_add_dot_unitDir_pos (γ : PLArc) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < γ.m) :
    0 < 1 + dot (γ.unitDir ⟨k - 1, by omega⟩) (γ.unitDir ⟨k, hk2⟩) := by
  let e1 := γ.unitDir ⟨k - 1, by omega⟩
  let e2 := γ.unitDir ⟨k, hk2⟩
  have hcs := cauchy_schwarz e1 e2
  rw [γ.normSq_unitDir, γ.normSq_unitDir, mul_one] at hcs
  have hge : -1 ≤ dot e1 e2 := by nlinarith
  rcases eq_or_lt_of_le hge with heq | hlt
  · exfalso
    have hns : normSq (e1 + e2) = 0 := by
      have : normSq (e1 + e2) = normSq e1 + 2 * dot e1 e2 + normSq e2 := by
        unfold normSq dot; simp; ring
      rw [this, γ.normSq_unitDir, γ.normSq_unitDir, ← heq]; ring
    have he12 : e1 + e2 = 0 := by
      by_contra hne
      exact (normSq_pos_iff _).mpr hne |>.ne' hns
    have he2_eq : e2 = -e1 := eq_neg_of_add_eq_zero_right he12
    -- Backtracking contradicts injectivity of γ.eval
    let L1 := len (γ.segVec ⟨k - 1, by omega⟩)
    let L2 := len (γ.segVec ⟨k, hk2⟩)
    have hL1 : 0 < L1 := γ.segLen_pos ⟨k - 1, by omega⟩
    have hL2 : 0 < L2 := γ.segLen_pos ⟨k, hk2⟩
    let s := min L1 L2 / 2
    have hs : 0 < s := by positivity
    let lam1 := 1 - s / L1
    let lam2 := s / L2
    have hlam1_0 : 0 ≤ lam1 := by
      have : s ≤ L1 := by dsimp only [s]; linarith [min_le_left L1 L2]
      have : s / L1 ≤ 1 := (div_le_one hL1).mpr this
      dsimp only [lam1]; linarith
    have hlam1_1 : lam1 < 1 := by have : 0 < s / L1 := div_pos hs hL1; dsimp only [lam1]; linarith
    have hlam2_0 : 0 < lam2 := by positivity
    have hlam2_1 : lam2 ≤ 1 := by
      have : s ≤ L2 := by dsimp only [s]; linarith [min_le_right L1 L2]
      exact (div_le_one hL2).mpr this
    have hmpos : (0 : ℝ) < (γ.m : ℝ) := Nat.cast_pos.mpr (by omega)
    let t1 := (((k - 1 : ℕ) : ℝ) + lam1) / γ.m
    let t2 := ((k : ℝ) + lam2) / γ.m
    have ht1_mem : t1 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hmpos]
        have : ((k - 1 : ℕ) : ℝ) + 1 ≤ (γ.m : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 ≤ γ.m)
        linarith
    have ht2_mem : t2 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hmpos]
        have : (k : ℝ) + 1 ≤ (γ.m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ γ.m)
        linarith
    have heval1 : γ.eval t1 = γ.pts ⟨k, by omega⟩ - s • e1 := by
      unfold eval
      rw [plInterp_seg γ.m γ.hm γ.pts ⟨k - 1, by omega⟩ lam1 hlam1_0 hlam1_1.le]
      have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (γ.m + 1)) = ⟨k, by omega⟩ := by ext; dsimp; try omega
      rw [hidx]
      have hseg : γ.pts ⟨k - 1, by omega⟩ = γ.pts ⟨k, by omega⟩ - L1 • e1 := by
        have h1 : γ.pts ⟨k - 1 + 1, by omega⟩ - γ.pts ⟨k - 1, by omega⟩ = L1 • e1 :=
          γ.segVec_eq_len_smul ⟨k - 1, by omega⟩
        rw [hidx] at h1
        ext
        · have := congr_arg Prod.fst h1; simp only [Prod.fst_sub] at this ⊢; linarith
        · have := congr_arg Prod.snd h1; simp only [Prod.snd_sub] at this ⊢; linarith
      rw [hseg]
      ext <;> simp [lam1] <;> field_simp [hL1.ne'] <;> ring
    have heval2 : γ.eval t2 = γ.pts ⟨k, by omega⟩ - s • e1 := by
      unfold eval
      rw [plInterp_seg γ.m γ.hm γ.pts ⟨k, hk2⟩ lam2 hlam2_0.le hlam2_1]
      have hseg : γ.pts ⟨k + 1, by omega⟩ = γ.pts ⟨k, by omega⟩ - L2 • e1 := by
        have h1 : γ.pts ⟨k + 1, by omega⟩ - γ.pts ⟨k, by omega⟩ = L2 • γ.unitDir ⟨k, hk2⟩ :=
          γ.segVec_eq_len_smul ⟨k, hk2⟩
        rw [show γ.unitDir ⟨k, hk2⟩ = -e1 from he2_eq] at h1
        ext
        · have := congr_arg Prod.fst h1
          simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_neg, smul_eq_mul, mul_neg] at this ⊢
          linarith
        · have := congr_arg Prod.snd h1
          simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_neg, smul_eq_mul, mul_neg] at this ⊢
          linarith
      rw [hseg]
      ext <;> simp [lam2] <;> field_simp [hL2.ne'] <;> ring
    have ht12 : t1 = t2 := γ.h_inj ht1_mem ht2_mem (heval1.trans heval2.symm)
    have hnum : ((k - 1 : ℕ) : ℝ) + lam1 = (k : ℝ) + lam2 := by
      have := congr_arg (· * (γ.m : ℝ)) ht12
      simp only [t1, t2, div_mul_cancel₀ _ hmpos.ne'] at this
      exact this
    have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
    linarith
  · linarith

noncomputable def miterVec (γ : PLArc) (k : Fin (γ.m + 1)) : ℝ × ℝ :=
  if h0 : k.1 = 0 then
    γ.unitNorm ⟨0, by have := γ.hm; omega⟩
  else if hm : k.1 = γ.m then
    γ.unitNorm ⟨γ.m - 1, by have := γ.hm; omega⟩
  else
    (1 + dot (γ.unitDir ⟨k.1 - 1, by omega⟩) (γ.unitDir ⟨k.1, by omega⟩))⁻¹ •
      (γ.unitNorm ⟨k.1 - 1, by omega⟩ + γ.unitNorm ⟨k.1, by omega⟩)

lemma dot_miterVec_unitNorm_left (γ : PLArc) (i : Fin γ.m) :
    dot (γ.miterVec ⟨i.1, by omega⟩) (γ.unitNorm i) = 1 := by
  unfold miterVec
  by_cases h0 : i.1 = 0
  · have hi : i = ⟨0, by have := γ.hm; omega⟩ := by ext; exact h0
    simp only [h0, dite_true, hi, unitNorm, dot_self, normSq_rot90, γ.normSq_unitDir]
  · have hm : i.1 ≠ γ.m := by omega
    simp only [h0, hm, dite_false, dot_smul_left, dot_add_left, dot_self, unitNorm,
      normSq_rot90, dot_rot90_rot90]
    have hpos := γ.one_add_dot_unitDir_pos i.1 (by omega) i.2
    rw [γ.normSq_unitDir]
    field_simp [hpos.ne']
    ring

lemma dot_miterVec_unitNorm_right (γ : PLArc) (i : Fin γ.m) :
    dot (γ.miterVec ⟨i.1 + 1, by omega⟩) (γ.unitNorm i) = 1 := by
  unfold miterVec
  have h0 : i.1 + 1 ≠ 0 := by omega
  by_cases hm : i.1 + 1 = γ.m
  · have hm0 : γ.m ≠ 0 := by omega
    simp only [hm, hm0, dite_false, dite_true]
    have hi : i = ⟨γ.m - 1, by have := γ.hm; omega⟩ := by ext; dsimp; try omega
    rw [hi]
    simp only [unitNorm, dot_self, normSq_rot90, γ.normSq_unitDir]
  · have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin γ.m) = i := by ext; dsimp; try omega
    simp only [h0, hm, dite_false, hi, dot_smul_left, dot_add_left, unitNorm,
      dot_rot90_rot90, dot_self, normSq_rot90, γ.normSq_unitDir]
    rw [dot_comm (γ.unitDir ⟨i.1 + 1, by omega⟩) (γ.unitDir i)]
    have hpos := γ.one_add_dot_unitDir_pos (i.1 + 1) (by omega) (by omega)
    simp only [hi] at hpos
    exact inv_mul_cancel₀ hpos.ne'

lemma dot_miterVec_bisector (γ : PLArc) (i : ℕ) (hi : i + 1 < γ.m) :
    dot (γ.miterVec ⟨i + 1, by omega⟩)
      (γ.unitDir ⟨i, by omega⟩ + γ.unitDir ⟨i + 1, hi⟩) = 0 := by
  unfold miterVec
  have h0 : i + 1 ≠ 0 := by omega
  have hm : i + 1 ≠ γ.m := by omega
  simp only [h0, hm, dite_false, dot_smul_left, dot_add_left, dot_add_right, unitNorm]
  have hi' : (⟨i + 1 - 1, by omega⟩ : Fin γ.m) = ⟨i, by omega⟩ := by ext; dsimp; try omega
  simp only [hi', dot_self_rot90, zero_add, add_zero]
  have hskew := dot_rot90_skew (γ.unitDir ⟨i, by omega⟩) (γ.unitDir ⟨i + 1, hi⟩)
  rw [dot_comm (rot90 _), dot_comm (rot90 _), ← mul_add, hskew, mul_zero]

noncomputable def miterField (γ : PLArc) (t : ℝ) : ℝ × ℝ :=
  plInterp γ.m γ.hm γ.miterVec t

noncomputable def tubeMap (γ : PLArc) (p : ℝ × ℝ) : ℝ × ℝ :=
  γ.eval p.1 + p.2 • γ.miterField p.1

lemma tubeMap_seg (γ : PLArc) (i : Fin γ.m) (lam s : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    γ.tubeMap (((i : ℝ) + lam) / γ.m, s) =
      (1 - lam) • (γ.pts ⟨i.1, by omega⟩ + s • γ.miterVec ⟨i.1, by omega⟩) +
      lam • (γ.pts ⟨i.1 + 1, by omega⟩ + s • γ.miterVec ⟨i.1 + 1, by omega⟩) := by
  unfold tubeMap eval miterField
  rw [plInterp_seg γ.m γ.hm γ.pts i lam h0 h1,
    plInterp_seg γ.m γ.hm γ.miterVec i lam h0 h1]
  ext <;> simp <;> ring

lemma tubeMap_continuousOn (γ : PLArc) (r : ℝ) :
    ContinuousOn γ.tubeMap (Icc 0 1 ×ˢ Icc (-r) r) := by
  unfold tubeMap eval miterField
  have h1 : ContinuousOn (fun p : ℝ × ℝ => plInterp γ.m γ.hm γ.pts p.1) (Icc 0 1 ×ˢ Icc (-r) r) :=
    (plInterp_continuousOn γ.m γ.hm γ.pts).comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => plInterp γ.m γ.hm γ.miterVec p.1) (Icc 0 1 ×ˢ Icc (-r) r) :=
    (plInterp_continuousOn γ.m γ.hm γ.miterVec).comp continuous_fst.continuousOn (fun _ hx => hx.1)
  exact h1.add (continuous_snd.continuousOn.smul h2)

lemma dot_tubeMap_unitNorm (γ : PLArc) (i : Fin γ.m) (lam s : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    dot (γ.tubeMap (((i : ℝ) + lam) / γ.m, s) - γ.pts ⟨i.1, by omega⟩) (γ.unitNorm i) = s := by
  rw [γ.tubeMap_seg i lam s h0 h1]
  have hdiff : (1 - lam) • (γ.pts ⟨i.1, by omega⟩ + s • γ.miterVec ⟨i.1, by omega⟩) +
      lam • (γ.pts ⟨i.1 + 1, by omega⟩ + s • γ.miterVec ⟨i.1 + 1, by omega⟩) -
      γ.pts ⟨i.1, by omega⟩ =
      lam • γ.segVec i + (1 - lam) • (s • γ.miterVec ⟨i.1, by omega⟩) +
      lam • (s • γ.miterVec ⟨i.1 + 1, by omega⟩) := by
    ext <;> simp [segVec] <;> ring
  rw [hdiff, dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left,
    dot_smul_left, dot_smul_left, γ.dot_segVec_unitNorm, γ.dot_miterVec_unitNorm_left,
    γ.dot_miterVec_unitNorm_right]
  ring

noncomputable def maxMiterLen (γ : PLArc) : ℝ :=
  1 + ∑ k : Fin (γ.m + 1), len (γ.miterVec k)

lemma maxMiterLen_pos (γ : PLArc) : 0 < γ.maxMiterLen := by
  unfold maxMiterLen
  have : 0 ≤ ∑ k : Fin (γ.m + 1), len (γ.miterVec k) := Finset.sum_nonneg (fun _ _ => len_nonneg _)
  linarith

lemma len_miterVec_le (γ : PLArc) (k : Fin (γ.m + 1)) : len (γ.miterVec k) ≤ γ.maxMiterLen := by
  unfold maxMiterLen
  have := Finset.single_le_sum (fun j _ => len_nonneg (γ.miterVec j)) (Finset.mem_univ k)
  linarith

lemma len_miterField_le (γ : PLArc) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    len (γ.miterField t) ≤ γ.maxMiterLen := by
  have hm := γ.hm
  have hmpos : (0 : ℝ) < (γ.m : ℝ) := Nat.cast_pos.mpr (by omega)
  let k := min (γ.m - 1) ⌊t * (γ.m : ℝ)⌋₊
  have hk_ge : (k : ℝ) / γ.m ≤ t := by
    rw [div_le_iff₀ hmpos]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg _)))
  have hk_le : t ≤ ((k + 1 : ℕ) : ℝ) / γ.m := by
    rw [le_div_iff₀ hmpos]
    by_cases h : ⌊t * γ.m⌋₊ ≤ γ.m - 1
    · have hk : k = ⌊t * γ.m⌋₊ := min_eq_right h
      rw [hk]; push_cast; exact (Nat.lt_floor_add_one _).le
    · have hk : k = γ.m - 1 := min_eq_left (by omega)
      rw [hk]
      have : ((γ.m - 1 + 1 : ℕ) : ℝ) = (γ.m : ℝ) := by exact_mod_cast (by omega : γ.m - 1 + 1 = γ.m)
      rw [this]; nlinarith [ht.2]
  let lam := t * γ.m - k
  have hlam0 : 0 ≤ lam := by have := (div_le_iff₀ hmpos).mp hk_ge; linarith
  have hlam1 : lam ≤ 1 := by have := (le_div_iff₀ hmpos).mp hk_le; push_cast at this; linarith
  have ht_eq : t = ((k : ℝ) + lam) / γ.m := by field_simp [hmpos.ne']; ring
  unfold miterField
  rw [ht_eq, plInterp_seg γ.m γ.hm γ.miterVec ⟨k, by omega⟩ lam hlam0 hlam1]
  calc len ((1 - lam) • γ.miterVec ⟨k, by omega⟩ + lam • γ.miterVec ⟨k + 1, by omega⟩)
      ≤ len ((1 - lam) • γ.miterVec ⟨k, by omega⟩) + len (lam • γ.miterVec ⟨k + 1, by omega⟩) :=
        len_add_le _ _
    _ = |1 - lam| * len (γ.miterVec ⟨k, by omega⟩) + |lam| * len (γ.miterVec ⟨k + 1, by omega⟩) := by
        rw [len_smul, len_smul]
    _ = (1 - lam) * len (γ.miterVec ⟨k, by omega⟩) + lam * len (γ.miterVec ⟨k + 1, by omega⟩) := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
    _ ≤ (1 - lam) * γ.maxMiterLen + lam * γ.maxMiterLen := by
        nlinarith [γ.len_miterVec_le ⟨k, by omega⟩, γ.len_miterVec_le ⟨k + 1, by omega⟩]
    _ = γ.maxMiterLen := by ring

lemma dist_tubeMap_eval (γ : PLArc) (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ.tubeMap (t, s)) (γ.eval t) ≤ |s| * γ.maxMiterLen := by
  calc dist (γ.tubeMap (t, s)) (γ.eval t)
      ≤ len (γ.tubeMap (t, s) - γ.eval t) := dist_le_len_sub _ _
    _ = len (s • γ.miterField t) := by unfold tubeMap; simp
    _ = |s| * len (γ.miterField t) := len_smul _ _
    _ ≤ |s| * γ.maxMiterLen := mul_le_mul_of_nonneg_left (γ.len_miterField_le t ht) (abs_nonneg _)

-- Explicit algebraic inverse on segment i, and existence of a valid tube radius r
set_option maxHeartbeats 4000000 in
lemma exists_tube_radius (γ : PLArc) (δMax : ℝ) (hδ : 0 < δMax) :
    ∃ r > 0,
      InjOn γ.tubeMap (Icc 0 1 ×ˢ Icc (-r) r) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-r) r, dist (γ.tubeMap (t, s)) (γ.eval t) ≤ δMax) ∧
      (∀ (i : Fin γ.m) (s : ℝ), |s| ≤ r →
        len (γ.segVec i) / 2 ≤ len (γ.segVec i) + s * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)) ∧
      (∀ (i : ℕ) (hi : i + 1 < γ.m) (s : ℝ), |s| ≤ r →
        let w := γ.unitDir ⟨i, by omega⟩ + γ.unitDir ⟨i + 1, hi⟩
        dot (γ.segVec ⟨i, by omega⟩) w / 2 ≤ dot (γ.segVec ⟨i, by omega⟩) w - s * dot (γ.miterVec ⟨i, by omega⟩) w ∧
        dot (γ.segVec ⟨i + 1, hi⟩) w / 2 ≤ dot (γ.segVec ⟨i + 1, hi⟩) w + s * dot (γ.miterVec ⟨i + 2, by omega⟩) w) ∧
      (∀ (δt : ℝ), 0 < δt → δt < 1 / 2 →
        ∃ ρ > 0, ∀ t ∈ Icc δt (1 - δt), ∀ s ∈ Icc (-(r / 2)) (r / 2),
          Metric.closedBall (γ.tubeMap (t, s)) ρ ⊆ γ.tubeMap '' (Icc 0 1 ×ˢ Icc (-r) r)) := by
  have hm := γ.hm
  have hmpos : (0 : ℝ) < (γ.m : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Non-adjacent segment separation
  have hnonadj : ∃ dSep > 0, ∀ (i j : Fin γ.m), i.1 + 2 ≤ j.1 →
      ∀ t1 ∈ Icc ((i : ℝ) / γ.m) (((i.1 + 1 : ℕ) : ℝ) / γ.m),
      ∀ t2 ∈ Icc ((j : ℝ) / γ.m) (((j.1 + 1 : ℕ) : ℝ) / γ.m),
        dSep ≤ dist (γ.eval t1) (γ.eval t2) := by
    have hpair : ∀ p : Fin γ.m × Fin γ.m, ∃ d > 0, p.1.1 + 2 ≤ p.2.1 →
        ∀ t1 ∈ Icc ((p.1 : ℝ) / γ.m) (((p.1.1 + 1 : ℕ) : ℝ) / γ.m),
        ∀ t2 ∈ Icc ((p.2 : ℝ) / γ.m) (((p.2.1 + 1 : ℕ) : ℝ) / γ.m),
          d ≤ dist (γ.eval t1) (γ.eval t2) := by
      rintro ⟨i, j⟩
      by_cases hij : i.1 + 2 ≤ j.1
      · let S1 := Icc ((i : ℝ) / γ.m) (((i.1 + 1 : ℕ) : ℝ) / γ.m)
        let S2 := Icc ((j : ℝ) / γ.m) (((j.1 + 1 : ℕ) : ℝ) / γ.m)
        have hcomp : IsCompact (S1 ×ˢ S2) := isCompact_Icc.prod isCompact_Icc
        have hne : (S1 ×ˢ S2).Nonempty :=
          ⟨((i : ℝ) / γ.m, (j : ℝ) / γ.m),
            ⟨le_refl _, by apply div_le_div_of_nonneg_right _ hmpos.le; push_cast; linarith⟩,
            ⟨le_refl _, by apply div_le_div_of_nonneg_right _ hmpos.le; push_cast; linarith⟩⟩
        have hS1_sub : S1 ⊆ Icc 0 1 := by
          intro t ht; exact ⟨le_trans (by positivity) ht.1, ht.2.trans (by
            rw [div_le_one hmpos]; exact_mod_cast i.2)⟩
        have hS2_sub : S2 ⊆ Icc 0 1 := by
          intro t ht; exact ⟨le_trans (by positivity) ht.1, ht.2.trans (by
            rw [div_le_one hmpos]; exact_mod_cast j.2)⟩
        have hcont : ContinuousOn (fun q : ℝ × ℝ => dist (γ.eval q.1) (γ.eval q.2)) (S1 ×ˢ S2) :=
          continuous_dist.comp_continuousOn
            (((plInterp_continuousOn γ.m γ.hm γ.pts).comp continuous_fst.continuousOn
              (fun _ hq => hS1_sub hq.1)).prodMk
             ((plInterp_continuousOn γ.m γ.hm γ.pts).comp continuous_snd.continuousOn
              (fun _ hq => hS2_sub hq.2)))
        obtain ⟨⟨t1, t2⟩, ⟨ht1, ht2⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont
        have hd_pos : 0 < dist (γ.eval t1) (γ.eval t2) := by
          rw [dist_pos]
          intro heq
          have ht12 := γ.h_inj (hS1_sub ht1) (hS2_sub ht2) heq
          have : ((i.1 + 1 : ℕ) : ℝ) / γ.m < (j : ℝ) / γ.m := by
            apply div_lt_div_of_pos_right _ hmpos; exact_mod_cast (by omega : i.1 + 1 < j.1)
          linarith [ht1.2, ht2.1]
        exact ⟨dist (γ.eval t1) (γ.eval t2), hd_pos, fun _ u1 hu1 u2 hu2 => isMinOn_iff.mp hmin (u1, u2) ⟨hu1, hu2⟩⟩
      · exact ⟨1, one_pos, fun h => absurd h hij⟩
    choose dFun hdPos hdProp using hpair
    have hne : (Finset.univ : Finset (Fin γ.m × Fin γ.m)).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
    refine ⟨Finset.inf' Finset.univ hne dFun, ?_, ?_⟩
    · change 0 < _; rw [Finset.lt_inf'_iff]; intro p _; exact hdPos p
    · intro i j hij t1 ht1 t2 ht2
      exact (Finset.inf'_le dFun (Finset.mem_univ (i, j))).trans (hdProp (i, j) hij t1 ht1 t2 ht2)
  obtain ⟨dSep, hdSep_pos, hdSep⟩ := hnonadj
  -- Collect finitely many positive bounds for r
  have h1 : ∃ r1 > 0, ∀ (i : Fin γ.m) (s : ℝ), |s| ≤ r1 →
      len (γ.segVec i) / 2 ≤ len (γ.segVec i) +
        s * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) := by
    have hne : (Finset.univ : Finset (Fin γ.m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let f : Fin γ.m → ℝ := fun i =>
      len (γ.segVec i) / (2 * (1 + |dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)|))
    refine ⟨Finset.inf' Finset.univ hne f, ?_, ?_⟩
    · change 0 < _; rw [Finset.lt_inf'_iff]; intro i _; have := γ.segLen_pos i; positivity
    · intro i s hs
      have hle : |s| ≤ f i := hs.trans (Finset.inf'_le f (Finset.mem_univ i))
      have hdpos : 0 < 1 + |dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)| := by
        positivity
      have hmul : |s| * (2 * (1 + |dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)|)) ≤
          len (γ.segVec i) := (le_div_iff₀ (by positivity)).mp hle
      have habs : |s * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)| ≤
          len (γ.segVec i) / 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg s]
      linarith [(abs_le.mp habs).1]
  have h2 : ∃ r2 > 0, ∀ (i : ℕ) (hi : i + 1 < γ.m) (s : ℝ), |s| ≤ r2 →
      let w := γ.unitDir ⟨i, by omega⟩ + γ.unitDir ⟨i + 1, hi⟩
      dot (γ.segVec ⟨i, by omega⟩) w / 2 ≤ dot (γ.segVec ⟨i, by omega⟩) w - s * dot (γ.miterVec ⟨i, by omega⟩) w ∧
      dot (γ.segVec ⟨i + 1, hi⟩) w / 2 ≤ dot (γ.segVec ⟨i + 1, hi⟩) w + s * dot (γ.miterVec ⟨i + 2, by omega⟩) w := by
    have hpos_pair : ∀ i : Fin γ.m, ∃ c > 0, ∀ (hi : i.1 + 1 < γ.m) (s : ℝ), |s| ≤ c →
        let w := γ.unitDir i + γ.unitDir ⟨i.1 + 1, hi⟩
        dot (γ.segVec i) w / 2 ≤ dot (γ.segVec i) w - s * dot (γ.miterVec ⟨i.1, by omega⟩) w ∧
        dot (γ.segVec ⟨i.1 + 1, hi⟩) w / 2 ≤ dot (γ.segVec ⟨i.1 + 1, hi⟩) w + s * dot (γ.miterVec ⟨i.1 + 2, by omega⟩) w := by
      intro i
      by_cases hi : i.1 + 1 < γ.m
      · let w := γ.unitDir i + γ.unitDir ⟨i.1 + 1, hi⟩
        have hdot1 : 0 < dot (γ.segVec i) w := by
          rw [γ.segVec_eq_len_smul i, dot_smul_left, dot_add_right, dot_self, γ.normSq_unitDir]
          have h1 := γ.segLen_pos i
          have h2 := γ.one_add_dot_unitDir_pos (i.1 + 1) (by omega) hi
          have hi' : (⟨i.1 + 1 - 1, by omega⟩ : Fin γ.m) = i := by ext; dsimp; try omega
          rw [hi'] at h2
          exact mul_pos h1 h2
        have hdot2 : 0 < dot (γ.segVec ⟨i.1 + 1, hi⟩) w := by
          rw [γ.segVec_eq_len_smul ⟨i.1 + 1, hi⟩, dot_smul_left, dot_add_right, dot_self,
            γ.normSq_unitDir, dot_comm (γ.unitDir ⟨i.1 + 1, hi⟩)]
          have h1 := γ.segLen_pos ⟨i.1 + 1, hi⟩
          have h2 := γ.one_add_dot_unitDir_pos (i.1 + 1) (by omega) hi
          have hi' : (⟨i.1 + 1 - 1, by omega⟩ : Fin γ.m) = i := by ext; dsimp; try omega
          rw [hi'] at h2
          have : dot (γ.unitDir i) (γ.unitDir ⟨i.1 + 1, hi⟩) + 1 =
              1 + dot (γ.unitDir i) (γ.unitDir ⟨i.1 + 1, hi⟩) := by ring
          rw [this]
          exact mul_pos h1 h2
        let c := min (dot (γ.segVec i) w / (2 * (1 + |dot (γ.miterVec ⟨i.1, by omega⟩) w|)))
          (dot (γ.segVec ⟨i.1 + 1, hi⟩) w / (2 * (1 + |dot (γ.miterVec ⟨i.1 + 2, by omega⟩) w|)))
        refine ⟨c, by positivity, fun _ s hs => ?_⟩
        have hle1 : |s| ≤ dot (γ.segVec i) w / (2 * (1 + |dot (γ.miterVec ⟨i.1, by omega⟩) w|)) :=
          hs.trans (min_le_left _ _)
        have hle2 : |s| ≤ dot (γ.segVec ⟨i.1 + 1, hi⟩) w / (2 * (1 + |dot (γ.miterVec ⟨i.1 + 2, by omega⟩) w|)) :=
          hs.trans (min_le_right _ _)
        have hm1 : |s| * (2 * (1 + |dot (γ.miterVec ⟨i.1, by omega⟩) w|)) ≤ dot (γ.segVec i) w :=
          (le_div_iff₀ (by positivity)).mp hle1
        have hm2 : |s| * (2 * (1 + |dot (γ.miterVec ⟨i.1 + 2, by omega⟩) w|)) ≤ dot (γ.segVec ⟨i.1 + 1, hi⟩) w :=
          (le_div_iff₀ (by positivity)).mp hle2
        have ha1 : |s * dot (γ.miterVec ⟨i.1, by omega⟩) w| ≤ dot (γ.segVec i) w / 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg s]
        have ha2 : |s * dot (γ.miterVec ⟨i.1 + 2, by omega⟩) w| ≤ dot (γ.segVec ⟨i.1 + 1, hi⟩) w / 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg s]
        exact ⟨by linarith [(abs_le.mp ha1).2], by linarith [(abs_le.mp ha2).1]⟩
      · exact ⟨1, one_pos, fun h => absurd h hi⟩
    choose cFun hcPos hcProp using hpos_pair
    have hne : (Finset.univ : Finset (Fin γ.m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine ⟨Finset.inf' Finset.univ hne cFun, ?_, ?_⟩
    · change 0 < _; rw [Finset.lt_inf'_iff]; intro i _; exact hcPos i
    · intro i hi s hs
      exact hcProp ⟨i, by omega⟩ hi s (hs.trans (Finset.inf'_le cFun (Finset.mem_univ ⟨i, by omega⟩)))
  obtain ⟨r1, hr1_pos, hr1⟩ := h1
  obtain ⟨r2, hr2_pos, hr2⟩ := h2
  let r := min (min r1 r2) (min (δMax / γ.maxMiterLen) (dSep / (4 * γ.maxMiterLen)))
  have hr_pos : 0 < r := by
    have := γ.maxMiterLen_pos; positivity
  have hr_le_r1 : r ≤ r1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_r2 : r ≤ r2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_δ : r ≤ δMax / γ.maxMiterLen := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_sep : r ≤ dSep / (4 * γ.maxMiterLen) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr_pos, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity on Icc 0 1 ×ˢ Icc (-r) r
    intro ⟨t1, s1⟩ ⟨ht1, hs1⟩ ⟨t2, s2⟩ ⟨ht2, hs2⟩ heq
    have hs1_abs : |s1| ≤ r := abs_le.mpr hs1
    have hs2_abs : |s2| ≤ r := abs_le.mpr hs2
    -- Decompose t1, t2 into segment index + local coordinate
    have hdecomp : ∀ t ∈ Icc (0 : ℝ) 1, ∃ (i : Fin γ.m) (lam : ℝ),
        0 ≤ lam ∧ lam ≤ 1 ∧ t = ((i : ℝ) + lam) / γ.m := by
      intro t ht
      let k := min (γ.m - 1) ⌊t * (γ.m : ℝ)⌋₊
      have hk_ge : (k : ℝ) / γ.m ≤ t := by
        rw [div_le_iff₀ hmpos]
        exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg _)))
      have hk_le : t ≤ ((k + 1 : ℕ) : ℝ) / γ.m := by
        rw [le_div_iff₀ hmpos]
        by_cases h : ⌊t * γ.m⌋₊ ≤ γ.m - 1
        · have hk : k = ⌊t * γ.m⌋₊ := min_eq_right h
          rw [hk]; push_cast; exact (Nat.lt_floor_add_one _).le
        · have hk : k = γ.m - 1 := min_eq_left (by omega)
          rw [hk]
          have : ((γ.m - 1 + 1 : ℕ) : ℝ) = (γ.m : ℝ) := by exact_mod_cast (by omega : γ.m - 1 + 1 = γ.m)
          rw [this]; nlinarith [ht.2]
      refine ⟨⟨k, by omega⟩, t * γ.m - k, ?_, ?_, by field_simp [hmpos.ne']; ring⟩
      · have := (div_le_iff₀ hmpos).mp hk_ge; linarith
      · have := (le_div_iff₀ hmpos).mp hk_le; push_cast at this; linarith
    obtain ⟨i1, lam1, h10, h11, ht1_eq⟩ := hdecomp t1 ht1
    obtain ⟨i2, lam2, h20, h21, ht2_eq⟩ := hdecomp t2 ht2
    -- Helper: same segment case
    have hsame : ∀ (i : Fin γ.m) (l1 l2 a1 a2 : ℝ),
        0 ≤ l1 → l1 ≤ 1 → 0 ≤ l2 → l2 ≤ 1 → |a1| ≤ r → |a2| ≤ r →
        γ.tubeMap (((i : ℝ) + l1) / γ.m, a1) = γ.tubeMap (((i : ℝ) + l2) / γ.m, a2) →
        l1 = l2 ∧ a1 = a2 := by
      intro i l1 l2 a1 a2 hl10 hl11 hl20 hl21 ha1 ha2 heq'
      have hs_eq : a1 = a2 := by
        have d1 := γ.dot_tubeMap_unitNorm i l1 a1 hl10 hl11
        have d2 := γ.dot_tubeMap_unitNorm i l2 a2 hl20 hl21
        rw [heq'] at d1; linarith
      subst hs_eq
      have hseg1 := γ.tubeMap_seg i l1 a1 hl10 hl11
      have hseg2 := γ.tubeMap_seg i l2 a1 hl20 hl21
      rw [hseg1, hseg2] at heq'
      have hdiff : (l1 - l2) • (γ.segVec i + a1 • (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩)) = 0 := by
        have h1 := congr_arg Prod.fst heq'
        have h2 := congr_arg Prod.snd heq'
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, segVec, Prod.fst_zero] at h1 ⊢
          linear_combination h1
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, segVec, Prod.snd_zero] at h2 ⊢
          linear_combination h2
      have hdot := congr_arg (fun v => dot v (γ.unitDir i)) hdiff
      simp only [dot_smul_left, dot_add_left, γ.dot_segVec_unitDir] at hdot
      have hdot' : (l1 - l2) * (len (γ.segVec i) +
          a1 * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)) = 0 := by
        have hz : dot 0 (γ.unitDir i) = 0 := by unfold dot; simp
        rwa [hz] at hdot
      have hpos : 0 < len (γ.segVec i) +
          a1 * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) := by
        have := hr1 i a1 (ha1.trans hr_le_r1)
        linarith [γ.segLen_pos i]
      have hl_eq : l1 - l2 = 0 := (mul_eq_zero.mp hdot').resolve_right hpos.ne'
      exact ⟨sub_eq_zero.mp hl_eq, rfl⟩
    -- Helper: adjacent segment case i2 = i1 + 1
    have hadj : ∀ (i : ℕ) (hi : i + 1 < γ.m) (l1 l2 a1 a2 : ℝ),
        0 ≤ l1 → l1 ≤ 1 → 0 ≤ l2 → l2 ≤ 1 → |a1| ≤ r → |a2| ≤ r →
        γ.tubeMap (((i : ℝ) + l1) / γ.m, a1) = γ.tubeMap ((((i + 1 : ℕ) : ℝ) + l2) / γ.m, a2) →
        l1 = 1 ∧ l2 = 0 ∧ a1 = a2 := by
      intro i hi l1 l2 a1 a2 hl10 hl11 hl20 hl21 ha1 ha2 heq'
      let w := γ.unitDir ⟨i, by omega⟩ + γ.unitDir ⟨i + 1, hi⟩
      have hdot_left : dot (γ.tubeMap (((i : ℝ) + l1) / γ.m, a1) - γ.pts ⟨i + 1, by omega⟩) w =
          -(1 - l1) * (dot (γ.segVec ⟨i, by omega⟩) w - a1 * dot (γ.miterVec ⟨i, by omega⟩) w) := by
        rw [γ.tubeMap_seg ⟨i, by omega⟩ l1 a1 hl10 hl11]
        have hvec : (1 - l1) • (γ.pts ⟨i, by omega⟩ + a1 • γ.miterVec ⟨i, by omega⟩) +
            l1 • (γ.pts ⟨i + 1, by omega⟩ + a1 • γ.miterVec ⟨i + 1, by omega⟩) - γ.pts ⟨i + 1, by omega⟩ =
            (-(1 - l1)) • γ.segVec ⟨i, by omega⟩ + ((1 - l1) * a1) • γ.miterVec ⟨i, by omega⟩ +
            (l1 * a1) • γ.miterVec ⟨i + 1, by omega⟩ := by
          ext <;> simp [segVec] <;> ring
        rw [hvec, dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left,
          γ.dot_miterVec_bisector i hi]
        ring
      have hdot_right : dot (γ.tubeMap ((((i + 1 : ℕ) : ℝ) + l2) / γ.m, a2) - γ.pts ⟨i + 1, by omega⟩) w =
          l2 * (dot (γ.segVec ⟨i + 1, hi⟩) w + a2 * dot (γ.miterVec ⟨i + 2, by omega⟩) w) := by
        rw [γ.tubeMap_seg ⟨i + 1, hi⟩ l2 a2 hl20 hl21]
        have hvec : (1 - l2) • (γ.pts ⟨i + 1, by omega⟩ + a2 • γ.miterVec ⟨i + 1, by omega⟩) +
            l2 • (γ.pts ⟨i + 2, by omega⟩ + a2 • γ.miterVec ⟨i + 2, by omega⟩) - γ.pts ⟨i + 1, by omega⟩ =
            l2 • γ.segVec ⟨i + 1, hi⟩ + ((1 - l2) * a2) • γ.miterVec ⟨i + 1, by omega⟩ +
            (l2 * a2) • γ.miterVec ⟨i + 2, by omega⟩ := by
          ext <;> simp [segVec] <;> ring
        rw [hvec, dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left,
          γ.dot_miterVec_bisector i hi]
        ring
      have hpos1 : 0 < dot (γ.segVec ⟨i, by omega⟩) w - a1 * dot (γ.miterVec ⟨i, by omega⟩) w := by
        have h := (hr2 i hi a1 (ha1.trans hr_le_r2)).1
        have hdw : 0 < dot (γ.segVec ⟨i, by omega⟩) w := by
          rw [γ.segVec_eq_len_smul ⟨i, by omega⟩, dot_smul_left, dot_add_right, dot_self, γ.normSq_unitDir]
          have h1 := γ.segLen_pos ⟨i, by omega⟩
          have h2 := γ.one_add_dot_unitDir_pos (i + 1) (by omega) hi
          have hi' : (⟨i + 1 - 1, by omega⟩ : Fin γ.m) = ⟨i, by omega⟩ := by ext; dsimp; try omega
          rw [hi'] at h2
          exact mul_pos h1 h2
        linarith
      have hpos2 : 0 < dot (γ.segVec ⟨i + 1, hi⟩) w + a2 * dot (γ.miterVec ⟨i + 2, by omega⟩) w := by
        have h := (hr2 i hi a2 (ha2.trans hr_le_r2)).2
        have hdw : 0 < dot (γ.segVec ⟨i + 1, hi⟩) w := by
          rw [γ.segVec_eq_len_smul ⟨i + 1, hi⟩, dot_smul_left, dot_add_right, dot_self,
            γ.normSq_unitDir, dot_comm (γ.unitDir ⟨i + 1, hi⟩)]
          have h1 := γ.segLen_pos ⟨i + 1, hi⟩
          have h2 := γ.one_add_dot_unitDir_pos (i + 1) (by omega) hi
          have hi' : (⟨i + 1 - 1, by omega⟩ : Fin γ.m) = ⟨i, by omega⟩ := by ext; dsimp; try omega
          rw [hi'] at h2
          have : dot (γ.unitDir ⟨i, by omega⟩) (γ.unitDir ⟨i + 1, hi⟩) + 1 =
              1 + dot (γ.unitDir ⟨i, by omega⟩) (γ.unitDir ⟨i + 1, hi⟩) := by ring
          rw [this]
          exact mul_pos h1 h2
        linarith
      have hzero : -(1 - l1) * (dot (γ.segVec ⟨i, by omega⟩) w - a1 * dot (γ.miterVec ⟨i, by omega⟩) w) =
          l2 * (dot (γ.segVec ⟨i + 1, hi⟩) w + a2 * dot (γ.miterVec ⟨i + 2, by omega⟩) w) := by
        rw [← hdot_left, ← hdot_right, heq']
      have hl1_eq : l1 = 1 := by nlinarith
      have hl2_eq : l2 = 0 := by nlinarith
      subst hl1_eq hl2_eq
      have hseg1 := γ.tubeMap_seg ⟨i, by omega⟩ 1 a1 (by norm_num) (le_refl 1)
      have hseg2 := γ.tubeMap_seg ⟨i + 1, hi⟩ 0 a2 (le_refl 0) (by norm_num)
      rw [hseg1, hseg2] at heq'
      simp only [sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero] at heq'
      have hs_eq : a1 = a2 := by
        have d1 := congr_arg (fun v => dot (v - γ.pts ⟨i + 1, by omega⟩) (γ.unitNorm ⟨i, by omega⟩)) heq'
        simp only [add_sub_cancel_left, dot_smul_left] at d1
        rw [γ.dot_miterVec_unitNorm_right ⟨i, by omega⟩, mul_one, mul_one] at d1
        exact d1
      exact ⟨rfl, rfl, hs_eq⟩
    -- Non-adjacent case
    have hdisj : ∀ (i j : Fin γ.m), i.1 + 2 ≤ j.1 →
        ∀ u1 ∈ Icc ((i : ℝ) / γ.m) (((i.1 + 1 : ℕ) : ℝ) / γ.m),
        ∀ u2 ∈ Icc ((j : ℝ) / γ.m) (((j.1 + 1 : ℕ) : ℝ) / γ.m),
        ∀ a1 a2, |a1| ≤ r → |a2| ≤ r →
        γ.tubeMap (u1, a1) ≠ γ.tubeMap (u2, a2) := by
      intro i j hij u1 hu1 u2 hu2 a1 a2 ha1 ha2 heq'
      have hu1' : u1 ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hu1.1, hu1.2.trans (by
        rw [div_le_one hmpos]; exact_mod_cast i.2)⟩
      have hu2' : u2 ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hu2.1, hu2.2.trans (by
        rw [div_le_one hmpos]; exact_mod_cast j.2)⟩
      have hd1 := γ.dist_tubeMap_eval u1 a1 hu1'
      have hd2 := γ.dist_tubeMap_eval u2 a2 hu2'
      have hsep := hdSep i j hij u1 hu1 u2 hu2
      have htri : dist (γ.eval u1) (γ.eval u2) ≤
          dist (γ.eval u1) (γ.tubeMap (u1, a1)) + dist (γ.tubeMap (u2, a2)) (γ.eval u2) := by
        rw [← heq']; exact dist_triangle _ _ _
      rw [dist_comm (γ.eval u1) (γ.tubeMap (u1, a1))] at htri
      have hrm : r * γ.maxMiterLen ≤ dSep / 4 := by
        have := (le_div_iff₀ (by have := γ.maxMiterLen_pos; positivity)).mp hr_le_sep
        linarith
      have ha1m : |a1| * γ.maxMiterLen ≤ dSep / 4 :=
        (mul_le_mul_of_nonneg_right ha1 γ.maxMiterLen_pos.le).trans hrm
      have ha2m : |a2| * γ.maxMiterLen ≤ dSep / 4 :=
        (mul_le_mul_of_nonneg_right ha2 γ.maxMiterLen_pos.le).trans hrm
      linarith
    -- Now combine the three cases
    by_cases h12 : i1 = i2
    · subst h12
      rw [ht1_eq, ht2_eq] at heq
      obtain ⟨hl, hs⟩ := hsame i1 lam1 lam2 s1 s2 h10 h11 h20 h21 hs1_abs hs2_abs heq
      ext
      · rw [ht1_eq, ht2_eq, hl]
      · exact hs
    · by_cases hadj1 : i1.1 + 1 = i2.1
      · have hi : i1.1 + 1 < γ.m := by omega
        have hi2 : i2 = ⟨i1.1 + 1, hi⟩ := by ext; dsimp; try omega
        subst hi2
        rw [ht1_eq, ht2_eq] at heq
        obtain ⟨hl1, hl2, hs⟩ := hadj i1.1 hi lam1 lam2 s1 s2 h10 h11 h20 h21 hs1_abs hs2_abs heq
        ext
        · rw [ht1_eq, ht2_eq, hl1, hl2]; push_cast; ring
        · exact hs
      · by_cases hadj2 : i2.1 + 1 = i1.1
        · have hi : i2.1 + 1 < γ.m := by omega
          have hi1 : i1 = ⟨i2.1 + 1, hi⟩ := by ext; dsimp; try omega
          subst hi1
          rw [ht1_eq, ht2_eq] at heq
          obtain ⟨hl2, hl1, hs⟩ := hadj i2.1 hi lam2 lam1 s2 s1 h20 h21 h10 h11 hs2_abs hs1_abs heq.symm
          ext
          · rw [ht1_eq, ht2_eq, hl1, hl2]; push_cast; ring
          · exact hs.symm
        · exfalso
          have ht1_seg : t1 ∈ Icc ((i1 : ℝ) / γ.m) (((i1.1 + 1 : ℕ) : ℝ) / γ.m) := by
            rw [ht1_eq]
            constructor
            · apply div_le_div_of_nonneg_right _ hmpos.le; linarith
            · apply div_le_div_of_nonneg_right _ hmpos.le; push_cast; linarith
          have ht2_seg : t2 ∈ Icc ((i2 : ℝ) / γ.m) (((i2.1 + 1 : ℕ) : ℝ) / γ.m) := by
            rw [ht2_eq]
            constructor
            · apply div_le_div_of_nonneg_right _ hmpos.le; linarith
            · apply div_le_div_of_nonneg_right _ hmpos.le; push_cast; linarith
          rcases (by omega : i1.1 + 2 ≤ i2.1 ∨ i2.1 + 2 ≤ i1.1) with hlt | hgt
          · exact hdisj i1 i2 hlt t1 ht1_seg t2 ht2_seg s1 s2 hs1_abs hs2_abs heq
          · exact hdisj i2 i1 hgt t2 ht2_seg t1 ht1_seg s2 s1 hs2_abs hs1_abs heq.symm
  · -- Distance bound to centerline
    intro t ht s hs
    have h1 := γ.dist_tubeMap_eval t s ht
    have h2 : |s| ≤ r := abs_le.mpr hs
    have h3 : r * γ.maxMiterLen ≤ δMax := (le_div_iff₀ γ.maxMiterLen_pos).mp hr_le_δ
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 γ.maxMiterLen_pos.le).trans h3)
  · intro i s hs; exact hr1 i s (hs.trans hr_le_r1)
  · intro i hi s hs; exact hr2 i hi s (hs.trans hr_le_r2)
  · -- Closed ball around interior points lies inside the tube image
    intro δt hδt0 hδt1
    -- For any point q near p = tubeMap(t, s) on segment i, explicit local inverse (s', lam')
    -- gives q = tubeMap(((i + lam')/m), s') with s' in [-r, r] and lam' in [0, 1] (or adjacent seg).
    have hne : (Finset.univ : Finset (Fin γ.m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let Lmin := Finset.inf' Finset.univ hne (fun i => len (γ.segVec i))
    have hLmin_pos : 0 < Lmin := by
      rw [Finset.lt_inf'_iff]; intro i _; exact γ.segLen_pos i
    -- Choose ρ small enough that even after stepping to an adjacent vertex, dist ≤ ρ0
    let Lmax := Finset.sup' Finset.univ hne (fun i => len (γ.segVec i))
    have hLmax_nonneg : 0 ≤ Lmax :=
      le_trans (len_nonneg _) (Finset.le_sup' (fun i => len (γ.segVec i)) (Finset.mem_univ ⟨0, by omega⟩))
    let Mscale := (1 + γ.maxMiterLen) * 4 / Lmin
    have hMscale_pos : 0 < Mscale := by have := γ.maxMiterLen_pos; positivity
    let ρ0 := min (r / 4) (min (1 / 4) (δt * (γ.m : ℝ) / 2) / (2 * Mscale))
    have hρ0_pos : 0 < ρ0 := by positivity
    let adjFactor := 1 + 2 * Mscale * (Lmax + 2 * r * γ.maxMiterLen)
    have hadjFactor_pos : 0 < adjFactor := by have := γ.maxMiterLen_pos; positivity
    let ρ := ρ0 / adjFactor
    have hρ_pos : 0 < ρ := by positivity
    have hρ_le_ρ0 : ρ ≤ ρ0 := by
      have hadj1 : 1 ≤ adjFactor := by
        dsimp only [adjFactor]
        have : 0 ≤ 2 * Mscale * (Lmax + 2 * r * γ.maxMiterLen) := by
          have := γ.maxMiterLen_pos; positivity
        linarith
      exact div_le_self hρ0_pos.le hadj1
    refine ⟨ρ, hρ_pos, ?_⟩
    intro t ht s hs q hq
    rw [Metric.mem_closedBall] at hq
    -- Explicit algebraic inverse on any segment i
    have hinv : ∀ (i : Fin γ.m) (q : ℝ × ℝ),
        let s' := dot (q - γ.pts ⟨i.1, by omega⟩) (γ.unitNorm i)
        let denom := len (γ.segVec i) + s' * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)
        let lam' := dot (q - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) / denom
        |s'| ≤ r → 0 ≤ lam' → lam' ≤ 1 →
        γ.tubeMap (((i : ℝ) + lam') / γ.m, s') = q := by
      intro i q s' denom lam' hs' hl0 hl1
      have hdenom_pos : 0 < denom := by
        have := hr1 i s' (hs'.trans hr_le_r1); linarith [γ.segLen_pos i]
      rw [γ.tubeMap_seg i lam' s' hl0 hl1]
      let lhs := (1 - lam') • (γ.pts ⟨i.1, by omega⟩ + s' • γ.miterVec ⟨i.1, by omega⟩) +
        lam' • (γ.pts ⟨i.1 + 1, by omega⟩ + s' • γ.miterVec ⟨i.1 + 1, by omega⟩)
      have hdiff_eq : lhs - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩ =
          lam' • (γ.segVec i + s' • (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩)) := by
        ext <;> simp [lhs, segVec] <;> ring
      have hdot_n : dot (lhs - q) (γ.unitNorm i) = 0 := by
        have h1 : dot (lhs - γ.pts ⟨i.1, by omega⟩) (γ.unitNorm i) = s' := by
          have := γ.dot_tubeMap_unitNorm i lam' s' hl0 hl1
          rwa [γ.tubeMap_seg i lam' s' hl0 hl1] at this
        have h2 : dot (q - γ.pts ⟨i.1, by omega⟩) (γ.unitNorm i) = s' := rfl
        have : lhs - q = (lhs - γ.pts ⟨i.1, by omega⟩) - (q - γ.pts ⟨i.1, by omega⟩) := by
          ext <;> simp
        rw [this, dot_sub_left, h1, h2, sub_self]
      have hdot_e : dot (lhs - q) (γ.unitDir i) = 0 := by
        have h1 : dot (lhs - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) =
            lam' * denom := by
          rw [hdiff_eq, dot_smul_left, dot_add_left, γ.dot_segVec_unitDir, dot_smul_left]
        have h2 : lam' * denom = dot (q - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) :=
          div_mul_cancel₀ _ hdenom_pos.ne'
        have : lhs - q = (lhs - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) -
            (q - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) := by
          ext <;> simp
        rw [this, dot_sub_left, h1, h2, sub_self]
      have hzero : lhs - q = 0 := by
        have hdec := decomp_orthonormal (γ.unitDir i) (lhs - q) (γ.normSq_unitDir i)
        rw [hdot_e, show rot90 (γ.unitDir i) = γ.unitNorm i from rfl, hdot_n] at hdec
        simpa using hdec
      exact sub_eq_zero.mp hzero
    -- Affine representation of ANY q on segment i when |s'| ≤ r (without needing lam' ∈ [0, 1])
    have hq_affine : ∀ (i : Fin γ.m) (q : ℝ × ℝ),
        let s' := dot (q - γ.pts ⟨i.1, by omega⟩) (γ.unitNorm i)
        let denom := len (γ.segVec i) + s' * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)
        let lam' := dot (q - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) / denom
        |s'| ≤ r →
        q = (1 - lam') • (γ.pts ⟨i.1, by omega⟩ + s' • γ.miterVec ⟨i.1, by omega⟩) +
          lam' • (γ.pts ⟨i.1 + 1, by omega⟩ + s' • γ.miterVec ⟨i.1 + 1, by omega⟩) := by
      intro i q s' denom lam' hs'
      have hdenom_pos : 0 < denom := by
        have := hr1 i s' (hs'.trans hr_le_r1); linarith [γ.segLen_pos i]
      let lhs := (1 - lam') • (γ.pts ⟨i.1, by omega⟩ + s' • γ.miterVec ⟨i.1, by omega⟩) +
        lam' • (γ.pts ⟨i.1 + 1, by omega⟩ + s' • γ.miterVec ⟨i.1 + 1, by omega⟩)
      have hdiff_eq : lhs - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩ =
          lam' • (γ.segVec i + s' • (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩)) := by
        ext <;> simp [lhs, segVec] <;> ring
      have hdot_n : dot (lhs - q) (γ.unitNorm i) = 0 := by
        have h1 : dot (lhs - γ.pts ⟨i.1, by omega⟩) (γ.unitNorm i) = s' := by
          have : lhs - γ.pts ⟨i.1, by omega⟩ = lam' • γ.segVec i +
              (1 - lam') • (s' • γ.miterVec ⟨i.1, by omega⟩) +
              lam' • (s' • γ.miterVec ⟨i.1 + 1, by omega⟩) := by
            ext <;> simp [lhs, segVec] <;> ring
          rw [this, dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left,
            dot_smul_left, dot_smul_left, γ.dot_segVec_unitNorm,
            γ.dot_miterVec_unitNorm_left, γ.dot_miterVec_unitNorm_right]; ring
        have : lhs - q = (lhs - γ.pts ⟨i.1, by omega⟩) - (q - γ.pts ⟨i.1, by omega⟩) := by ext <;> simp
        rw [this, dot_sub_left, h1]; exact sub_self _
      have hdot_e : dot (lhs - q) (γ.unitDir i) = 0 := by
        have h1 : dot (lhs - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) =
            lam' * denom := by
          rw [hdiff_eq, dot_smul_left, dot_add_left, γ.dot_segVec_unitDir, dot_smul_left]
        have h2 : lam' * denom = dot (q - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) :=
          div_mul_cancel₀ _ hdenom_pos.ne'
        have : lhs - q = (lhs - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) -
            (q - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) := by ext <;> simp
        rw [this, dot_sub_left, h1, h2, sub_self]
      have hzero : lhs - q = 0 := by
        have hdec := decomp_orthonormal (γ.unitDir i) (lhs - q) (γ.normSq_unitDir i)
        rw [hdot_e, show rot90 (γ.unitDir i) = γ.unitNorm i from rfl, hdot_n] at hdec
        simpa using hdec
      exact (sub_eq_zero.mp hzero).symm
    -- Estimate |lam' - lam| when q is within ρ' ≤ ρ0 of tubeMap((i + lam)/m, s)
    have hlocal : ∀ (i : Fin γ.m) (lam ρ' : ℝ), 0 ≤ lam → lam ≤ 1 → 0 < ρ' → ρ' ≤ ρ0 →
        dist q (γ.tubeMap (((i : ℝ) + lam) / γ.m, s)) ≤ ρ' →
        let s' := dot (q - γ.pts ⟨i.1, by omega⟩) (γ.unitNorm i)
        let denom := len (γ.segVec i) + s' * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)
        let lam' := dot (q - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) / denom
        |s'| ≤ r ∧ |lam' - lam| ≤ 2 * ρ' * Mscale := by
      intro i lam ρ' hl0 hl1 hρ'0 hρ'le hdist
      dsimp only
      let p := γ.tubeMap (((i : ℝ) + lam) / γ.m, s)
      let s' := dot (q - γ.pts ⟨i.1, by omega⟩) (γ.unitNorm i)
      have hlen_qp : len (q - p) ≤ 2 * ρ' := (len_sub_le_two_dist q p).trans (by linarith)
      have hs_diff : |s' - s| ≤ 2 * ρ' := by
        have hs_eq : s = dot (p - γ.pts ⟨i.1, by omega⟩) (γ.unitNorm i) :=
          (γ.dot_tubeMap_unitNorm i lam s hl0 hl1).symm
        have hsub : s' - s = dot (q - p) (γ.unitNorm i) := by
          rw [hs_eq, ← dot_sub_left]; congr 1; ext <;> simp
        rw [hsub]
        have hcs := abs_dot_le (q - p) (γ.unitNorm i)
        have hln : len (γ.unitNorm i) = 1 := by
          rw [len, unitNorm, normSq_rot90, γ.normSq_unitDir, Real.sqrt_one]
        rw [hln, mul_one] at hcs
        exact hcs.trans hlen_qp
      have hs'_abs : |s'| ≤ r := by
        have h1 : |s| ≤ r / 2 := abs_le.mpr hs
        have h2 : 2 * ρ' ≤ r / 2 := by
          linarith [min_le_left (r / 4) (min (1 / 4) (δt * (γ.m : ℝ) / 2) / (2 * Mscale))]
        have h3 : |s'| ≤ |s' - s| + |s| := by
          calc |s'| = |(s' - s) + s| := by ring_nf
            _ ≤ |s' - s| + |s| := abs_add_le _ _
        linarith
      refine ⟨hs'_abs, ?_⟩
      let denom := len (γ.segVec i) + s' * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i)
      let lam' := dot (q - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) / denom
      have hdenom_ge : Lmin / 2 ≤ denom := by
        have h1 := hr1 i s' (hs'_abs.trans hr_le_r1)
        have h2 : Lmin ≤ len (γ.segVec i) := Finset.inf'_le _ (Finset.mem_univ i)
        linarith
      have hdenom_pos : 0 < denom := by linarith
      have hp_seg := γ.tubeMap_seg i lam s hl0 hl1
      have hnum_eq : (lam' - lam) * denom =
          dot ((q - p) - (s' - s) • ((1 - lam) • γ.miterVec ⟨i.1, by omega⟩ +
            lam • γ.miterVec ⟨i.1 + 1, by omega⟩)) (γ.unitDir i) := by
        have h1 : lam' * denom = dot (q - γ.pts ⟨i.1, by omega⟩ - s' • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) :=
          div_mul_cancel₀ _ hdenom_pos.ne'
        have h2 : lam * denom = dot (p - γ.pts ⟨i.1, by omega⟩ - s • γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) +
            lam * (s' - s) * dot (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩) (γ.unitDir i) := by
          have hpv : p - γ.pts ⟨i.1, by omega⟩ - s • γ.miterVec ⟨i.1, by omega⟩ =
              lam • (γ.segVec i + s • (γ.miterVec ⟨i.1 + 1, by omega⟩ - γ.miterVec ⟨i.1, by omega⟩)) := by
            rw [show p = γ.tubeMap (((i : ℝ) + lam) / γ.m, s) from rfl, hp_seg]
            ext <;> simp [segVec] <;> ring
          rw [hpv, dot_smul_left, dot_add_left, γ.dot_segVec_unitDir, dot_smul_left]
          dsimp only [denom]; ring
        have hsub : (lam' - lam) * denom = lam' * denom - lam * denom := by ring
        rw [hsub, h1, h2]
        unfold dot; simp; ring
      have hvec_len : len ((1 - lam) • γ.miterVec ⟨i.1, by omega⟩ + lam • γ.miterVec ⟨i.1 + 1, by omega⟩) ≤
          γ.maxMiterLen := by
        calc len ((1 - lam) • γ.miterVec ⟨i.1, by omega⟩ + lam • γ.miterVec ⟨i.1 + 1, by omega⟩)
            ≤ len ((1 - lam) • γ.miterVec ⟨i.1, by omega⟩) + len (lam • γ.miterVec ⟨i.1 + 1, by omega⟩) :=
              len_add_le _ _
          _ = (1 - lam) * len (γ.miterVec ⟨i.1, by omega⟩) + lam * len (γ.miterVec ⟨i.1 + 1, by omega⟩) := by
              rw [len_smul, len_smul, abs_of_nonneg (by linarith), abs_of_nonneg hl0]
          _ ≤ (1 - lam) * γ.maxMiterLen + lam * γ.maxMiterLen := by
              nlinarith [γ.len_miterVec_le ⟨i.1, by omega⟩, γ.len_miterVec_le ⟨i.1 + 1, by omega⟩]
          _ = γ.maxMiterLen := by ring
      have hnum_le : |(lam' - lam) * denom| ≤ 2 * ρ' * (1 + γ.maxMiterLen) := by
        rw [hnum_eq]
        have hcs := abs_dot_le ((q - p) - (s' - s) • ((1 - lam) • γ.miterVec ⟨i.1, by omega⟩ +
          lam • γ.miterVec ⟨i.1 + 1, by omega⟩)) (γ.unitDir i)
        rw [γ.len_unitDir, mul_one] at hcs
        let vm := (1 - lam) • γ.miterVec ⟨i.1, by omega⟩ + lam • γ.miterVec ⟨i.1 + 1, by omega⟩
        have htri : len ((q - p) - (s' - s) • vm) ≤ len (q - p) + |s' - s| * γ.maxMiterLen := by
          have heq_vm : (q - p) - (s' - s) • vm = (q - p) + (-(s' - s)) • vm := by
            ext <;> simp <;> ring
          rw [heq_vm]
          calc len ((q - p) + (-(s' - s)) • vm)
              ≤ len (q - p) + len ((-(s' - s)) • vm) := len_add_le _ _
            _ = len (q - p) + |s' - s| * len vm := by rw [len_smul, abs_neg]
            _ ≤ len (q - p) + |s' - s| * γ.maxMiterLen :=
                add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hvec_len (abs_nonneg _))
        have := hcs.trans htri
        nlinarith [γ.maxMiterLen_pos]
      rw [abs_mul, abs_of_pos hdenom_pos] at hnum_le
      have h1 : |lam' - lam| * (Lmin / 2) ≤ 2 * ρ' * (1 + γ.maxMiterLen) := by
        nlinarith [abs_nonneg (lam' - lam)]
      have h2 : 2 * ρ' * Mscale * (Lmin / 2) = 4 * ρ' * (1 + γ.maxMiterLen) := by
        dsimp only [Mscale]; field_simp [hLmin_pos.ne']
      have : |lam' - lam| * (Lmin / 2) ≤ 2 * ρ' * Mscale * (Lmin / 2) := by
        rw [h2]; nlinarith [γ.maxMiterLen_pos]
      exact le_of_mul_le_mul_right this (by positivity)
    have h2ρ0 : 2 * ρ0 * Mscale ≤ min (1 / 4) (δt * (γ.m : ℝ) / 2) := by
      have hle : ρ0 ≤ min (1 / 4) (δt * (γ.m : ℝ) / 2) / (2 * Mscale) := min_le_right _ _
      have := (le_div_iff₀ (by positivity)).mp hle
      linarith
    -- Now decompose t into segment i and lam ∈ [0, 1]
    let k := min (γ.m - 1) ⌊t * (γ.m : ℝ)⌋₊
    have hk_ge : (k : ℝ) / γ.m ≤ t := by
      rw [div_le_iff₀ hmpos]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg (by linarith [ht.1]) (Nat.cast_nonneg _)))
    have hk_le : t ≤ ((k + 1 : ℕ) : ℝ) / γ.m := by
      rw [le_div_iff₀ hmpos]
      by_cases h : ⌊t * γ.m⌋₊ ≤ γ.m - 1
      · have hk : k = ⌊t * γ.m⌋₊ := min_eq_right h
        rw [hk]; push_cast; exact (Nat.lt_floor_add_one _).le
      · have hk : k = γ.m - 1 := min_eq_left (by omega)
        rw [hk]
        have : ((γ.m - 1 + 1 : ℕ) : ℝ) = (γ.m : ℝ) := by exact_mod_cast (by omega : γ.m - 1 + 1 = γ.m)
        rw [this]; nlinarith [ht.2]
    let lam := t * γ.m - k
    have hlam0 : 0 ≤ lam := by have := (div_le_iff₀ hmpos).mp hk_ge; linarith
    have hlam1 : lam ≤ 1 := by have := (le_div_iff₀ hmpos).mp hk_le; push_cast at this; linarith
    have ht_eq : t = ((k : ℝ) + lam) / γ.m := by field_simp [hmpos.ne']; ring
    rw [ht_eq] at hq
    let i : Fin γ.m := ⟨k, by omega⟩
    obtain ⟨hs'_abs, hlam_diff⟩ := hlocal i lam ρ hlam0 hlam1 hρ_pos hρ_le_ρ0 hq
    let s' := dot (q - γ.pts ⟨k, by omega⟩) (γ.unitNorm i)
    let denom := len (γ.segVec i) + s' * dot (γ.miterVec ⟨k + 1, by omega⟩ - γ.miterVec ⟨k, by omega⟩) (γ.unitDir i)
    let lam' := dot (q - γ.pts ⟨k, by omega⟩ - s' • γ.miterVec ⟨k, by omega⟩) (γ.unitDir i) / denom
    have hlam_d1 : |lam' - lam| ≤ 1 / 4 :=
      hlam_diff.trans ((by nlinarith [hρ_le_ρ0, hMscale_pos] : 2 * ρ * Mscale ≤ 2 * ρ0 * Mscale).trans
        (h2ρ0.trans (min_le_left _ _)))
    have hlam_d2 : |lam' - lam| ≤ δt * γ.m / 2 :=
      hlam_diff.trans ((by nlinarith [hρ_le_ρ0, hMscale_pos] : 2 * ρ * Mscale ≤ 2 * ρ0 * Mscale).trans
        (h2ρ0.trans (min_le_right _ _)))
    -- Helper: distance along segment i from lam to 0 or 1
    have hseg_dist : ∀ (l1 l2 : ℝ), 0 ≤ l1 → l1 ≤ 1 → 0 ≤ l2 → l2 ≤ 1 →
        dist (γ.tubeMap (((k : ℝ) + l1) / γ.m, s)) (γ.tubeMap (((k : ℝ) + l2) / γ.m, s)) ≤
          |l1 - l2| * (Lmax + 2 * r * γ.maxMiterLen) := by
      intro l1 l2 hl10 hl11 hl20 hl21
      calc dist _ _ ≤ len (γ.tubeMap (((k : ℝ) + l1) / γ.m, s) - γ.tubeMap (((k : ℝ) + l2) / γ.m, s)) :=
            dist_le_len_sub _ _
        _ = len ((l1 - l2) • (γ.segVec i + s • (γ.miterVec ⟨k + 1, by omega⟩ - γ.miterVec ⟨k, by omega⟩))) := by
            rw [γ.tubeMap_seg i l1 s hl10 hl11, γ.tubeMap_seg i l2 s hl20 hl21]
            congr 1; ext <;> simp [segVec] <;> ring
        _ = |l1 - l2| * len (γ.segVec i + s • (γ.miterVec ⟨k + 1, by omega⟩ - γ.miterVec ⟨k, by omega⟩)) :=
            len_smul _ _
        _ ≤ |l1 - l2| * (Lmax + 2 * r * γ.maxMiterLen) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have h1 : len (γ.segVec i) ≤ Lmax := Finset.le_sup' (fun j => len (γ.segVec j)) (Finset.mem_univ i)
            have h2 : len (γ.miterVec ⟨k + 1, by omega⟩ - γ.miterVec ⟨k, by omega⟩) ≤ 2 * γ.maxMiterLen := by
              have : γ.miterVec ⟨k + 1, by omega⟩ - γ.miterVec ⟨k, by omega⟩ =
                  γ.miterVec ⟨k + 1, by omega⟩ + (-1 : ℝ) • γ.miterVec ⟨k, by omega⟩ := by ext <;> simp <;> ring
              rw [this]
              calc len _ ≤ len (γ.miterVec ⟨k + 1, by omega⟩) + len ((-1 : ℝ) • γ.miterVec ⟨k, by omega⟩) :=
                    len_add_le _ _
                _ = len (γ.miterVec ⟨k + 1, by omega⟩) + len (γ.miterVec ⟨k, by omega⟩) := by
                    rw [len_smul]; simp
                _ ≤ γ.maxMiterLen + γ.maxMiterLen :=
                    add_le_add (γ.len_miterVec_le _) (γ.len_miterVec_le _)
                _ = 2 * γ.maxMiterLen := by ring
            have h3 : |s| ≤ r := (abs_le.mpr hs).trans (by linarith)
            calc len (γ.segVec i + s • (γ.miterVec ⟨k + 1, by omega⟩ - γ.miterVec ⟨k, by omega⟩))
                ≤ len (γ.segVec i) + len (s • (γ.miterVec ⟨k + 1, by omega⟩ - γ.miterVec ⟨k, by omega⟩)) :=
                  len_add_le _ _
              _ = len (γ.segVec i) + |s| * len (γ.miterVec ⟨k + 1, by omega⟩ - γ.miterVec ⟨k, by omega⟩) := by
                  rw [len_smul]
              _ ≤ Lmax + r * (2 * γ.maxMiterLen) := by nlinarith [abs_nonneg s, γ.maxMiterLen_pos]
              _ = Lmax + 2 * r * γ.maxMiterLen := by ring
    by_cases hmid : 0 ≤ lam' ∧ lam' ≤ 1
    · refine ⟨(((k : ℝ) + lam') / γ.m, s'), ⟨?_, abs_le.mp hs'_abs⟩, hinv i q hs'_abs hmid.1 hmid.2⟩
      constructor
      · have := hmid.1; positivity
      · rw [div_le_one hmpos]
        have : (k : ℝ) + 1 ≤ (γ.m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ γ.m)
        linarith [hmid.2]
    · rcases lt_or_gt_of_ne (show lam' ≠ 0 by intro h0; exact hmid ⟨by linarith, by linarith⟩) with hneg | hpos_l
      · -- Case lam' < 0: cross into segment k - 1
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          have hlam_ge : δt * γ.m ≤ lam := by
            dsimp only [lam]; rw [hk_eq]; simp; nlinarith [ht.1]
          linarith [(abs_le.mp hlam_d2).1]
        let i' : Fin γ.m := ⟨k - 1, by omega⟩
        let w := γ.unitDir i' + γ.unitDir i
        have hq_eq_i : q = (1 - lam') • (γ.pts ⟨k, by omega⟩ + s' • γ.miterVec ⟨k, by omega⟩) +
            lam' • (γ.pts ⟨k + 1, by omega⟩ + s' • γ.miterVec ⟨k + 1, by omega⟩) := hq_affine i q hs'_abs
        have hbis : dot (γ.miterVec ⟨k, by omega⟩) w = 0 := by
          have := γ.dot_miterVec_bisector (k - 1) (by omega)
          have hf1 : (⟨k - 1 + 1, by omega⟩ : Fin (γ.m + 1)) = ⟨k, by omega⟩ := by ext; dsimp; try omega
          have hf2 : (⟨k - 1 + 1, by omega⟩ : Fin γ.m) = i := by ext; dsimp [i]; omega
          simpa [hf1, hf2, w, i'] using this
        have hdot_w_neg : dot (q - γ.pts ⟨k, by omega⟩) w ≤ 0 := by
          have hvec : q - γ.pts ⟨k, by omega⟩ =
              lam' • γ.segVec i + ((1 - lam') * s') • γ.miterVec ⟨k, by omega⟩ +
              (lam' * s') • γ.miterVec ⟨k + 1, by omega⟩ := by
            rw [hq_eq_i]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul, segVec, i] <;> ring
          rw [hvec, dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left, hbis]
          have hpos2 : 0 < dot (γ.segVec i) w + s' * dot (γ.miterVec ⟨k + 1, by omega⟩) w := by
            have h := (hr2 (k - 1) (by omega) s' (hs'_abs.trans hr_le_r2)).2
            have hf2 : (⟨k - 1 + 1, by omega⟩ : Fin γ.m) = i := by ext; dsimp [i]; omega
            have hf3 : (⟨k - 1 + 2, by omega⟩ : Fin (γ.m + 1)) = ⟨k + 1, by omega⟩ := by ext; dsimp; try omega
            simp only [hf2, hf3] at h
            have hdw : 0 < dot (γ.segVec i) w := by
              rw [γ.segVec_eq_len_smul i, dot_smul_left, dot_add_right, dot_self,
                γ.normSq_unitDir, dot_comm (γ.unitDir i)]
              have h1 := γ.segLen_pos i
              have h2 := γ.one_add_dot_unitDir_pos k hk_pos i.2
              have : dot (γ.unitDir i') (γ.unitDir i) + 1 = 1 + dot (γ.unitDir i') (γ.unitDir i) := by ring
              rw [this]; exact mul_pos h1 h2
            linarith
          nlinarith
        -- dist(q, tubeMap(((k-1)+1)/m, s)) ≤ ρ0
        have hlam_small : lam ≤ 2 * ρ * Mscale := by linarith [(abs_le.mp hlam_diff).1]
        have hdist_k : dist q (γ.tubeMap ((((k - 1 : ℕ) : ℝ) + 1) / γ.m, s)) ≤ ρ0 := by
          have heq_t : ((((k - 1 : ℕ) : ℝ) + 1) / γ.m) = (((k : ℝ) + 0) / γ.m) := by
            have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
            rw [this, add_zero]
          rw [heq_t]
          have htri := dist_triangle q (γ.tubeMap (((k : ℝ) + lam) / γ.m, s)) (γ.tubeMap (((k : ℝ) + 0) / γ.m, s))
          have hd2 := hseg_dist lam 0 hlam0 hlam1 (le_refl 0) (by norm_num)
          rw [sub_zero, abs_of_nonneg hlam0] at hd2
          have hmul : ρ * adjFactor = ρ0 := div_mul_cancel₀ _ hadjFactor_pos.ne'
          dsimp only [adjFactor] at hmul
          have hnonneg : 0 ≤ Lmax + 2 * r * γ.maxMiterLen := by have := γ.maxMiterLen_pos; positivity
          nlinarith
        obtain ⟨hs''_abs, hlam''_diff⟩ := hlocal i' 1 ρ0 (by norm_num) (le_refl 1) hρ0_pos (le_refl ρ0) hdist_k
        let s'' := dot (q - γ.pts ⟨k - 1, by omega⟩) (γ.unitNorm i')
        let denom'' := len (γ.segVec i') + s'' * dot (γ.miterVec ⟨k - 1 + 1, by omega⟩ - γ.miterVec ⟨k - 1, by omega⟩) (γ.unitDir i')
        let lam'' := dot (q - γ.pts ⟨k - 1, by omega⟩ - s'' • γ.miterVec ⟨k - 1, by omega⟩) (γ.unitDir i') / denom''
        have hlam''_ge : 0 ≤ lam'' := by
          have : |lam'' - 1| ≤ 1 / 4 := hlam''_diff.trans (h2ρ0.trans (min_le_left _ _))
          linarith [(abs_le.mp this).1]
        have hlam''_le : lam'' ≤ 1 := by
          have hq_eq_i' : q = (1 - lam'') • (γ.pts ⟨k - 1, by omega⟩ + s'' • γ.miterVec ⟨k - 1, by omega⟩) +
              lam'' • (γ.pts ⟨k - 1 + 1, by omega⟩ + s'' • γ.miterVec ⟨k - 1 + 1, by omega⟩) := hq_affine i' q hs''_abs
          have hf1 : (⟨k - 1 + 1, by omega⟩ : Fin (γ.m + 1)) = ⟨k, by omega⟩ := by ext; dsimp; try omega
          have hseg_i' : γ.segVec i' = γ.pts ⟨k, by omega⟩ - γ.pts ⟨k - 1, by omega⟩ := by
            unfold segVec; dsimp [i']; rw [hf1]
          have hvec : q - γ.pts ⟨k, by omega⟩ =
              (-(1 - lam'')) • γ.segVec i' + ((1 - lam'') * s'') • γ.miterVec ⟨k - 1, by omega⟩ +
              (lam'' * s'') • γ.miterVec ⟨k, by omega⟩ := by
            rw [hq_eq_i', hseg_i']; rw [hf1]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> ring
          have hdot_eq : dot (q - γ.pts ⟨k, by omega⟩) w =
              -(1 - lam'') * (dot (γ.segVec i') w - s'' * dot (γ.miterVec ⟨k - 1, by omega⟩) w) := by
            rw [hvec, dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left, hbis]
            ring
          have hpos1 : 0 < dot (γ.segVec i') w - s'' * dot (γ.miterVec ⟨k - 1, by omega⟩) w := by
            have h := (hr2 (k - 1) (by omega) s'' (hs''_abs.trans hr_le_r2)).1
            have hf2 : (⟨k - 1 + 1, by omega⟩ : Fin γ.m) = i := by ext; dsimp [i]; omega
            simp only [hf2] at h
            have hdw : 0 < dot (γ.segVec i') w := by
              rw [γ.segVec_eq_len_smul i', dot_smul_left, dot_add_right, dot_self, γ.normSq_unitDir]
              have h1 := γ.segLen_pos i'
              have h2 := γ.one_add_dot_unitDir_pos k hk_pos i.2
              exact mul_pos h1 h2
            linarith
          nlinarith
        refine ⟨((((k - 1 : ℕ) : ℝ) + lam'') / γ.m, s''), ⟨?_, abs_le.mp hs''_abs⟩,
          hinv i' q hs''_abs hlam''_ge hlam''_le⟩
        constructor
        · positivity
        · rw [div_le_one hmpos]
          have : ((k - 1 : ℕ) : ℝ) + 1 ≤ (γ.m : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 ≤ γ.m)
          linarith
      · -- Case lam' > 1: cross into segment k + 1
        have hgt1 : 1 < lam' := by by_contra hle; exact hmid ⟨hpos_l.le, le_of_not_gt hle⟩
        have hk_lt : k + 1 < γ.m := by
          by_contra hge
          have hk_eq : k = γ.m - 1 := by omega
          have hlam_le : lam ≤ 1 - δt * γ.m := by
            dsimp only [lam]; rw [hk_eq]
            have : ((γ.m - 1 : ℕ) : ℝ) + 1 = (γ.m : ℝ) := by exact_mod_cast (by omega : γ.m - 1 + 1 = γ.m)
            nlinarith [ht.2]
          linarith [(abs_le.mp hlam_d2).2]
        let i'' : Fin γ.m := ⟨k + 1, hk_lt⟩
        let w := γ.unitDir i + γ.unitDir i''
        have hq_eq_i : q = (1 - lam') • (γ.pts ⟨k, by omega⟩ + s' • γ.miterVec ⟨k, by omega⟩) +
            lam' • (γ.pts ⟨k + 1, by omega⟩ + s' • γ.miterVec ⟨k + 1, by omega⟩) := hq_affine i q hs'_abs
        have hbis : dot (γ.miterVec ⟨k + 1, by omega⟩) w = 0 :=
          γ.dot_miterVec_bisector k hk_lt
        have hdot_w_pos : 0 ≤ dot (q - γ.pts ⟨k + 1, by omega⟩) w := by
          have hvec : q - γ.pts ⟨k + 1, by omega⟩ =
              (-(1 - lam')) • γ.segVec i + ((1 - lam') * s') • γ.miterVec ⟨k, by omega⟩ +
              (lam' * s') • γ.miterVec ⟨k + 1, by omega⟩ := by
            rw [hq_eq_i]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul, segVec, i] <;> ring
          rw [hvec, dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left, hbis]
          have hpos1 : 0 < dot (γ.segVec i) w - s' * dot (γ.miterVec ⟨k, by omega⟩) w := by
            have h := (hr2 k hk_lt s' (hs'_abs.trans hr_le_r2)).1
            have hdw : 0 < dot (γ.segVec i) w := by
              rw [γ.segVec_eq_len_smul i, dot_smul_left, dot_add_right, dot_self, γ.normSq_unitDir]
              have h1 := γ.segLen_pos i
              have h2 := γ.one_add_dot_unitDir_pos (k + 1) (by omega) hk_lt
              have hf : (⟨k + 1 - 1, by omega⟩ : Fin γ.m) = i := by ext; dsimp; try omega
              rw [hf] at h2
              exact mul_pos h1 h2
            linarith
          nlinarith
        have h1lam_small : 1 - lam ≤ 2 * ρ * Mscale := by linarith [(abs_le.mp hlam_diff).2]
        have hdist_k1 : dist q (γ.tubeMap ((((k + 1 : ℕ) : ℝ) + 0) / γ.m, s)) ≤ ρ0 := by
          have heq_t : ((((k + 1 : ℕ) : ℝ) + 0) / γ.m) = (((k : ℝ) + 1) / γ.m) := by
            push_cast; ring
          rw [heq_t]
          have htri := dist_triangle q (γ.tubeMap (((k : ℝ) + lam) / γ.m, s)) (γ.tubeMap (((k : ℝ) + 1) / γ.m, s))
          have hd2 := hseg_dist lam 1 hlam0 hlam1 (by norm_num) (le_refl 1)
          rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hd2
          have hmul : ρ * adjFactor = ρ0 := div_mul_cancel₀ _ hadjFactor_pos.ne'
          dsimp only [adjFactor] at hmul
          have hnonneg : 0 ≤ Lmax + 2 * r * γ.maxMiterLen := by have := γ.maxMiterLen_pos; positivity
          nlinarith
        obtain ⟨hs''_abs, hlam''_diff⟩ := hlocal i'' 0 ρ0 (le_refl 0) (by norm_num) hρ0_pos (le_refl ρ0) hdist_k1
        let s'' := dot (q - γ.pts ⟨k + 1, by omega⟩) (γ.unitNorm i'')
        let denom'' := len (γ.segVec i'') + s'' * dot (γ.miterVec ⟨k + 1 + 1, by omega⟩ - γ.miterVec ⟨k + 1, by omega⟩) (γ.unitDir i'')
        let lam'' := dot (q - γ.pts ⟨k + 1, by omega⟩ - s'' • γ.miterVec ⟨k + 1, by omega⟩) (γ.unitDir i'') / denom''
        have hlam''_le : lam'' ≤ 1 := by
          have : |lam'' - 0| ≤ 1 / 4 := hlam''_diff.trans (h2ρ0.trans (min_le_left _ _))
          linarith [(abs_le.mp this).2]
        have hlam''_ge : 0 ≤ lam'' := by
          have hq_eq_i'' : q = (1 - lam'') • (γ.pts ⟨k + 1, by omega⟩ + s'' • γ.miterVec ⟨k + 1, by omega⟩) +
              lam'' • (γ.pts ⟨k + 2, by omega⟩ + s'' • γ.miterVec ⟨k + 2, by omega⟩) := hq_affine i'' q hs''_abs
          have hvec : q - γ.pts ⟨k + 1, by omega⟩ =
              lam'' • γ.segVec i'' + ((1 - lam'') * s'') • γ.miterVec ⟨k + 1, by omega⟩ +
              (lam'' * s'') • γ.miterVec ⟨k + 2, by omega⟩ := by
            rw [hq_eq_i'']
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul, segVec, i''] <;> ring
          have hdot_eq : dot (q - γ.pts ⟨k + 1, by omega⟩) w =
              lam'' * (dot (γ.segVec i'') w + s'' * dot (γ.miterVec ⟨k + 2, by omega⟩) w) := by
            rw [hvec, dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left, hbis]
            ring
          have hpos2 : 0 < dot (γ.segVec i'') w + s'' * dot (γ.miterVec ⟨k + 2, by omega⟩) w := by
            have h := (hr2 k hk_lt s'' (hs''_abs.trans hr_le_r2)).2
            have hdw : 0 < dot (γ.segVec i'') w := by
              rw [γ.segVec_eq_len_smul i'', dot_smul_left, dot_add_right, dot_self,
                γ.normSq_unitDir, dot_comm (γ.unitDir i'')]
              have h1 := γ.segLen_pos i''
              have h2 := γ.one_add_dot_unitDir_pos (k + 1) (by omega) hk_lt
              have hf : (⟨k + 1 - 1, by omega⟩ : Fin γ.m) = i := by ext; dsimp; try omega
              rw [hf] at h2
              have : dot (γ.unitDir i) (γ.unitDir i'') + 1 = 1 + dot (γ.unitDir i) (γ.unitDir i'') := by ring
              rw [this]; exact mul_pos h1 h2
            linarith
          nlinarith
        refine ⟨((((k + 1 : ℕ) : ℝ) + lam'') / γ.m, s''), ⟨?_, abs_le.mp hs''_abs⟩,
          hinv i'' q hs''_abs hlam''_ge hlam''_le⟩
        constructor
        · positivity
        · rw [div_le_one hmpos]
          have : ((k + 1 : ℕ) : ℝ) + 1 ≤ (γ.m : ℝ) := by exact_mod_cast (by omega : k + 1 + 1 ≤ γ.m)
          linarith

end PLArc

/-! Section 5: Bounding box helpers and connected-compact interval lemma -/

lemma compact_connected_eq_Icc {S : Set ℝ} (hK : IsCompact S) (hC : IsConnected S) :
    S = Icc (sInf S) (sSup S) := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨csInf_le hK.bddBelow hx, le_csSup hK.bddAbove hx⟩
  · exact hC.isPreconnected.Icc_subset (hK.sInf_mem hC.nonempty) (hK.sSup_mem hC.nonempty)

lemma sSup_image_le_add {K L : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hL : IsCompact L) (hf : Continuous f)
    (hdist : ∀ p ∈ K, ∃ q ∈ L, |f p - f q| ≤ ε) :
    sSup (f '' K) ≤ sSup (f '' L) + ε := by
  have hLbdd : BddAbove (f '' L) := (hL.image hf).bddAbove
  apply csSup_le (hKne.image f)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hle⟩ := hdist p hp
  have hqle : f q ≤ sSup (f '' L) := le_csSup hLbdd (mem_image_of_mem f hq)
  linarith [(abs_le.mp hle).2]

lemma sInf_image_ge_sub {K L : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hL : IsCompact L) (hf : Continuous f)
    (hdist : ∀ p ∈ K, ∃ q ∈ L, |f p - f q| ≤ ε) :
    sInf (f '' L) - ε ≤ sInf (f '' K) := by
  have hLbdd : BddBelow (f '' L) := (hL.image hf).bddBelow
  apply le_csInf (hKne.image f)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hle⟩ := hdist p hp
  have hqge : sInf (f '' L) ≤ f q := csInf_le hLbdd (mem_image_of_mem f hq)
  linarith [(abs_le.mp hle).1]

lemma boxWidth_le_add {K L : Set (ℝ × ℝ)} {ε : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hL : IsCompact L)
    (hdist : ∀ p ∈ K, ∃ q ∈ L, dist p q ≤ ε) :
    boxWidth K ≤ boxWidth L + 2 * ε := by
  unfold boxWidth
  have h1 := sSup_image_le_add hK hKne hL continuous_fst (fun p hp => by
    obtain ⟨q, hq, hd⟩ := hdist p hp
    exact ⟨q, hq, by rw [← Real.dist_eq]; exact (le_max_left _ _).trans hd⟩)
  have h2 := sInf_image_ge_sub hK hKne hL continuous_fst (fun p hp => by
    obtain ⟨q, hq, hd⟩ := hdist p hp
    exact ⟨q, hq, by rw [← Real.dist_eq]; exact (le_max_left _ _).trans hd⟩)
  linarith

lemma boxHeight_le_add {K L : Set (ℝ × ℝ)} {ε : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hL : IsCompact L)
    (hdist : ∀ p ∈ K, ∃ q ∈ L, dist p q ≤ ε) :
    boxHeight K ≤ boxHeight L + 2 * ε := by
  unfold boxHeight
  have h1 := sSup_image_le_add hK hKne hL continuous_snd (fun p hp => by
    obtain ⟨q, hq, hd⟩ := hdist p hp
    exact ⟨q, hq, by rw [← Real.dist_eq]; exact (le_max_right _ _).trans hd⟩)
  have h2 := sInf_image_ge_sub hK hKne hL continuous_snd (fun p hp => by
    obtain ⟨q, hq, hd⟩ := hdist p hp
    exact ⟨q, hq, by rw [← Real.dist_eq]; exact (le_max_right _ _).trans hd⟩)
  linarith

/-! Section 6: Inductive construction of the nested tubes -/

structure Stage (n : ℕ) where
  arc : PLArc
  r : ℝ
  hr : 0 < r
  h_inj : InjOn arc.tubeMap (Icc 0 1 ×ˢ Icc (-r) r)
  h_diam : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-r) r,
    dist (arc.tubeMap (t, s)) (arc.eval t) ≤ 1 / (2 : ℝ) ^ (n + 4)
  h_seg_denom : ∀ (i : Fin arc.m) (s : ℝ), |s| ≤ r →
    len (arc.segVec i) / 2 ≤ len (arc.segVec i) +
      s * dot (arc.miterVec ⟨i.1 + 1, by omega⟩ - arc.miterVec ⟨i.1, by omega⟩) (arc.unitDir i)
  h_box : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    boxHeight (arc.eval '' Icc a b) ≤
      (1 / 2 - 1 / (2 : ℝ) ^ (n + 2)) * boxWidth (arc.eval '' Icc a b)
  h_left : (arc.eval 0).1 ≤ 1 / 4 - 1 / (2 : ℝ) ^ (n + 3)
  h_right : 3 / 4 + 1 / (2 : ℝ) ^ (n + 3) ≤ (arc.eval 1).1
  h_ball : ∀ (δt : ℝ), 0 < δt → δt < 1 / 2 →
    ∃ ρ > 0, ∀ t ∈ Icc δt (1 - δt), ∀ s ∈ Icc (-(r / 2)) (r / 2),
      Metric.closedBall (arc.tubeMap (t, s)) ρ ⊆ arc.tubeMap '' (Icc 0 1 ×ˢ Icc (-r) r)

namespace Stage

def tubeDom {n : ℕ} (S : Stage n) : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ Icc (-S.r) S.r

def tubeSet {n : ℕ} (S : Stage n) : Set (ℝ × ℝ) :=
  S.arc.tubeMap '' S.tubeDom

lemma isCompact_tubeDom {n : ℕ} (S : Stage n) : IsCompact S.tubeDom :=
  isCompact_Icc.prod isCompact_Icc

lemma isConnected_tubeDom {n : ℕ} (S : Stage n) : IsConnected S.tubeDom :=
  (isConnected_Icc (by norm_num)).prod (isConnected_Icc (by linarith [S.hr]))

lemma isCompact_tubeSet {n : ℕ} (S : Stage n) : IsCompact S.tubeSet :=
  S.isCompact_tubeDom.image_of_continuousOn (S.arc.tubeMap_continuousOn S.r)

lemma isConnected_tubeSet {n : ℕ} (S : Stage n) : IsConnected S.tubeSet :=
  S.isConnected_tubeDom.image _ (S.arc.tubeMap_continuousOn S.r)

noncomputable def tubeHomeo {n : ℕ} (S : Stage n) : ↥S.tubeDom ≃ₜ ↥S.tubeSet := by
  haveI : CompactSpace ↥S.tubeDom := isCompact_iff_compactSpace.mp S.isCompact_tubeDom
  let f : ↥S.tubeDom → ↥S.tubeSet := fun x => ⟨S.arc.tubeMap x.1, mem_image_of_mem _ x.2⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (continuousOn_iff_continuous_restrict.mp (S.arc.tubeMap_continuousOn S.r))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (S.h_inj x.2 y.2 (congr_arg Subtype.val hxy))
    · rintro ⟨p, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)

noncomputable def proj {n : ℕ} (S : Stage n) (p : ↥S.tubeSet) : ℝ :=
  ((S.tubeHomeo.symm p).1).1

lemma proj_continuous {n : ℕ} (S : Stage n) : Continuous S.proj :=
  continuous_fst.comp (continuous_subtype_val.comp S.tubeHomeo.symm.continuous)

lemma proj_mem_Icc {n : ℕ} (S : Stage n) (p : ↥S.tubeSet) : S.proj p ∈ Icc (0 : ℝ) 1 :=
  (S.tubeHomeo.symm p).2.1

lemma tubeMap_proj_eq {n : ℕ} (S : Stage n) (p : ↥S.tubeSet) :
    S.arc.tubeMap (S.proj p, ((S.tubeHomeo.symm p).1).2) = p.1 := by
  have h := S.tubeHomeo.apply_symm_apply p
  exact congr_arg Subtype.val h

lemma proj_tubeMap {n : ℕ} (S : Stage n) {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-S.r) S.r) :
    S.proj ⟨S.arc.tubeMap (t, s), mem_image_of_mem _ ⟨ht, hs⟩⟩ = t := by
  have h := S.tubeHomeo.symm_apply_apply ⟨(t, s), ⟨ht, hs⟩⟩
  exact congr_arg (fun x => x.1.1) h

lemma eval_mem_tubeSet {n : ℕ} (S : Stage n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    S.arc.eval t ∈ S.tubeSet := by
  refine ⟨(t, 0), ⟨ht, by linarith [S.hr], by linarith [S.hr]⟩, ?_⟩
  unfold PLArc.tubeMap; simp

lemma proj_eval {n : ℕ} (S : Stage n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    S.proj ⟨S.arc.eval t, S.eval_mem_tubeSet ht⟩ = t := by
  have h := S.proj_tubeMap (s := 0) ht ⟨by linarith [S.hr], by linarith [S.hr]⟩
  simpa [PLArc.tubeMap] using h

lemma dist_eval_proj {n : ℕ} (S : Stage n) (p : ↥S.tubeSet) :
    dist p.1 (S.arc.eval (S.proj p)) ≤ 1 / (2 : ℝ) ^ (n + 4) := by
  have h := S.h_diam (S.proj p) (S.proj_mem_Icc p) ((S.tubeHomeo.symm p).1).2 (S.tubeHomeo.symm p).2.2
  rwa [S.tubeMap_proj_eq p] at h

end Stage

-- Base stage n = 0: horizontal segment from (0, 0) to (1, 0)
noncomputable def baseArc : PLArc where
  m := 1
  hm := le_refl 1
  pts := fun k => if k.1 = 0 then ((0 : ℝ), (0 : ℝ)) else ((1 : ℝ), (0 : ℝ))
  h_inj := by
    intro a ha b hb heq
    have h0 : ∀ t ∈ Icc (0 : ℝ) 1,
        plInterp 1 (le_refl 1) (fun k : Fin 2 => if k.1 = 0 then ((0 : ℝ), (0 : ℝ)) else ((1 : ℝ), (0 : ℝ))) t = (t, 0) := by
      intro t ht
      have h := plInterp_seg 1 (le_refl 1)
        (fun k : Fin 2 => if k.1 = 0 then ((0 : ℝ), (0 : ℝ)) else ((1 : ℝ), (0 : ℝ)))
        ⟨0, by omega⟩ t ht.1 ht.2
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, div_one] at h
      rw [h]; ext <;> simp
    rw [h0 a ha, h0 b hb] at heq
    exact congr_arg Prod.fst heq
  h_xne := by intro i; fin_cases i; norm_num

lemma baseArc_eval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : baseArc.eval t = (t, 0) := by
  unfold PLArc.eval baseArc
  have h := plInterp_seg 1 (le_refl 1)
    (fun k : Fin 2 => if k.1 = 0 then ((0 : ℝ), (0 : ℝ)) else ((1 : ℝ), (0 : ℝ)))
    ⟨0, by omega⟩ t ht.1 ht.2
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, div_one] at h
  rw [h]; ext <;> simp

noncomputable def baseStage : Stage 0 :=
  let hrad := baseArc.exists_tube_radius (1 / (2 : ℝ) ^ (0 + 4)) (by positivity)
  { arc := baseArc
    r := hrad.choose
    hr := hrad.choose_spec.1
    h_inj := hrad.choose_spec.2.1
    h_diam := hrad.choose_spec.2.2.1
    h_seg_denom := hrad.choose_spec.2.2.2.1
    h_box := by
      intro a b ha hab hb
      have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
      have hsnd : Prod.snd '' (baseArc.eval '' Icc a b) = {0} := by
        ext y; simp only [mem_image, mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [baseArc_eval t (hsub ht)]
        · rintro rfl; exact ⟨baseArc.eval a, ⟨a, ⟨le_refl a, hab⟩, rfl⟩, by rw [baseArc_eval a (hsub ⟨le_refl a, hab⟩)]⟩
      have hfst : Prod.fst '' (baseArc.eval '' Icc a b) = Icc a b := by
        ext x; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [baseArc_eval t (hsub ht)]; exact ht
        · intro hx; exact ⟨baseArc.eval x, ⟨x, hx, rfl⟩, by rw [baseArc_eval x (hsub hx)]⟩
      have hH : boxHeight (baseArc.eval '' Icc a b) = 0 := by
        unfold boxHeight; rw [hsnd]; simp
      have hW : 0 ≤ boxWidth (baseArc.eval '' Icc a b) := by
        unfold boxWidth; rw [hfst, csSup_Icc hab, csInf_Icc hab]; linarith
      have hc0 : (1 / 2 - 1 / (2 : ℝ) ^ (0 + 2)) = 1 / 4 := by norm_num
      rw [hH, hc0]; linarith
    h_left := by rw [baseArc_eval 0 ⟨le_refl 0, by norm_num⟩]; norm_num
    h_right := by rw [baseArc_eval 1 ⟨by norm_num, le_refl 1⟩]; norm_num
    h_ball := hrad.choose_spec.2.2.2.2.2 }

-- Inductive step: construct Stage (n + 1) from Stage n with transition properties
structure StageStep (n : ℕ) (S : Stage n) where
  next : Stage (n + 1)
  N : ℕ
  hN : 1 ≤ N
  h_sub : next.tubeSet ⊆ S.tubeSet
  h_approx : ∀ p : ↥next.tubeSet,
    dist p.1 (S.arc.eval (crookedMap N hN (next.proj p))) ≤ 1 / (2 : ℝ) ^ (n + 4)
  h_lip : ∀ t1 t2 : ℝ, t1 ∈ Icc (0 : ℝ) 1 → t2 ∈ Icc (0 : ℝ) 1 →
    dist (S.arc.eval t1) (S.arc.eval t2) ≤ ((N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 5) * |t1 - t2|

lemma box_step_algebra {H_next W_next H W cn δ err : ℝ}
    (hH : H_next ≤ H + err) (hW : W ≤ W_next + err)
    (hS : H ≤ cn * W) (herr : err ≤ δ * W)
    (hW0 : 0 ≤ W) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 32)
    (hcn : cn ≤ 1 / 2) (hcn1 : 0 ≤ cn + 4 * δ) :
    H_next ≤ (cn + 4 * δ) * W_next := by
  have h1 : H_next ≤ (cn + δ) * W := by
    have : cn * W + δ * W = (cn + δ) * W := by ring
    linarith
  have h2 : (cn + δ) * W ≤ (cn + 4 * δ) * ((1 - δ) * W) := by
    have hdiff : (cn + 4 * δ) * ((1 - δ) * W) - (cn + δ) * W = δ * (3 - cn - 4 * δ) * W := by ring
    have hnn : 0 ≤ δ * (3 - cn - 4 * δ) * W :=
      mul_nonneg (mul_nonneg hδ0.le (by linarith)) hW0
    linarith
  have h3 : (cn + 4 * δ) * ((1 - δ) * W) ≤ (cn + 4 * δ) * W_next := by
    have hw1 : (1 - δ) * W ≤ W_next := by
      have : W - δ * W = (1 - δ) * W := by ring
      linarith
    exact mul_le_mul_of_nonneg_left hw1 hcn1
  exact h1.trans (h2.trans h3)

set_option maxHeartbeats 4000000 in
lemma exists_nextStage (n : ℕ) (S : Stage n) : Nonempty (StageStep n S) := by
  have hm := S.arc.hm
  have hmpos : (0 : ℝ) < (S.arc.m : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Lipschitz bound on S.arc.eval and S.arc.miterField
  obtain ⟨Lx1, hLx1, hLx1_lip⟩ := plInterp_real_lipschitz S.arc.m S.arc.hm (fun k => (S.arc.pts k).1)
  obtain ⟨Ly1, hLy1, hLy1_lip⟩ := plInterp_real_lipschitz S.arc.m S.arc.hm (fun k => (S.arc.pts k).2)
  let L_eval := Lx1 + Ly1
  have hL_eval_lip : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      dist (S.arc.eval a) (S.arc.eval b) ≤ L_eval * |a - b| := by
    intro a b ha hb
    unfold PLArc.eval
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 := hLx1_lip a b ha hb
    have h2 := hLy1_lip a b ha hb
    rw [← plInterp_fst, ← plInterp_fst] at h1
    rw [← plInterp_snd, ← plInterp_snd] at h2
    exact max_le
      (h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [L_eval]; linarith) (abs_nonneg _)))
      (h2.trans (mul_le_mul_of_nonneg_right (by dsimp only [L_eval]; linarith) (abs_nonneg _)))
  obtain ⟨LBx, hLBx, hLBx_lip⟩ := plInterp_real_lipschitz S.arc.m S.arc.hm (fun k => (S.arc.miterVec k).1)
  obtain ⟨LBy, hLBy, hLBy_lip⟩ := plInterp_real_lipschitz S.arc.m S.arc.hm (fun k => (S.arc.miterVec k).2)
  let L_B := 2 * (LBx + LBy)
  have hLB_nonneg : 0 ≤ L_B := by positivity
  have hLB_lip : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      len (S.arc.miterField a - S.arc.miterField b) ≤ L_B * |a - b| := by
    intro a b ha hb
    have hd : dist (S.arc.miterField a) (S.arc.miterField b) ≤ (LBx + LBy) * |a - b| := by
      unfold PLArc.miterField
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 := hLBx_lip a b ha hb
      have h2 := hLBy_lip a b ha hb
      rw [← plInterp_fst, ← plInterp_fst] at h1
      rw [← plInterp_snd, ← plInterp_snd] at h2
      exact max_le
        (h1.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
        (h2.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
    calc len (S.arc.miterField a - S.arc.miterField b)
        ≤ 2 * dist (S.arc.miterField a) (S.arc.miterField b) := len_sub_le_two_dist _ _
      _ ≤ 2 * ((LBx + LBy) * |a - b|) := by linarith
      _ = L_B * |a - b| := by ring
  -- Step 2: Choose k ≥ 1 so N = k * S.arc.m - 2 is large enough
  let kNat : ℕ := max (10 * (n + 1) + 3) (Nat.ceil ((L_eval + 1) * (2 : ℝ) ^ (n + 5)) + 1)
  have hk_ge3 : 3 ≤ kNat := le_trans (by omega) (le_max_left _ _)
  let N : ℕ := kNat * S.arc.m - 2
  have hkm_ge3 : 3 ≤ kNat * S.arc.m := by nlinarith [S.arc.hm]
  have hN : 1 ≤ N := by omega
  have hN_ge : 10 * (n + 1) ≤ N := by
    have : 10 * (n + 1) + 3 ≤ kNat := le_max_left _ _
    have : kNat ≤ kNat * S.arc.m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hN2_eq : N + 2 = kNat * S.arc.m := by omega
  have hN2_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
  have hkpos : (0 : ℝ) < (kNat : ℝ) := by positivity
  have hN2_cast : ((N + 2 : ℕ) : ℝ) = (kNat : ℝ) * (S.arc.m : ℝ) := by exact_mod_cast hN2_eq
  have hL_eval_step : L_eval / ((N + 2 : ℕ) : ℝ) ≤ 1 / (2 : ℝ) ^ (n + 5) := by
    rw [div_le_div_iff₀ hN2_pos (by positivity)]
    have hk_ceil : (L_eval + 1) * (2 : ℝ) ^ (n + 5) ≤ (kNat : ℝ) := by
      have h1 : (Nat.ceil ((L_eval + 1) * (2 : ℝ) ^ (n + 5)) : ℝ) ≤ (kNat : ℝ) :=
        Nat.cast_le.mpr (le_trans (Nat.le_succ _) (le_max_right _ _))
      exact (Nat.le_ceil _).trans h1
    have hm1 : (1 : ℝ) ≤ (S.arc.m : ℝ) := by exact_mod_cast S.arc.hm
    rw [hN2_cast]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 5)]
  let g := crookedMap N hN
  let M := (crookedList N).length - 1
  have hM : 1 ≤ M := by have := crookedList_length_ge_two N hN; omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 3: Oscillation lower bounds κ (for S.arc.eval.1) and β (for g)
  have hκ_ex := plInterp_osc_ge S.arc.m S.arc.hm (fun j => (S.arc.pts j).1) S.arc.h_xne
  obtain ⟨κ, hκ_pos, hκ⟩ := hκ_ex
  have hβ_ex : ∃ β > 0, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      sSup (g '' Icc a b) - sInf (g '' Icc a b) ≥ β * (b - a) := by
    apply plInterp_osc_ge M hM (fun j => crookedPts N ⟨j.1, by have := crookedList_length_ge_two N hN; omega⟩)
    intro j
    unfold crookedPts
    have hstep := crookedList_unitStep N j.1 (by have := crookedList_length_ge_two N hN; omega)
    intro heq
    have hnum : (((crookedList N)[j.1 + 1]'(by have := crookedList_length_ge_two N hN; omega) + 1 : ℕ) : ℝ) =
        (((crookedList N)[j.1]'(by have := crookedList_length_ge_two N hN; omega) + 1 : ℕ) : ℝ) := by
      have := congr_arg (· * ((N + 2 : ℕ) : ℝ)) heq
      dsimp only at this
      rwa [div_mul_cancel₀ _ hN2_pos.ne', div_mul_cancel₀ _ hN2_pos.ne'] at this
    have hnat : (crookedList N)[j.1 + 1]'(by have := crookedList_length_ge_two N hN; omega) + 1 =
        (crookedList N)[j.1]'(by have := crookedList_length_ge_two N hN; omega) + 1 := by
      exact_mod_cast hnum
    omega
  obtain ⟨β, hβ_pos, hβ⟩ := hβ_ex
  -- Step 4: Minimum x-step of S.arc and interior ball radius
  have hne_m : (Finset.univ : Finset (Fin S.arc.m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let xMin := Finset.inf' Finset.univ hne_m (fun i => |(S.arc.pts ⟨i.1 + 1, by omega⟩).1 - (S.arc.pts ⟨i.1, by omega⟩).1|)
  have hxMin_pos : 0 < xMin := by
    rw [Finset.lt_inf'_iff]; intro i _; exact abs_pos.mpr (sub_ne_zero.mpr (S.arc.h_xne i))
  have hδt_lt : 1 / ((N + 2 : ℕ) : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hN2_pos (by norm_num)]
    have : (3 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ N + 2)
    linarith
  obtain ⟨ρ_ball, hρ_ball_pos, hρ_ball⟩ := S.h_ball (1 / ((N + 2 : ℕ) : ℝ)) (by positivity) hδt_lt
  -- Step 5: Choose ε > 0
  let C_E := 1 + S.arc.maxMiterLen + L_B * ((M : ℝ) / ((N + 2 : ℕ) : ℝ))
  have hCE_pos : 0 < C_E := by have := S.arc.maxMiterLen_pos; positivity
  let ε := min (S.r / 2)
    (min (1 / ((2 : ℝ) ^ (n + 5) * S.arc.maxMiterLen))
      (min ((1 / (2 : ℝ) ^ (n + 5)) * (κ * β) / (2 * C_E)) (xMin * (M : ℝ) / (4 * (kNat : ℝ) * C_E))))
  have hε_pos : 0 < ε := by have := S.hr; have := S.arc.maxMiterLen_pos; positivity
  have hε_r : ε ≤ S.r / 2 := min_le_left _ _
  have hε_end : ε * S.arc.maxMiterLen ≤ 1 / (2 : ℝ) ^ (n + 5) := by
    have h1 : ε ≤ 1 / ((2 : ℝ) ^ (n + 5) * S.arc.maxMiterLen) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by have := S.arc.maxMiterLen_pos; positivity)).mp h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hε_box : 2 * ε * C_E ≤ (1 / (2 : ℝ) ^ (n + 5)) * (κ * β) := by
    have h1 : ε ≤ (1 / (2 : ℝ) ^ (n + 5)) * (κ * β) / (2 * C_E) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hε_xne : ε * C_E / (M : ℝ) < xMin / (2 * (kNat : ℝ)) := by
    have h1 : ε ≤ xMin * (M : ℝ) / (4 * (kNat : ℝ) * C_E) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity)).mp h1
    rw [div_lt_div_iff₀ hMpos (by positivity)]
    nlinarith
  -- Step 6: Define nextPts and verify each step of g lies inside a single segment of S.arc
  let nextPts : Fin (M + 1) → ℝ × ℝ :=
    fun j => S.arc.tubeMap (g ((j : ℝ) / (M : ℝ)), ε * ((j : ℝ) / (M : ℝ)))
  -- Segment containment lemma for each step j of crookedList N
  have hstep_seg : ∀ j : Fin M,
      ∃ (i : Fin S.arc.m) (lam0 lam1 : ℝ),
        0 ≤ lam0 ∧ lam0 ≤ 1 ∧ 0 ≤ lam1 ∧ lam1 ≤ 1 ∧
        g ((j : ℝ) / (M : ℝ)) = ((i : ℝ) + lam0) / S.arc.m ∧
        g (((j.1 + 1 : ℕ) : ℝ) / (M : ℝ)) = ((i : ℝ) + lam1) / S.arc.m ∧
        |lam1 - lam0| = 1 / (kNat : ℝ) := by
    intro j
    have hg0 : g ((j : ℝ) / (M : ℝ)) = crookedPts N ⟨j.1, by omega⟩ :=
      plInterp_grid M hM (fun l => crookedPts N ⟨l.1, by omega⟩) ⟨j.1, by omega⟩
    have hg1 : g (((j.1 + 1 : ℕ) : ℝ) / (M : ℝ)) = crookedPts N ⟨j.1 + 1, by omega⟩ :=
      plInterp_grid M hM (fun l => crookedPts N ⟨l.1, by omega⟩) ⟨j.1 + 1, by omega⟩
    let a0 := (crookedList N)[j.1]'(by omega) + 1
    let a1 := (crookedList N)[j.1 + 1]'(by omega) + 1
    have ha0_le : a0 ≤ N + 1 := by
      have := crookedList_le N _ (List.getElem_mem (by omega : j.1 < (crookedList N).length)); omega
    have ha1_le : a1 ≤ N + 1 := by
      have := crookedList_le N _ (List.getElem_mem (by omega : j.1 + 1 < (crookedList N).length)); omega
    let amin := min a0 a1
    have hstep := crookedList_unitStep N j.1 (by omega)
    have hamin_lt : amin < kNat * S.arc.m := by omega
    let q := amin / kNat
    have hq_lt : q < S.arc.m := Nat.div_lt_of_lt_mul hamin_lt
    have hq_le0 : kNat * q ≤ a0 := by
      have h1 : kNat * q ≤ amin := Nat.mul_div_le amin kNat
      omega
    have hq_le1 : kNat * q ≤ a1 := by
      have h1 : kNat * q ≤ amin := Nat.mul_div_le amin kNat
      omega
    have hq_ge0 : a0 ≤ kNat * (q + 1) := by
      have h1 : amin < kNat * (q + 1) := by
        dsimp only [q]; rw [mul_add, mul_one, mul_comm kNat]
        exact Nat.lt_div_mul_add (a := amin) (b := kNat) (by omega)
      rcases hstep with hs | hs <;> omega
    have hq_ge1 : a1 ≤ kNat * (q + 1) := by
      have h1 : amin < kNat * (q + 1) := by
        dsimp only [q]; rw [mul_add, mul_one, mul_comm kNat]
        exact Nat.lt_div_mul_add (a := amin) (b := kNat) (by omega)
      rcases hstep with hs | hs <;> omega
    let lam0 := ((a0 : ℝ) - (kNat : ℝ) * (q : ℝ)) / (kNat : ℝ)
    let lam1 := ((a1 : ℝ) - (kNat : ℝ) * (q : ℝ)) / (kNat : ℝ)
    refine ⟨⟨q, hq_lt⟩, lam0, lam1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply div_nonneg _ hkpos.le
      have : (kNat : ℝ) * (q : ℝ) ≤ (a0 : ℝ) := by exact_mod_cast hq_le0
      linarith
    · rw [div_le_one hkpos]
      have : (a0 : ℝ) ≤ (kNat : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hq_ge0
      linarith
    · apply div_nonneg _ hkpos.le
      have : (kNat : ℝ) * (q : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast hq_le1
      linarith
    · rw [div_le_one hkpos]
      have : (a1 : ℝ) ≤ (kNat : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hq_ge1
      linarith
    · rw [hg0]; unfold crookedPts; rw [hN2_cast]
      change (a0 : ℝ) / ((kNat : ℝ) * (S.arc.m : ℝ)) = ((q : ℝ) + lam0) / (S.arc.m : ℝ)
      dsimp only [lam0]; field_simp [hkpos.ne', hmpos.ne']; ring
    · rw [hg1]; unfold crookedPts; rw [hN2_cast]
      change (a1 : ℝ) / ((kNat : ℝ) * (S.arc.m : ℝ)) = ((q : ℝ) + lam1) / (S.arc.m : ℝ)
      dsimp only [lam1]; field_simp [hkpos.ne', hmpos.ne']; ring
    · dsimp only [lam0, lam1]
      rw [← sub_div, abs_div, abs_of_pos hkpos]
      congr 1
      rcases hstep with hs | hs
      · have : (a1 : ℝ) = (a0 : ℝ) + 1 := by exact_mod_cast (by omega : a1 = a0 + 1)
        rw [show (a1 : ℝ) - (kNat : ℝ) * (q : ℝ) - ((a0 : ℝ) - (kNat : ℝ) * (q : ℝ)) = 1 by linarith, abs_one]
      · have : (a0 : ℝ) = (a1 : ℝ) + 1 := by exact_mod_cast (by omega : a0 = a1 + 1)
        rw [show (a1 : ℝ) - (kNat : ℝ) * (q : ℝ) - ((a0 : ℝ) - (kNat : ℝ) * (q : ℝ)) = -1 by linarith,
          abs_neg, abs_one]
  -- Step 7: Show plInterp M hM nextPts u = S.arc.tubeMap (t'(u), ε * u) with t'(u) in [1/(N+2), 1 - 1/(N+2)]
  have hnext_in_tube : ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ t' ∈ Icc (1 / ((N + 2 : ℕ) : ℝ)) (1 - 1 / ((N + 2 : ℕ) : ℝ)),
        plInterp M hM nextPts u = S.arc.tubeMap (t', ε * u) := by
    intro u hu
    let j := min (M - 1) ⌊u * (M : ℝ)⌋₊
    have hj_ge : (j : ℝ) / M ≤ u := by
      rw [div_le_iff₀ hMpos]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hu.1 (Nat.cast_nonneg _)))
    have hj_le : u ≤ ((j + 1 : ℕ) : ℝ) / M := by
      rw [le_div_iff₀ hMpos]
      by_cases h : ⌊u * M⌋₊ ≤ M - 1
      · have hj : j = ⌊u * M⌋₊ := min_eq_right h
        rw [hj]; push_cast; exact (Nat.lt_floor_add_one _).le
      · have hj : j = M - 1 := min_eq_left (by omega)
        rw [hj]
        have : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
        rw [this]; nlinarith [hu.2]
    let lam := u * M - j
    have hlam0 : 0 ≤ lam := by have := (div_le_iff₀ hMpos).mp hj_ge; linarith
    have hlam1 : lam ≤ 1 := by have := (le_div_iff₀ hMpos).mp hj_le; push_cast at this; linarith
    have hu_eq : u = ((j : ℝ) + lam) / M := by field_simp [hMpos.ne']; ring
    obtain ⟨i, lam0, lam1, hl00, hl01, hl10, hl11, hg0, hg1, _⟩ := hstep_seg ⟨j, by omega⟩
    dsimp only [Fin.val_mk] at hg0 hg1
    let s0 := ε * ((j : ℝ) / M)
    let s1 := ε * (((j + 1 : ℕ) : ℝ) / M)
    have hs0_abs : |s0| ≤ S.r := by
      rw [abs_of_nonneg (by positivity)]
      have hj1 : (j : ℝ) / M ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j ≤ M))
      nlinarith [S.hr]
    have hs1_abs : |s1| ≤ S.r := by
      rw [abs_of_nonneg (by positivity)]
      have hj1 : ((j + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j + 1 ≤ M))
      nlinarith [S.hr]
    let ci := dot (S.arc.miterVec ⟨i.1 + 1, by omega⟩ - S.arc.miterVec ⟨i.1, by omega⟩) (S.arc.unitDir i)
    let d0 := len (S.arc.segVec i) + s0 * ci
    let d1 := len (S.arc.segVec i) + s1 * ci
    have hd0_pos : 0 < d0 := by have := S.h_seg_denom i s0 hs0_abs; linarith [S.arc.segLen_pos i]
    have hd1_pos : 0 < d1 := by have := S.h_seg_denom i s1 hs1_abs; linarith [S.arc.segLen_pos i]
    have hs_lin : (1 - lam) * s0 + lam * s1 = ε * u := by
      dsimp only [s0, s1]; rw [hu_eq]; push_cast; ring
    let denom := (1 - lam) * d0 + lam * d1
    have hdenom_pos : 0 < denom := by
      dsimp only [denom]
      have h1 : 0 ≤ (1 - lam) * d0 := mul_nonneg (by linarith) hd0_pos.le
      have h2 : 0 ≤ lam * d1 := mul_nonneg hlam0 hd1_pos.le
      by_cases hl : lam = 0
      · rw [hl]; linarith
      · have h2p : 0 < lam * d1 := mul_pos (lt_of_le_of_ne hlam0 (Ne.symm hl)) hd1_pos
        linarith
    have hdenom_eq : denom = len (S.arc.segVec i) + (ε * u) * ci := by
      dsimp only [denom, d0, d1]
      calc (1 - lam) * (len (S.arc.segVec i) + s0 * ci) + lam * (len (S.arc.segVec i) + s1 * ci)
          = len (S.arc.segVec i) + ((1 - lam) * s0 + lam * s1) * ci := by ring
        _ = len (S.arc.segVec i) + (ε * u) * ci := by rw [hs_lin]
    let lam' := ((1 - lam) * d0 * lam0 + lam * d1 * lam1) / denom
    have hlam'_ge_min : min lam0 lam1 ≤ lam' := by
      rw [le_div_iff₀ hdenom_pos]
      dsimp only [denom]
      have h1 := mul_le_mul_of_nonneg_left (min_le_left lam0 lam1) (mul_nonneg (by linarith : 0 ≤ 1 - lam) hd0_pos.le)
      have h2 := mul_le_mul_of_nonneg_left (min_le_right lam0 lam1) (mul_nonneg hlam0 hd1_pos.le)
      linarith
    have hlam'_le_max : lam' ≤ max lam0 lam1 := by
      rw [div_le_iff₀ hdenom_pos]
      dsimp only [denom]
      have h1 := mul_le_mul_of_nonneg_left (le_max_left lam0 lam1) (mul_nonneg (by linarith : 0 ≤ 1 - lam) hd0_pos.le)
      have h2 := mul_le_mul_of_nonneg_left (le_max_right lam0 lam1) (mul_nonneg hlam0 hd1_pos.le)
      linarith
    have hlam'0 : 0 ≤ lam' := (le_min hl00 hl10).trans hlam'_ge_min
    have hlam'1 : lam' ≤ 1 := hlam'_le_max.trans (max_le hl01 hl11)
    let t' := ((i : ℝ) + lam') / S.arc.m
    have ht'_mem : t' ∈ Icc (1 / ((N + 2 : ℕ) : ℝ)) (1 - 1 / ((N + 2 : ℕ) : ℝ)) := by
      have hm0 : g ((j : ℝ) / M) ∈ _ := crookedMap_mem_Icc N hN ((j : ℝ) / M) ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j ≤ M))⟩
      have hm1 : g (((j + 1 : ℕ) : ℝ) / M) ∈ _ := crookedMap_mem_Icc N hN (((j + 1 : ℕ) : ℝ) / M) ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j + 1 ≤ M))⟩
      rw [hg0] at hm0; rw [hg1] at hm1
      have hsub_eq : ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) = 1 - 1 / ((N + 2 : ℕ) : ℝ) := by
        push_cast; field_simp [hN2_pos.ne']; ring
      rw [hsub_eq] at hm0 hm1
      constructor
      · have hmin : min (((i : ℝ) + lam0) / S.arc.m) (((i : ℝ) + lam1) / S.arc.m) ≤ t' := by
          dsimp only [t']
          rcases le_total lam0 lam1 with h | h
          · rw [min_eq_left (div_le_div_of_nonneg_right (by linarith) hmpos.le)]
            apply div_le_div_of_nonneg_right _ hmpos.le; linarith [min_eq_left h]
          · rw [min_eq_right (div_le_div_of_nonneg_right (by linarith) hmpos.le)]
            apply div_le_div_of_nonneg_right _ hmpos.le; linarith [min_eq_right h]
        exact (le_min hm0.1 hm1.1).trans hmin
      · have hmax : t' ≤ max (((i : ℝ) + lam0) / S.arc.m) (((i : ℝ) + lam1) / S.arc.m) := by
          dsimp only [t']
          rcases le_total lam0 lam1 with h | h
          · rw [max_eq_right (div_le_div_of_nonneg_right (by linarith) hmpos.le)]
            apply div_le_div_of_nonneg_right _ hmpos.le; linarith [max_eq_right h]
          · rw [max_eq_left (div_le_div_of_nonneg_right (by linarith) hmpos.le)]
            apply div_le_div_of_nonneg_right _ hmpos.le; linarith [max_eq_left h]
        exact hmax.trans (max_le hm0.2 hm1.2)
    refine ⟨t', ht'_mem, ?_⟩
    -- Prove plInterp M hM nextPts u = S.arc.tubeMap (t', ε * u) by orthonormal decomposition in (unitDir i, unitNorm i)
    let lhs := plInterp M hM nextPts u
    let rhs := S.arc.tubeMap (t', ε * u)
    have hlhs_eq : lhs = (1 - lam) • S.arc.tubeMap (((i : ℝ) + lam0) / S.arc.m, s0) +
        lam • S.arc.tubeMap (((i : ℝ) + lam1) / S.arc.m, s1) := by
      dsimp only [lhs]
      conv_lhs => rw [hu_eq]
      rw [plInterp_seg M hM nextPts ⟨j, by omega⟩ lam hlam0 hlam1]
      simp only [nextPts, hg0, hg1, s0, s1]
    have hdot_n : dot (lhs - rhs) (S.arc.unitNorm i) = 0 := by
      have h1 : dot (lhs - S.arc.pts ⟨i.1, by omega⟩) (S.arc.unitNorm i) = ε * u := by
        rw [hlhs_eq]
        have : (1 - lam) • S.arc.tubeMap (((i : ℝ) + lam0) / S.arc.m, s0) +
            lam • S.arc.tubeMap (((i : ℝ) + lam1) / S.arc.m, s1) - S.arc.pts ⟨i.1, by omega⟩ =
            (1 - lam) • (S.arc.tubeMap (((i : ℝ) + lam0) / S.arc.m, s0) - S.arc.pts ⟨i.1, by omega⟩) +
            lam • (S.arc.tubeMap (((i : ℝ) + lam1) / S.arc.m, s1) - S.arc.pts ⟨i.1, by omega⟩) := by
          ext <;> simp <;> ring
        rw [this, dot_add_left, dot_smul_left, dot_smul_left,
          S.arc.dot_tubeMap_unitNorm i lam0 s0 hl00 hl01,
          S.arc.dot_tubeMap_unitNorm i lam1 s1 hl10 hl11, hs_lin]
      have h2 : dot (rhs - S.arc.pts ⟨i.1, by omega⟩) (S.arc.unitNorm i) = ε * u :=
        S.arc.dot_tubeMap_unitNorm i lam' (ε * u) hlam'0 hlam'1
      have : lhs - rhs = (lhs - S.arc.pts ⟨i.1, by omega⟩) - (rhs - S.arc.pts ⟨i.1, by omega⟩) := by ext <;> simp
      rw [this, dot_sub_left, h1, h2, sub_self]
    have hdot_e : dot (lhs - rhs) (S.arc.unitDir i) = 0 := by
      have hseg_dot : ∀ (l s : ℝ), 0 ≤ l → l ≤ 1 →
          dot (S.arc.tubeMap (((i : ℝ) + l) / S.arc.m, s) - S.arc.pts ⟨i.1, by omega⟩ -
            s • S.arc.miterVec ⟨i.1, by omega⟩) (S.arc.unitDir i) =
            l * (len (S.arc.segVec i) + s * ci) := by
        intro l s hl0 hl1
        rw [S.arc.tubeMap_seg i l s hl0 hl1]
        have : (1 - l) • (S.arc.pts ⟨i.1, by omega⟩ + s • S.arc.miterVec ⟨i.1, by omega⟩) +
            l • (S.arc.pts ⟨i.1 + 1, by omega⟩ + s • S.arc.miterVec ⟨i.1 + 1, by omega⟩) -
            S.arc.pts ⟨i.1, by omega⟩ - s • S.arc.miterVec ⟨i.1, by omega⟩ =
            l • (S.arc.segVec i + s • (S.arc.miterVec ⟨i.1 + 1, by omega⟩ - S.arc.miterVec ⟨i.1, by omega⟩)) := by
          ext <;> simp [PLArc.segVec] <;> ring
        rw [this, dot_smul_left, dot_add_left, S.arc.dot_segVec_unitDir, dot_smul_left]
      have h1 : dot (lhs - S.arc.pts ⟨i.1, by omega⟩ - (ε * u) • S.arc.miterVec ⟨i.1, by omega⟩) (S.arc.unitDir i) =
          (1 - lam) * d0 * lam0 + lam * d1 * lam1 := by
        rw [hlhs_eq]
        have : (1 - lam) • S.arc.tubeMap (((i : ℝ) + lam0) / S.arc.m, s0) +
            lam • S.arc.tubeMap (((i : ℝ) + lam1) / S.arc.m, s1) - S.arc.pts ⟨i.1, by omega⟩ -
            (ε * u) • S.arc.miterVec ⟨i.1, by omega⟩ =
            (1 - lam) • (S.arc.tubeMap (((i : ℝ) + lam0) / S.arc.m, s0) - S.arc.pts ⟨i.1, by omega⟩ -
              s0 • S.arc.miterVec ⟨i.1, by omega⟩) +
            lam • (S.arc.tubeMap (((i : ℝ) + lam1) / S.arc.m, s1) - S.arc.pts ⟨i.1, by omega⟩ -
              s1 • S.arc.miterVec ⟨i.1, by omega⟩) := by
          rw [← hs_lin]; ext <;> simp <;> ring
        rw [this, dot_add_left, dot_smul_left, dot_smul_left,
          hseg_dot lam0 s0 hl00 hl01, hseg_dot lam1 s1 hl10 hl11]
        dsimp only [d0, d1]; ring
      have h2 : dot (rhs - S.arc.pts ⟨i.1, by omega⟩ - (ε * u) • S.arc.miterVec ⟨i.1, by omega⟩) (S.arc.unitDir i) =
          (1 - lam) * d0 * lam0 + lam * d1 * lam1 := by
        rw [hseg_dot lam' (ε * u) hlam'0 hlam'1, ← hdenom_eq]
        dsimp only [lam']; exact div_mul_cancel₀ _ hdenom_pos.ne'
      have : lhs - rhs = (lhs - S.arc.pts ⟨i.1, by omega⟩ - (ε * u) • S.arc.miterVec ⟨i.1, by omega⟩) -
          (rhs - S.arc.pts ⟨i.1, by omega⟩ - (ε * u) • S.arc.miterVec ⟨i.1, by omega⟩) := by ext <;> simp
      rw [this, dot_sub_left, h1, h2, sub_self]
    have hzero : lhs - rhs = 0 := by
      have hdec := decomp_orthonormal (S.arc.unitDir i) (lhs - rhs) (S.arc.normSq_unitDir i)
      rw [hdot_e, show rot90 (S.arc.unitDir i) = S.arc.unitNorm i from rfl, hdot_n] at hdec
      simpa using hdec
    exact sub_eq_zero.mp hzero
  -- Step 8: Error function E(u) = plInterp M hM nextPts u - S.arc.eval (g u) is (ε * C_E)-Lipschitz
  have hE_lip : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      dist (plInterp M hM nextPts a - S.arc.eval (g a))
           (plInterp M hM nextPts b - S.arc.eval (g b)) ≤ ε * C_E * |a - b| := by
    -- On each segment [j/M, (j+1)/M], E is linear!
    let ePts : Fin (M + 1) → ℝ × ℝ := fun j =>
      (ε * ((j : ℝ) / M)) • S.arc.miterField (g ((j : ℝ) / M))
    have hE_eq : ∀ u ∈ Icc (0 : ℝ) 1,
        plInterp M hM nextPts u - S.arc.eval (g u) = plInterp M hM ePts u := by
      intro u hu
      let j := min (M - 1) ⌊u * (M : ℝ)⌋₊
      have hj_ge : (j : ℝ) / M ≤ u := by
        rw [div_le_iff₀ hMpos]
        exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hu.1 (Nat.cast_nonneg _)))
      have hj_le : u ≤ ((j + 1 : ℕ) : ℝ) / M := by
        rw [le_div_iff₀ hMpos]
        by_cases h : ⌊u * M⌋₊ ≤ M - 1
        · have hj : j = ⌊u * M⌋₊ := min_eq_right h
          rw [hj]; push_cast; exact (Nat.lt_floor_add_one _).le
        · have hj : j = M - 1 := min_eq_left (by omega)
          rw [hj]
          have : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
          rw [this]; nlinarith [hu.2]
      let lam := u * M - j
      have hlam0 : 0 ≤ lam := by have := (div_le_iff₀ hMpos).mp hj_ge; linarith
      have hlam1 : lam ≤ 1 := by have := (le_div_iff₀ hMpos).mp hj_le; push_cast at this; linarith
      have hu_eq : u = ((j : ℝ) + lam) / M := by field_simp [hMpos.ne']; ring
      obtain ⟨i, lam0, lam1, hl00, hl01, hl10, hl11, hg0, hg1, _⟩ := hstep_seg ⟨j, by omega⟩
      dsimp only [Fin.val_mk] at hg0 hg1
      have hgu : g u = ((i : ℝ) + ((1 - lam) * lam0 + lam * lam1)) / S.arc.m := by
        have h1 : g u = (1 - lam) * g ((j : ℝ) / M) + lam * g (((j + 1 : ℕ) : ℝ) / M) := by
          unfold g crookedMap
          conv_lhs => rw [hu_eq]
          rw [plInterp_seg M hM (fun l => crookedPts N ⟨l.1, by omega⟩) ⟨j, by omega⟩ lam hlam0 hlam1]
          rw [plInterp_grid M hM (fun l => crookedPts N ⟨l.1, by omega⟩) ⟨j, by omega⟩,
            plInterp_grid M hM (fun l => crookedPts N ⟨l.1, by omega⟩) ⟨j + 1, by omega⟩]
          simp [smul_eq_mul]
        rw [h1, hg0, hg1]; ring
      have heval_lin : S.arc.eval (g u) =
          (1 - lam) • S.arc.eval (g ((j : ℝ) / M)) + lam • S.arc.eval (g (((j + 1 : ℕ) : ℝ) / M)) := by
        unfold PLArc.eval
        rw [hgu, hg0, hg1,
          plInterp_seg S.arc.m S.arc.hm S.arc.pts i ((1 - lam) * lam0 + lam * lam1) (by nlinarith) (by nlinarith),
          plInterp_seg S.arc.m S.arc.hm S.arc.pts i lam0 hl00 hl01,
          plInterp_seg S.arc.m S.arc.hm S.arc.pts i lam1 hl10 hl11]
        ext <;> simp <;> ring
      conv_lhs => rw [hu_eq]
      conv_rhs => rw [hu_eq]
      rw [plInterp_seg M hM nextPts ⟨j, by omega⟩ lam hlam0 hlam1,
        plInterp_seg M hM ePts ⟨j, by omega⟩ lam hlam0 hlam1,
        ← hu_eq, heval_lin]
      simp only [nextPts, ePts, PLArc.tubeMap]
      ext <;> simp <;> ring
    -- Now bound step size of ePts: len(ePts (j+1) - ePts j) ≤ ε * C_E / M
    have hePts_step : ∀ j : Fin M,
        len (ePts ⟨j.1 + 1, by omega⟩ - ePts ⟨j.1, by omega⟩) ≤ ε * C_E / (M : ℝ) := by
      intro j
      let t0 := g ((j : ℝ) / M)
      let t1 := g (((j.1 + 1 : ℕ) : ℝ) / M)
      have ht0 : t0 ∈ Icc (0 : ℝ) 1 := by
        have h := crookedMap_mem_Icc N hN ((j : ℝ) / M) ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j.1 ≤ M))⟩
        exact ⟨le_trans (by positivity) h.1, h.2.trans ((div_le_one hN2_pos).mpr (by exact_mod_cast (by omega : N + 1 ≤ N + 2)))⟩
      have ht1 : t1 ∈ Icc (0 : ℝ) 1 := by
        have h := crookedMap_mem_Icc N hN (((j.1 + 1 : ℕ) : ℝ) / M) ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j.1 + 1 ≤ M))⟩
        exact ⟨le_trans (by positivity) h.1, h.2.trans ((div_le_one hN2_pos).mpr (by exact_mod_cast (by omega : N + 1 ≤ N + 2)))⟩
      have htdiff : |t1 - t0| = 1 / ((N + 2 : ℕ) : ℝ) := by
        obtain ⟨i, lam0, lam1, _, _, _, _, hg0, hg1, hdl⟩ := hstep_seg j
        dsimp only [t0, t1]; rw [hg0, hg1]
        have : ((i : ℝ) + lam1) / S.arc.m - ((i : ℝ) + lam0) / S.arc.m = (lam1 - lam0) / S.arc.m := by ring
        rw [this, abs_div, abs_of_pos hmpos, hdl, hN2_cast]
        field_simp [hkpos.ne', hmpos.ne']
      have hdecomp : ePts ⟨j.1 + 1, by omega⟩ - ePts ⟨j.1, by omega⟩ =
          (ε / (M : ℝ)) • S.arc.miterField t1 +
          (ε * ((j : ℝ) / M)) • (S.arc.miterField t1 - S.arc.miterField t0) := by
        dsimp only [ePts, t0, t1]; ext <;> simp <;> push_cast <;> ring
      rw [hdecomp]
      have h1 : len ((ε / M) • S.arc.miterField t1) ≤ (ε / M) * S.arc.maxMiterLen := by
        rw [len_smul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (S.arc.len_miterField_le t1 ht1) (by positivity)
      have h2 : len ((ε * ((j : ℝ) / M)) • (S.arc.miterField t1 - S.arc.miterField t0)) ≤
          ε * (L_B / ((N + 2 : ℕ) : ℝ)) := by
        rw [len_smul, abs_of_nonneg (by positivity)]
        have hj1 : (j : ℝ) / M ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j.1 ≤ M))
        have hlip := hLB_lip t1 t0 ht1 ht0
        rw [htdiff] at hlip
        have : ε * ((j : ℝ) / M) ≤ ε := by nlinarith
        calc ε * ((j : ℝ) / M) * len (S.arc.miterField t1 - S.arc.miterField t0)
            ≤ ε * (L_B * (1 / ((N + 2 : ℕ) : ℝ))) :=
              mul_le_mul this hlip (len_nonneg _) hε_pos.le
          _ = ε * (L_B / ((N + 2 : ℕ) : ℝ)) := by ring
      calc len _ ≤ len ((ε / M) • S.arc.miterField t1) +
              len ((ε * ((j : ℝ) / M)) • (S.arc.miterField t1 - S.arc.miterField t0)) := len_add_le _ _
        _ ≤ (ε / M) * S.arc.maxMiterLen + ε * (L_B / ((N + 2 : ℕ) : ℝ)) := add_le_add h1 h2
        _ ≤ ε * C_E / (M : ℝ) := by
            dsimp only [C_E]
            have : ε * (1 + S.arc.maxMiterLen + L_B * ((M : ℝ) / ((N + 2 : ℕ) : ℝ))) / (M : ℝ) =
                (ε / M) + (ε / M) * S.arc.maxMiterLen + ε * (L_B / ((N + 2 : ℕ) : ℝ)) := by
              field_simp [hMpos.ne', hN2_pos.ne']
            rw [this]; linarith [div_pos hε_pos hMpos]
    -- Piece-by-piece Lipschitz bound on plInterp M hM ePts
    have hseg_lip : ∀ (j : Fin M) (x y : ℝ),
        x ∈ Icc ((j : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M) →
        y ∈ Icc ((j : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M) →
        dist (plInterp M hM ePts x) (plInterp M hM ePts y) ≤ ε * C_E * |x - y| := by
      intro j x y hx hy
      have hx0 : 0 ≤ x * M - j := by have := (div_le_iff₀ hMpos).mp hx.1; linarith
      have hx1 : x * M - j ≤ 1 := by have := (le_div_iff₀ hMpos).mp hx.2; push_cast at this; linarith
      have hy0 : 0 ≤ y * M - j := by have := (div_le_iff₀ hMpos).mp hy.1; linarith
      have hy1 : y * M - j ≤ 1 := by have := (le_div_iff₀ hMpos).mp hy.2; push_cast at this; linarith
      have hfx : plInterp M hM ePts x =
          (1 - (x * M - j)) • ePts ⟨j.1, by omega⟩ + (x * M - j) • ePts ⟨j.1 + 1, by omega⟩ := by
        have heq : x = ((j : ℝ) + (x * M - j)) / M := by field_simp [hMpos.ne']; ring
        conv_lhs => rw [heq]
        exact plInterp_seg M hM ePts j (x * M - j) hx0 hx1
      have hfy : plInterp M hM ePts y =
          (1 - (y * M - j)) • ePts ⟨j.1, by omega⟩ + (y * M - j) • ePts ⟨j.1 + 1, by omega⟩ := by
        have heq : y = ((j : ℝ) + (y * M - j)) / M := by field_simp [hMpos.ne']; ring
        conv_lhs => rw [heq]
        exact plInterp_seg M hM ePts j (y * M - j) hy0 hy1
      calc dist (plInterp M hM ePts x) (plInterp M hM ePts y)
          ≤ len (plInterp M hM ePts x - plInterp M hM ePts y) := dist_le_len_sub _ _
        _ = len (((x - y) * M) • (ePts ⟨j.1 + 1, by omega⟩ - ePts ⟨j.1, by omega⟩)) := by
            rw [hfx, hfy]; congr 1; ext <;> simp <;> ring
        _ = |(x - y) * M| * len (ePts ⟨j.1 + 1, by omega⟩ - ePts ⟨j.1, by omega⟩) := len_smul _ _
        _ ≤ |x - y| * M * (ε * C_E / M) := by
            rw [abs_mul, abs_of_pos hMpos]
            exact mul_le_mul_of_nonneg_left (hePts_step j) (by positivity)
        _ = ε * C_E * |x - y| := by field_simp [hMpos.ne']
    -- Glue across segments
    have hmono : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
        dist (plInterp M hM ePts b) (plInterp M hM ePts a) ≤ ε * C_E * (b - a) := by
      suffices ∀ k : ℕ, k ≤ M → ∀ a b, 0 ≤ a → a ≤ b → b ≤ (k : ℝ) / M →
          dist (plInterp M hM ePts b) (plInterp M hM ePts a) ≤ ε * C_E * (b - a) by
        intro a b ha hab hb
        exact this M (le_refl M) a b ha hab (by rwa [div_self hMpos.ne'])
      intro k hk
      induction k with
      | zero =>
        intro a b ha hab hb; simp only [Nat.cast_zero, zero_div] at hb
        have : a = b := by linarith
        subst this; simp
      | succ k ih =>
        intro a b ha hab hb
        let c : ℝ := (k : ℝ) / M
        by_cases hbc : b ≤ c
        · exact ih (by omega) a b ha hab hbc
        · push_neg at hbc
          by_cases hac : a ≤ c
          · have h1 := ih (by omega) a c ha hac (le_refl c)
            have h2 := hseg_lip ⟨k, by omega⟩ b c ⟨hbc.le, hb⟩ ⟨le_refl c, by
              apply div_le_div_of_nonneg_right _ hMpos.le; push_cast; linarith⟩
            rw [abs_of_nonneg (sub_nonneg.mpr hbc.le)] at h2
            calc dist (plInterp M hM ePts b) (plInterp M hM ePts a)
                ≤ dist (plInterp M hM ePts b) (plInterp M hM ePts c) +
                    dist (plInterp M hM ePts c) (plInterp M hM ePts a) := dist_triangle _ _ _
              _ ≤ ε * C_E * (b - c) + ε * C_E * (c - a) := add_le_add h2 h1
              _ = ε * C_E * (b - a) := by ring
          · push_neg at hac
            have h2 := hseg_lip ⟨k, by omega⟩ b a ⟨hbc.le, hb⟩ ⟨hac.le, hab.trans hb⟩
            rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h2
    intro a b ha hb
    rw [hE_eq a ha, hE_eq b hb]
    rcases le_total a b with hab | hba
    · rw [dist_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hmono a b ha.1 hab hb.2
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hmono b a hb.1 hba ha.2
  -- Step 9: Build nextArc : PLArc
  let nextArc : PLArc :=
    { m := M
      hm := hM
      pts := nextPts
      h_inj := by
        intro u1 hu1 u2 hu2 heq
        obtain ⟨t1', ht1', h1⟩ := hnext_in_tube u1 hu1
        obtain ⟨t2', ht2', h2⟩ := hnext_in_tube u2 hu2
        rw [h1, h2] at heq
        have ht1 : t1' ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ht1'.1, le_trans ht1'.2 (by linarith [div_pos one_pos hN2_pos])⟩
        have ht2 : t2' ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ht2'.1, le_trans ht2'.2 (by linarith [div_pos one_pos hN2_pos])⟩
        have hs1 : ε * u1 ∈ Icc (-S.r) S.r :=
          ⟨le_trans (by linarith [S.hr]) (mul_nonneg hε_pos.le hu1.1),
           le_trans (mul_le_of_le_one_right hε_pos.le hu1.2) (by linarith [S.hr, hε_r])⟩
        have hs2 : ε * u2 ∈ Icc (-S.r) S.r :=
          ⟨le_trans (by linarith [S.hr]) (mul_nonneg hε_pos.le hu2.1),
           le_trans (mul_le_of_le_one_right hε_pos.le hu2.2) (by linarith [S.hr, hε_r])⟩
        have hpair := S.h_inj ⟨ht1, hs1⟩ ⟨ht2, hs2⟩ heq
        have hεu : ε * u1 = ε * u2 := congr_arg Prod.snd hpair
        exact mul_left_cancel₀ hε_pos.ne' hεu
      h_xne := by
        intro j
        obtain ⟨i, lam0, lam1, hl00, hl01, hl10, hl11, hg0, hg1, hdl⟩ := hstep_seg j
        let u0 : ℝ := (j : ℝ) / M
        let u1 : ℝ := ((j.1 + 1 : ℕ) : ℝ) / M
        have hu0 : u0 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j.1 ≤ M))⟩
        have hu1 : u1 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j.1 + 1 ≤ M))⟩
        have hEd := hE_lip u1 u0 hu1 hu0
        have hu10 : |u1 - u0| = 1 / (M : ℝ) := by
          dsimp only [u0, u1]; push_cast
          rw [show ((j.1 : ℝ) + 1) / M - (j.1 : ℝ) / M = 1 / M by ring, abs_of_pos (by positivity)]
        rw [hu10] at hEd
        have hnext0 : plInterp M hM nextPts u0 = nextPts ⟨j.1, by omega⟩ :=
          plInterp_grid M hM nextPts ⟨j.1, by omega⟩
        have hnext1 : plInterp M hM nextPts u1 = nextPts ⟨j.1 + 1, by omega⟩ :=
          plInterp_grid M hM nextPts ⟨j.1 + 1, by omega⟩
        rw [hnext0, hnext1] at hEd
        have hEdx : |((nextPts ⟨j.1 + 1, by omega⟩).1 - (S.arc.eval (g u1)).1) -
            ((nextPts ⟨j.1, by omega⟩).1 - (S.arc.eval (g u0)).1)| ≤ ε * C_E / M := by
          have := (le_max_left _ _).trans hEd
          rw [Real.dist_eq] at this
          simpa [div_eq_mul_inv] using this
        have hgx : |(S.arc.eval (g u1)).1 - (S.arc.eval (g u0)).1| ≥ xMin / (kNat : ℝ) := by
          unfold PLArc.eval
          rw [hg0, hg1, plInterp_seg S.arc.m S.arc.hm S.arc.pts i lam0 hl00 hl01,
            plInterp_seg S.arc.m S.arc.hm S.arc.pts i lam1 hl10 hl11]
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          have hdiff : (1 - lam1) * (S.arc.pts ⟨i.1, by omega⟩).1 + lam1 * (S.arc.pts ⟨i.1 + 1, by omega⟩).1 -
              ((1 - lam0) * (S.arc.pts ⟨i.1, by omega⟩).1 + lam0 * (S.arc.pts ⟨i.1 + 1, by omega⟩).1) =
              (lam1 - lam0) * ((S.arc.pts ⟨i.1 + 1, by omega⟩).1 - (S.arc.pts ⟨i.1, by omega⟩).1) := by ring
          rw [hdiff, abs_mul, hdl]
          have hge : xMin ≤ |(S.arc.pts ⟨i.1 + 1, by omega⟩).1 - (S.arc.pts ⟨i.1, by omega⟩).1| :=
            Finset.inf'_le _ (Finset.mem_univ i)
          rw [one_div, ← div_eq_inv_mul]
          exact div_le_div_of_nonneg_right hge hkpos.le
        intro hEq
        have hzero : (nextPts ⟨j.1 + 1, by omega⟩).1 - (nextPts ⟨j.1, by omega⟩).1 = 0 := sub_eq_zero.mpr hEq
        have hrew : ((nextPts ⟨j.1 + 1, by omega⟩).1 - (S.arc.eval (g u1)).1) -
            ((nextPts ⟨j.1, by omega⟩).1 - (S.arc.eval (g u0)).1) =
            -((S.arc.eval (g u1)).1 - (S.arc.eval (g u0)).1) := by linarith
        rw [hrew, abs_neg] at hEdx
        have hx2 : xMin / (2 * (kNat : ℝ)) < xMin / (kNat : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hkpos]
          have hpos : 0 < xMin * (kNat : ℝ) := mul_pos hxMin_pos hkpos
          linarith
        linarith }
  -- Step 10: Choose tube radius r_{n+1} for nextArc
  let δMax := min (1 / (2 : ℝ) ^ (n + 1 + 4)) ρ_ball
  have hδMax_pos : 0 < δMax := by positivity
  have hrad := nextArc.exists_tube_radius δMax hδMax_pos
  let nextStage : Stage (n + 1) :=
    { arc := nextArc
      r := hrad.choose
      hr := hrad.choose_spec.1
      h_inj := hrad.choose_spec.2.1
      h_diam := fun t ht s hs =>
        (hrad.choose_spec.2.2.1 t ht s hs).trans (min_le_left _ _)
      h_seg_denom := hrad.choose_spec.2.2.2.1
      h_box := by
        intro a b ha hab hb
        -- Let [c, d] = g '' Icc a b
        have hg_cont : ContinuousOn g (Icc a b) :=
          (plInterp_continuousOn M hM _).mono (Icc_subset_Icc ha hb)
        have hg_comp : IsCompact (g '' Icc a b) := isCompact_Icc.image_of_continuousOn hg_cont
        have hg_conn : IsConnected (g '' Icc a b) := (isConnected_Icc hab).image _ hg_cont
        let c := sInf (g '' Icc a b)
        let d := sSup (g '' Icc a b)
        have hg_eq : g '' Icc a b = Icc c d := compact_connected_eq_Icc hg_comp hg_conn
        have hc0 : 0 ≤ c := by
          obtain ⟨u, hu, huc⟩ := hg_comp.sInf_mem hg_conn.nonempty
          have hm := crookedMap_mem_Icc N hN u (Icc_subset_Icc ha hb hu)
          linarith [hm.1, div_pos one_pos hN2_pos]
        have hd1 : d ≤ 1 := by
          obtain ⟨u, hu, hud⟩ := hg_comp.sSup_mem hg_conn.nonempty
          have hm := crookedMap_mem_Icc N hN u (Icc_subset_Icc ha hb hu)
          have h1 : ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one hN2_pos).mpr (by exact_mod_cast (by omega : N + 1 ≤ N + 2))
          linarith [hm.2]
        have hcd : c ≤ d := by
          have h := hβ a b ha hab hb
          have h0 : 0 ≤ β * (b - a) := mul_nonneg hβ_pos.le (sub_nonneg.mpr hab)
          linarith
        -- Compare nextArc.eval '' Icc a b with S.arc.eval '' Icc c d shifted by E(a)
        let E0 := nextArc.eval a - S.arc.eval (g a)
        have hK_comp : IsCompact (nextArc.eval '' Icc a b) :=
          isCompact_Icc.image_of_continuousOn ((plInterp_continuousOn M hM nextPts).mono (Icc_subset_Icc ha hb))
        have hL_comp : IsCompact ((fun p => p + E0) '' (S.arc.eval '' Icc c d)) :=
          (isCompact_Icc.image_of_continuousOn
            ((plInterp_continuousOn S.arc.m S.arc.hm S.arc.pts).mono (Icc_subset_Icc hc0 hd1))).image
            (continuous_id.add continuous_const)
        have hKL : ∀ p ∈ nextArc.eval '' Icc a b,
            ∃ q ∈ (fun p => p + E0) '' (S.arc.eval '' Icc c d), dist p q ≤ ε * C_E * (b - a) := by
          rintro _ ⟨u, hu, rfl⟩
          have hgu : g u ∈ Icc c d := by rw [← hg_eq]; exact mem_image_of_mem g hu
          refine ⟨S.arc.eval (g u) + E0, mem_image_of_mem _ (mem_image_of_mem _ hgu), ?_⟩
          have hd := hE_lip u a (Icc_subset_Icc ha hb hu) ⟨ha, hab.trans hb⟩
          have hrew : dist (nextArc.eval u) (S.arc.eval (g u) + E0) =
              dist (nextArc.eval u - S.arc.eval (g u)) (nextArc.eval a - S.arc.eval (g a)) := by
            simp only [Prod.dist_eq, Real.dist_eq, E0, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
            congr 1 <;> congr 1 <;> ring
          rw [hrew]
          have hua : |u - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
          exact hd.trans (mul_le_mul_of_nonneg_left hua (by positivity))
        have hLK : ∀ q ∈ (fun p => p + E0) '' (S.arc.eval '' Icc c d),
            ∃ p ∈ nextArc.eval '' Icc a b, dist q p ≤ ε * C_E * (b - a) := by
          rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          have ht' : t ∈ g '' Icc a b := by rwa [hg_eq]
          obtain ⟨u, hu, rfl⟩ := ht'
          refine ⟨nextArc.eval u, mem_image_of_mem _ hu, ?_⟩
          rw [dist_comm]
          have hd := hE_lip u a (Icc_subset_Icc ha hb hu) ⟨ha, hab.trans hb⟩
          have hrew : dist (nextArc.eval u) (S.arc.eval (g u) + E0) =
              dist (nextArc.eval u - S.arc.eval (g u)) (nextArc.eval a - S.arc.eval (g a)) := by
            simp only [Prod.dist_eq, Real.dist_eq, E0, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
            congr 1 <;> congr 1 <;> ring
          rw [hrew]
          have hua : |u - a| ≤ b - a := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
          exact hd.trans (mul_le_mul_of_nonneg_left hua (by positivity))
        -- Translation invariance of boxWidth and boxHeight
        have hW_trans : boxWidth ((fun p => p + E0) '' (S.arc.eval '' Icc c d)) =
            boxWidth (S.arc.eval '' Icc c d) := by
          unfold boxWidth
          have hf : Prod.fst '' ((fun p => p + E0) '' (S.arc.eval '' Icc c d)) =
              (fun x => x + E0.1) '' (Prod.fst '' (S.arc.eval '' Icc c d)) := by
            ext x; simp only [mem_image]
            constructor
            · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p + E0, ⟨p, hp, rfl⟩, rfl⟩
          rw [hf]
          have hcomp1 : IsCompact (Prod.fst '' (S.arc.eval '' Icc c d)) :=
            (isCompact_Icc.image_of_continuousOn
              ((plInterp_continuousOn S.arc.m S.arc.hm S.arc.pts).mono (Icc_subset_Icc hc0 hd1))).image continuous_fst
          have hne1 : (Prod.fst '' (S.arc.eval '' Icc c d)).Nonempty :=
            ⟨(S.arc.eval c).1, mem_image_of_mem _ (mem_image_of_mem _ ⟨le_refl c, hcd⟩)⟩
          have hsup : sSup ((fun x => x + E0.1) '' (Prod.fst '' (S.arc.eval '' Icc c d))) =
              sSup (Prod.fst '' (S.arc.eval '' Icc c d)) + E0.1 := by
            apply le_antisymm
            · apply csSup_le (hne1.image _)
              rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup hcomp1.bddAbove hx]
            · have := hcomp1.sSup_mem hne1
              exact le_csSup (hcomp1.image (continuous_id.add continuous_const)).bddAbove (mem_image_of_mem _ this)
          have hinf : sInf ((fun x => x + E0.1) '' (Prod.fst '' (S.arc.eval '' Icc c d))) =
              sInf (Prod.fst '' (S.arc.eval '' Icc c d)) + E0.1 := by
            apply le_antisymm
            · have := hcomp1.sInf_mem hne1
              exact csInf_le (hcomp1.image (continuous_id.add continuous_const)).bddBelow (mem_image_of_mem _ this)
            · apply le_csInf (hne1.image _)
              rintro _ ⟨x, hx, rfl⟩; linarith [csInf_le hcomp1.bddBelow hx]
          rw [hsup, hinf]; ring
        have hH_trans : boxHeight ((fun p => p + E0) '' (S.arc.eval '' Icc c d)) =
            boxHeight (S.arc.eval '' Icc c d) := by
          unfold boxHeight
          have hf : Prod.snd '' ((fun p => p + E0) '' (S.arc.eval '' Icc c d)) =
              (fun y => y + E0.2) '' (Prod.snd '' (S.arc.eval '' Icc c d)) := by
            ext y; simp only [mem_image]
            constructor
            · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p + E0, ⟨p, hp, rfl⟩, rfl⟩
          rw [hf]
          have hcomp1 : IsCompact (Prod.snd '' (S.arc.eval '' Icc c d)) :=
            (isCompact_Icc.image_of_continuousOn
              ((plInterp_continuousOn S.arc.m S.arc.hm S.arc.pts).mono (Icc_subset_Icc hc0 hd1))).image continuous_snd
          have hne1 : (Prod.snd '' (S.arc.eval '' Icc c d)).Nonempty :=
            ⟨(S.arc.eval c).2, mem_image_of_mem _ (mem_image_of_mem _ ⟨le_refl c, hcd⟩)⟩
          have hsup : sSup ((fun y => y + E0.2) '' (Prod.snd '' (S.arc.eval '' Icc c d))) =
              sSup (Prod.snd '' (S.arc.eval '' Icc c d)) + E0.2 := by
            apply le_antisymm
            · apply csSup_le (hne1.image _)
              rintro _ ⟨y, hy, rfl⟩; linarith [le_csSup hcomp1.bddAbove hy]
            · have := hcomp1.sSup_mem hne1
              exact le_csSup (hcomp1.image (continuous_id.add continuous_const)).bddAbove (mem_image_of_mem _ this)
          have hinf : sInf ((fun y => y + E0.2) '' (Prod.snd '' (S.arc.eval '' Icc c d))) =
              sInf (Prod.snd '' (S.arc.eval '' Icc c d)) + E0.2 := by
            apply le_antisymm
            · have := hcomp1.sInf_mem hne1
              exact csInf_le (hcomp1.image (continuous_id.add continuous_const)).bddBelow (mem_image_of_mem _ this)
            · apply le_csInf (hne1.image _)
              rintro _ ⟨y, hy, rfl⟩; linarith [csInf_le hcomp1.bddBelow hy]
          rw [hsup, hinf]; ring
        have hKne : (nextArc.eval '' Icc a b).Nonempty := ⟨nextArc.eval a, mem_image_of_mem _ ⟨le_refl a, hab⟩⟩
        have hLne : ((fun p => p + E0) '' (S.arc.eval '' Icc c d)).Nonempty :=
          ⟨S.arc.eval c + E0, mem_image_of_mem _ (mem_image_of_mem _ ⟨le_refl c, hcd⟩)⟩
        have hH_le : boxHeight (nextArc.eval '' Icc a b) ≤
            boxHeight (S.arc.eval '' Icc c d) + 2 * (ε * C_E * (b - a)) := by
          rw [← hH_trans]; exact boxHeight_le_add hK_comp hKne hL_comp hKL
        have hW_ge : boxWidth (S.arc.eval '' Icc c d) ≤
            boxWidth (nextArc.eval '' Icc a b) + 2 * (ε * C_E * (b - a)) := by
          rw [← hW_trans]; exact boxWidth_le_add hL_comp hLne hK_comp hLK
        have hW_osc : κ * β * (b - a) ≤ boxWidth (S.arc.eval '' Icc c d) := by
          have h1 := hκ c d hc0 hcd hd1
          have h2 := hβ a b ha hab hb
          have hfst_eq : Prod.fst '' (S.arc.eval '' Icc c d) =
              plInterp S.arc.m S.arc.hm (fun j => (S.arc.pts j).1) '' Icc c d := by
            ext x; simp only [mem_image]
            constructor
            · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, (plInterp_fst _ _ _ _).symm⟩
            · rintro ⟨t, ht, rfl⟩; exact ⟨S.arc.eval t, ⟨t, ht, rfl⟩, plInterp_fst _ _ _ _⟩
          calc κ * β * (b - a) = κ * (β * (b - a)) := by ring
            _ ≤ κ * (d - c) := mul_le_mul_of_nonneg_left h2 hκ_pos.le
            _ ≤ boxWidth (S.arc.eval '' Icc c d) := by unfold boxWidth; rw [hfst_eq]; exact h1
        have hS_box := S.h_box c d hc0 hcd hd1
        let W := boxWidth (S.arc.eval '' Icc c d)
        let δ := (1 : ℝ) / (2 : ℝ) ^ (n + 5)
        have hδ_pos : 0 < δ := by positivity
        have hδ_le : δ ≤ 1 / 32 := by
          dsimp only [δ]
          have : (32 : ℝ) ≤ (2 : ℝ) ^ (n + 5) := by
            calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
              _ ≤ (2 : ℝ) ^ (n + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
          exact one_div_le_one_div_of_le (by norm_num) this
        have herr : 2 * (ε * C_E * (b - a)) ≤ δ * W := by
          calc 2 * (ε * C_E * (b - a)) = (2 * ε * C_E) * (b - a) := by ring
            _ ≤ (δ * (κ * β)) * (b - a) := mul_le_mul_of_nonneg_right hε_box (sub_nonneg.mpr hab)
            _ = δ * (κ * β * (b - a)) := by ring
            _ ≤ δ * W := mul_le_mul_of_nonneg_left hW_osc hδ_pos.le
        have hpow1 : (1 : ℝ) / (2 : ℝ) ^ (n + 1 + 2) = 1 / (2 : ℝ) ^ (n + 2) - 4 * δ := by
          dsimp only [δ]
          have h1 : (2 : ℝ) ^ (n + 5) = 8 * (2 : ℝ) ^ (n + 2) := by
            rw [show n + 5 = (n + 2) + 3 by omega, pow_add]; ring
          have h2 : (2 : ℝ) ^ (n + 1 + 2) = 2 * (2 : ℝ) ^ (n + 2) := by
            rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_add]; ring
          rw [h1, h2]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
          field_simp [hpos.ne']; ring
        have hW_nonneg : 0 ≤ W :=
          le_trans (mul_nonneg (mul_nonneg hκ_pos.le hβ_pos.le) (sub_nonneg.mpr hab)) hW_osc
        have hcn_le : 1 / 2 - 1 / (2 : ℝ) ^ (n + 2) ≤ 1 / 2 := by
          have : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 2) := by positivity
          linarith
        have hcn1_nonneg : 0 ≤ (1 / 2 - 1 / (2 : ℝ) ^ (n + 2)) + 4 * δ := by
          have : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 1 + 2) := by
            calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
              _ ≤ (2 : ℝ) ^ (n + 1 + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          have : 1 / (2 : ℝ) ^ (n + 1 + 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
          linarith [hpow1]
        have htarget : 1 / 2 - 1 / (2 : ℝ) ^ (n + 1 + 2) = (1 / 2 - 1 / (2 : ℝ) ^ (n + 2)) + 4 * δ := by
          linarith [hpow1]
        rw [htarget]
        exact box_step_algebra hH_le hW_ge hS_box herr hW_nonneg hδ_pos hδ_le hcn_le hcn1_nonneg
      h_left := by
        have h0 : nextArc.eval 0 = S.arc.eval (1 / ((N + 2 : ℕ) : ℝ)) := by
          unfold PLArc.eval; rw [plInterp_zero]
          dsimp only [nextArc, nextPts]
          simp only [Nat.cast_zero, zero_div, mul_zero, PLArc.tubeMap, zero_smul, add_zero]
          congr 1
          unfold g crookedMap; rw [plInterp_zero]; unfold crookedPts
          simp [crookedList_head N]
        rw [h0]
        have hd := hL_eval_lip (1 / ((N + 2 : ℕ) : ℝ)) 0
          ⟨by positivity, (div_le_one hN2_pos).mpr (by exact_mod_cast (by omega : 1 ≤ N + 2))⟩
          ⟨le_refl 0, by norm_num⟩
        rw [sub_zero, abs_of_pos (by positivity), mul_one_div] at hd
        have hdx : |(S.arc.eval (1 / ((N + 2 : ℕ) : ℝ))).1 - (S.arc.eval 0).1| ≤ 1 / (2 : ℝ) ^ (n + 5) :=
          ((by rw [← Real.dist_eq]; exact le_max_left _ _ : _ ≤ dist _ _).trans hd).trans hL_eval_step
        have hpow : (1 : ℝ) / (2 : ℝ) ^ (n + 3) = 1 / (2 : ℝ) ^ (n + 1 + 3) + 1 / (2 : ℝ) ^ (n + 4) := by
          rw [show n + 1 + 3 = n + 4 by omega, show n + 4 = (n + 3) + 1 by omega, pow_add]
          have : (0 : ℝ) < (2 : ℝ) ^ (n + 3) := by positivity
          field_simp [this.ne']; ring
        have hpow2 : (1 : ℝ) / (2 : ℝ) ^ (n + 5) ≤ 1 / (2 : ℝ) ^ (n + 4) :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        linarith [(abs_le.mp hdx).2, S.h_left]
      h_right := by
        have h1 : nextArc.eval 1 = S.arc.tubeMap (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ), ε) := by
          unfold PLArc.eval; rw [plInterp_one]
          dsimp only [nextArc, nextPts]
          simp only [div_self hMpos.ne', mul_one]
          have hg1 : g 1 = ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) := by
            unfold g crookedMap; rw [plInterp_one]; unfold crookedPts
            simp [M, crookedList_last N]
          rw [hg1]
        rw [h1]
        have ht1 : ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hN2_pos).mpr (by exact_mod_cast (by omega : N + 1 ≤ N + 2))⟩
        have hd1 := S.arc.dist_tubeMap_eval _ ε ht1
        rw [abs_of_pos hε_pos] at hd1
        have hd2 := hL_eval_lip (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ)) 1 ht1 ⟨by norm_num, le_refl 1⟩
        have hsub : |((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) - 1| = 1 / ((N + 2 : ℕ) : ℝ) := by
          have : ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) - 1 = -(1 / ((N + 2 : ℕ) : ℝ)) := by
            push_cast; field_simp [hN2_pos.ne']; ring
          rw [this, abs_neg, abs_of_pos (by positivity)]
        rw [hsub, mul_one_div] at hd2
        have htri : dist (S.arc.tubeMap (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ), ε)) (S.arc.eval 1) ≤
            1 / (2 : ℝ) ^ (n + 4) := by
          have h12 := dist_triangle (S.arc.tubeMap (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ), ε))
            (S.arc.eval (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ))) (S.arc.eval 1)
          have hpow : (1 : ℝ) / (2 : ℝ) ^ (n + 5) + 1 / (2 : ℝ) ^ (n + 5) = 1 / (2 : ℝ) ^ (n + 4) := by
            rw [show n + 5 = (n + 4) + 1 by omega, pow_add]
            have : (0 : ℝ) < (2 : ℝ) ^ (n + 4) := by positivity
            field_simp [this.ne']; ring
          linarith [hd1.trans hε_end, hd2.trans hL_eval_step]
        have hdx : |(S.arc.tubeMap (((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ), ε)).1 - (S.arc.eval 1).1| ≤
            1 / (2 : ℝ) ^ (n + 4) :=
          (by rw [← Real.dist_eq]; exact le_max_left _ _ : _ ≤ dist _ _).trans htri
        have hpow : (1 : ℝ) / (2 : ℝ) ^ (n + 3) = 1 / (2 : ℝ) ^ (n + 1 + 3) + 1 / (2 : ℝ) ^ (n + 4) := by
          rw [show n + 1 + 3 = n + 4 by omega, show n + 4 = (n + 3) + 1 by omega, pow_add]
          have : (0 : ℝ) < (2 : ℝ) ^ (n + 3) := by positivity
          field_simp [this.ne']; ring
        linarith [(abs_le.mp hdx).1, S.h_right]
      h_ball := hrad.choose_spec.2.2.2.2.2 }
  have hsub : nextStage.tubeSet ⊆ S.tubeSet := by
    rintro p ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    obtain ⟨t', ht', heval⟩ := hnext_in_tube u hu
    have hd : dist (nextArc.tubeMap (u, s)) (nextArc.eval u) ≤ ρ_ball :=
      (hrad.choose_spec.2.2.1 u hu s hs).trans (min_le_right _ _)
    have hmem : nextArc.tubeMap (u, s) ∈ Metric.closedBall (S.arc.tubeMap (t', ε * u)) ρ_ball := by
      rw [Metric.mem_closedBall, ← heval]; exact hd
    have hsu : ε * u ∈ Icc (-(S.r / 2)) (S.r / 2) :=
      ⟨le_trans (by linarith [S.hr]) (mul_nonneg hε_pos.le hu.1),
       le_trans (mul_le_of_le_one_right hε_pos.le hu.2) hε_r⟩
    exact hρ_ball t' ht' (ε * u) hsu hmem
  refine ⟨
    { next := nextStage
      N := N
      hN := hN
      h_sub := hsub
      h_approx := by
        intro p
        let u := nextStage.proj p
        have hu : u ∈ Icc (0 : ℝ) 1 := nextStage.proj_mem_Icc p
        have hd1 : dist p.1 (nextArc.eval u) ≤ 1 / (2 : ℝ) ^ (n + 5) := nextStage.dist_eval_proj p
        have hd2 : dist (nextArc.eval u) (S.arc.eval (g u)) ≤ 1 / (2 : ℝ) ^ (n + 5) := by
          let j := min (M - 1) ⌊u * (M : ℝ)⌋₊
          have hj_ge : (j : ℝ) / M ≤ u := by
            rw [div_le_iff₀ hMpos]
            exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hu.1 (Nat.cast_nonneg _)))
          have hj_le : u ≤ ((j + 1 : ℕ) : ℝ) / M := by
            rw [le_div_iff₀ hMpos]
            by_cases h : ⌊u * M⌋₊ ≤ M - 1
            · have hj : j = ⌊u * M⌋₊ := min_eq_right h
              rw [hj]; push_cast; exact (Nat.lt_floor_add_one _).le
            · have hj : j = M - 1 := min_eq_left (by omega)
              rw [hj]
              have : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
              rw [this]; nlinarith [hu.2]
          let lam := u * M - j
          have hlam0 : 0 ≤ lam := by have := (div_le_iff₀ hMpos).mp hj_ge; linarith
          have hlam1 : lam ≤ 1 := by have := (le_div_iff₀ hMpos).mp hj_le; push_cast at this; linarith
          have hu_eq : u = ((j : ℝ) + lam) / M := by field_simp [hMpos.ne']; ring
          obtain ⟨i, lam0, lam1, hl00, hl01, hl10, hl11, hg0, hg1, _⟩ := hstep_seg ⟨j, by omega⟩
          dsimp only [Fin.val_mk] at hg0 hg1
          have hgu : g u = ((i : ℝ) + ((1 - lam) * lam0 + lam * lam1)) / S.arc.m := by
            have h1 : g u = (1 - lam) * g ((j : ℝ) / M) + lam * g (((j + 1 : ℕ) : ℝ) / M) := by
              unfold g crookedMap
              conv_lhs => rw [hu_eq]
              rw [plInterp_seg M hM (fun l => crookedPts N ⟨l.1, by omega⟩) ⟨j, by omega⟩ lam hlam0 hlam1]
              rw [plInterp_grid M hM (fun l => crookedPts N ⟨l.1, by omega⟩) ⟨j, by omega⟩,
                plInterp_grid M hM (fun l => crookedPts N ⟨l.1, by omega⟩) ⟨j + 1, by omega⟩]
              simp [smul_eq_mul]
            rw [h1, hg0, hg1]; ring
          have heval_lin : S.arc.eval (g u) =
              (1 - lam) • S.arc.eval (g ((j : ℝ) / M)) + lam • S.arc.eval (g (((j + 1 : ℕ) : ℝ) / M)) := by
            unfold PLArc.eval
            have hconv0 : 0 ≤ (1 - lam) * lam0 + lam * lam1 :=
              add_nonneg (mul_nonneg (by linarith) hl00) (mul_nonneg hlam0 hl10)
            have hconv1 : (1 - lam) * lam0 + lam * lam1 ≤ 1 := by
              have h1 := mul_le_of_le_one_right (by linarith : 0 ≤ 1 - lam) hl01
              have h2 := mul_le_of_le_one_right hlam0 hl11
              linarith
            rw [hgu, hg0, hg1,
              plInterp_seg S.arc.m S.arc.hm S.arc.pts i ((1 - lam) * lam0 + lam * lam1) hconv0 hconv1,
              plInterp_seg S.arc.m S.arc.hm S.arc.pts i lam0 hl00 hl01,
              plInterp_seg S.arc.m S.arc.hm S.arc.pts i lam1 hl10 hl11]
            ext <;> simp <;> ring
          have hdiff : nextArc.eval u - S.arc.eval (g u) =
              ((1 - lam) * (ε * ((j : ℝ) / M))) • S.arc.miterField (g ((j : ℝ) / M)) +
              (lam * (ε * (((j + 1 : ℕ) : ℝ) / M))) • S.arc.miterField (g (((j + 1 : ℕ) : ℝ) / M)) := by
            rw [heval_lin]
            have heval_next : nextArc.eval u =
                (1 - lam) • nextPts ⟨j, by omega⟩ + lam • nextPts ⟨j + 1, by omega⟩ := by
              dsimp only [nextArc, PLArc.eval]
              conv_lhs => rw [hu_eq]
              exact plInterp_seg M hM nextPts ⟨j, by omega⟩ lam hlam0 hlam1
            rw [heval_next]
            simp only [nextPts, PLArc.tubeMap]; ext <;> simp <;> ring
          have ht0 : g ((j : ℝ) / M) ∈ Icc (0 : ℝ) 1 := by
            have h := crookedMap_mem_Icc N hN ((j : ℝ) / M) ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j ≤ M))⟩
            exact ⟨le_trans (by positivity) h.1, h.2.trans ((div_le_one hN2_pos).mpr (by exact_mod_cast (by omega : N + 1 ≤ N + 2)))⟩
          have ht1 : g (((j + 1 : ℕ) : ℝ) / M) ∈ Icc (0 : ℝ) 1 := by
            have h := crookedMap_mem_Icc N hN (((j + 1 : ℕ) : ℝ) / M) ⟨by positivity, (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j + 1 ≤ M))⟩
            exact ⟨le_trans (by positivity) h.1, h.2.trans ((div_le_one hN2_pos).mpr (by exact_mod_cast (by omega : N + 1 ≤ N + 2)))⟩
          have hj0 : (j : ℝ) / M ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j ≤ M))
          have hj1 : ((j + 1 : ℕ) : ℝ) / M ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast (by omega : j + 1 ≤ M))
          have hlen : len (nextArc.eval u - S.arc.eval (g u)) ≤ ε * S.arc.maxMiterLen := by
            rw [hdiff]
            calc len _ ≤ len (((1 - lam) * (ε * ((j : ℝ) / M))) • S.arc.miterField (g ((j : ℝ) / M))) +
                    len ((lam * (ε * (((j + 1 : ℕ) : ℝ) / M))) • S.arc.miterField (g (((j + 1 : ℕ) : ℝ) / M))) :=
                  len_add_le _ _
              _ = (1 - lam) * (ε * ((j : ℝ) / M)) * len (S.arc.miterField (g ((j : ℝ) / M))) +
                  lam * (ε * (((j + 1 : ℕ) : ℝ) / M)) * len (S.arc.miterField (g (((j + 1 : ℕ) : ℝ) / M))) := by
                  rw [len_smul, len_smul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
              _ ≤ (1 - lam) * ε * S.arc.maxMiterLen + lam * ε * S.arc.maxMiterLen := by
                  have hml0 := S.arc.len_miterField_le _ ht0
                  have hml1 := S.arc.len_miterField_le _ ht1
                  have hterm0 : (1 - lam) * (ε * ((j : ℝ) / M)) * len (S.arc.miterField (g ((j : ℝ) / M))) ≤
                      (1 - lam) * ε * S.arc.maxMiterLen := by
                    have h1 : ε * ((j : ℝ) / M) ≤ ε := mul_le_of_le_one_right hε_pos.le hj0
                    have h2 : (1 - lam) * (ε * ((j : ℝ) / M)) ≤ (1 - lam) * ε :=
                      mul_le_mul_of_nonneg_left h1 (by linarith)
                    exact mul_le_mul h2 hml0 (len_nonneg _) (mul_nonneg (by linarith) hε_pos.le)
                  have hterm1 : lam * (ε * (((j + 1 : ℕ) : ℝ) / M)) * len (S.arc.miterField (g (((j + 1 : ℕ) : ℝ) / M))) ≤
                      lam * ε * S.arc.maxMiterLen := by
                    have h1 : ε * (((j + 1 : ℕ) : ℝ) / M) ≤ ε := mul_le_of_le_one_right hε_pos.le hj1
                    have h2 : lam * (ε * (((j + 1 : ℕ) : ℝ) / M)) ≤ lam * ε :=
                      mul_le_mul_of_nonneg_left h1 hlam0
                    exact mul_le_mul h2 hml1 (len_nonneg _) (mul_nonneg hlam0 hε_pos.le)
                  linarith
              _ = ε * S.arc.maxMiterLen := by ring
          exact ((dist_le_len_sub _ _).trans hlen).trans hε_end
        have hpow : (1 : ℝ) / (2 : ℝ) ^ (n + 5) + 1 / (2 : ℝ) ^ (n + 5) = 1 / (2 : ℝ) ^ (n + 4) := by
          rw [show n + 5 = (n + 4) + 1 by omega, pow_add]
          have : (0 : ℝ) < (2 : ℝ) ^ (n + 4) := by positivity
          field_simp [this.ne']; ring
        linarith [dist_triangle p.1 (nextArc.eval u) (S.arc.eval (g u))]
      h_lip := by
        intro t1 t2 ht1 ht2
        have h1 := hL_eval_lip t1 t2 ht1 ht2
        have h2 : L_eval ≤ ((N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 5) := by
          have := (div_le_div_iff₀ hN2_pos (by positivity)).mp hL_eval_step
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) }⟩

noncomputable def buildNextStage (n : ℕ) (S : Stage n) : StageStep n S :=
  Classical.choice (exists_nextStage n S)

/-! Section 7: The counterexample continuum and main disproof -/

noncomputable def stageSeq : (n : ℕ) → Stage n
  | 0 => baseStage
  | n + 1 => (buildNextStage n (stageSeq n)).next

noncomputable def stepSeq (n : ℕ) : StageStep n (stageSeq n) :=
  buildNextStage n (stageSeq n)

lemma stageSeq_succ (n : ℕ) : stageSeq (n + 1) = (stepSeq n).next := rfl

def counterC : Set (ℝ × ℝ) :=
  ⋂ n : ℕ, (stageSeq n).tubeSet

lemma tubeSet_anti : Antitone (fun n => (stageSeq n).tubeSet) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  exact (stepSeq n).h_sub

lemma counterC_isCompact : IsCompact counterC :=
  (stageSeq 0).isCompact_tubeSet.of_isClosed_subset
    (isClosed_iInter fun n => (stageSeq n).isCompact_tubeSet.isClosed)
    (iInter_subset _ 0)

lemma counterC_nonempty : counterC.Nonempty := by
  have hne : ∀ n, ((stageSeq n).tubeSet).Nonempty := fun n => (stageSeq n).isConnected_tubeSet.nonempty
  have h := (stageSeq 0).isCompact_tubeSet.inter_iInter_nonempty
    (fun n => (stageSeq n).tubeSet)
    (fun n => (stageSeq n).isCompact_tubeSet.isClosed)
    (fun s => by
      let m := s.sup id
      obtain ⟨p, hp⟩ := hne m
      refine ⟨p, tubeSet_anti (Nat.zero_le m) hp, ?_⟩
      simp only [mem_iInter]
      intro i hi
      exact tubeSet_anti (Finset.le_sup (f := id) hi) hp)
  obtain ⟨p, _, hp⟩ := h
  exact ⟨p, hp⟩

lemma counterC_isConnected : IsConnected counterC := by
  refine ⟨counterC_nonempty, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed counterC_isCompact.isClosed]
  intro A B hA hB hsub hdisj
  rcases normal_separation hA hB hdisj with ⟨U, V, hU, hV, hAU, hBV, hUV⟩
  have hcover : ∃ n, (stageSeq n).tubeSet ⊆ U ∪ V := by
    by_contra hall
    push_neg at hall
    have hcomp_compl : IsCompact ((stageSeq 0).tubeSet \ (U ∪ V)) :=
      (stageSeq 0).isCompact_tubeSet.diff (hU.union hV)
    have hne_inter := hcomp_compl.inter_iInter_nonempty
      (fun n => (stageSeq n).tubeSet)
      (fun n => (stageSeq n).isCompact_tubeSet.isClosed)
      (fun s => by
        let m := s.sup id
        obtain ⟨p, hp1, hp2⟩ := not_subset.mp (hall m)
        refine ⟨p, ⟨tubeSet_anti (Nat.zero_le m) hp1, hp2⟩, ?_⟩
        simp only [mem_iInter]
        intro i hi
        exact tubeSet_anti (Finset.le_sup (f := id) hi) hp1)
    obtain ⟨p, ⟨_, hp_not⟩, hpC⟩ := hne_inter
    exact hp_not ((union_subset_union hAU hBV) (hsub hpC))
  obtain ⟨n, hn⟩ := hcover
  have hlr : (stageSeq n).tubeSet ⊆ U ∨ (stageSeq n).tubeSet ⊆ V := by
    by_contra hneither
    push_neg at hneither
    obtain ⟨p, hp, hpU⟩ := not_subset.mp hneither.1
    obtain ⟨q, hq, hqV⟩ := not_subset.mp hneither.2
    have hpV : p ∈ V := (hn hp).resolve_left hpU
    have hqU : q ∈ U := (hn hq).resolve_right hqV
    obtain ⟨r, _, hrU, hrV⟩ := (stageSeq n).isConnected_tubeSet.isPreconnected U V hU hV hn
      ⟨q, hq, hqU⟩ ⟨p, hp, hpV⟩
    exact Set.disjoint_left.mp hUV hrU hrV
  rcases hlr with hU' | hV'
  · left
    intro p hp
    have hpU : p ∈ U := hU' (iInter_subset _ n hp)
    rcases hsub hp with hpA | hpB
    · exact hpA
    · exact (Set.disjoint_left.mp hUV hpU (hBV hpB)).elim
  · right
    intro p hp
    have hpV : p ∈ V := hV' (iInter_subset _ n hp)
    rcases hsub hp with hpA | hpB
    · exact (Set.disjoint_left.mp hUV (hAU hpA) hpV).elim
    · exact hpB

lemma counterC_nontrivial : counterC.Nontrivial := by
  have hleft : (counterC ∩ {p : ℝ × ℝ | p.1 ≤ 1 / 4}).Nonempty := by
    have hcomp : IsCompact ((stageSeq 0).tubeSet ∩ {p : ℝ × ℝ | p.1 ≤ 1 / 4}) :=
      (stageSeq 0).isCompact_tubeSet.inter_right (isClosed_le continuous_fst continuous_const)
    have h := hcomp.inter_iInter_nonempty
      (fun n => (stageSeq n).tubeSet)
      (fun n => (stageSeq n).isCompact_tubeSet.isClosed)
      (fun s => by
        let m := s.sup id
        let p := (stageSeq m).arc.eval 0
        have hp_mem : p ∈ (stageSeq m).tubeSet := (stageSeq m).eval_mem_tubeSet ⟨le_refl 0, by norm_num⟩
        have hp_le : p.1 ≤ 1 / 4 := by
          have := (stageSeq m).h_left
          have : (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 3) := by positivity
          linarith
        refine ⟨p, ⟨tubeSet_anti (Nat.zero_le m) hp_mem, hp_le⟩, ?_⟩
        simp only [mem_iInter]
        intro i hi
        exact tubeSet_anti (Finset.le_sup (f := id) hi) hp_mem)
    obtain ⟨p, ⟨_, hp_le⟩, hpC⟩ := h
    exact ⟨p, hpC, hp_le⟩
  have hright : (counterC ∩ {p : ℝ × ℝ | 3 / 4 ≤ p.1}).Nonempty := by
    have hcomp : IsCompact ((stageSeq 0).tubeSet ∩ {p : ℝ × ℝ | 3 / 4 ≤ p.1}) :=
      (stageSeq 0).isCompact_tubeSet.inter_right (isClosed_le continuous_const continuous_fst)
    have h := hcomp.inter_iInter_nonempty
      (fun n => (stageSeq n).tubeSet)
      (fun n => (stageSeq n).isCompact_tubeSet.isClosed)
      (fun s => by
        let m := s.sup id
        let p := (stageSeq m).arc.eval 1
        have hp_mem : p ∈ (stageSeq m).tubeSet := (stageSeq m).eval_mem_tubeSet ⟨by norm_num, le_refl 1⟩
        have hp_ge : 3 / 4 ≤ p.1 := by
          have := (stageSeq m).h_right
          have : (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 3) := by positivity
          linarith
        refine ⟨p, ⟨tubeSet_anti (Nat.zero_le m) hp_mem, hp_ge⟩, ?_⟩
        simp only [mem_iInter]
        intro i hi
        exact tubeSet_anti (Finset.le_sup (f := id) hi) hp_mem)
    obtain ⟨p, ⟨_, hp_ge⟩, hpC⟩ := h
    exact ⟨p, hpC, hp_ge⟩
  obtain ⟨p, hpC, hple⟩ := hleft
  obtain ⟨q, hqC, hqge⟩ := hright
  refine ⟨p, hpC, q, hqC, ?_⟩
  intro heq; subst heq; change p.1 ≤ 1 / 4 at hple; change 3 / 4 ≤ p.1 at hqge; linarith

lemma counterC_hereditarily_indecomposable : IsHereditarilyIndecomposable counterC := by
  intro K hKC hK A B hA hB hAK hBK hAB
  by_contra hneither
  push_neg at hneither
  obtain ⟨hAne, hBne⟩ := hneither
  have ha_ex : ∃ a ∈ K, a ∉ B := by
    by_contra hall; push_neg at hall
    exact hBne (Subset.antisymm hBK hall)
  have hb_ex : ∃ b ∈ K, b ∉ A := by
    by_contra hall; push_neg at hall
    exact hAne (Subset.antisymm hAK hall)
  obtain ⟨a, haK, haB⟩ := ha_ex
  obtain ⟨b, hbK, hbA⟩ := hb_ex
  have haA : a ∈ A := by
    rcases (hAB ▸ haK : a ∈ A ∪ B) with h | h
    · exact h
    · exact absurd h haB
  have hbB : b ∈ B := by
    rcases (hAB ▸ hbK : b ∈ A ∪ B) with h | h
    · exact absurd h hbA
    · exact h
  -- Positive distance from a to B and from b to A
  have hda : ∃ da > 0, ∀ y ∈ B, da ≤ dist a y := by
    obtain ⟨y, hy, hmin⟩ := hB.1.exists_isMinOn hB.2.nonempty (continuous_const.dist continuous_id).continuousOn
    refine ⟨dist a y, dist_pos.mpr (fun heq => haB (heq ▸ hy)), fun z hz => isMinOn_iff.mp hmin z hz⟩
  have hdb : ∃ db > 0, ∀ x ∈ A, db ≤ dist b x := by
    obtain ⟨x, hx, hmin⟩ := hA.1.exists_isMinOn hA.2.nonempty (continuous_const.dist continuous_id).continuousOn
    refine ⟨dist b x, dist_pos.mpr (fun heq => hbA (heq ▸ hx)), fun z hz => isMinOn_iff.mp hmin z hz⟩
  obtain ⟨da, hda_pos, hda_le⟩ := hda
  obtain ⟨db, hdb_pos, hdb_le⟩ := hdb
  let d0 := min da db
  have hd0_pos : 0 < d0 := lt_min hda_pos hdb_pos
  -- Pick m large enough that 10 / 2^(m + 4) < d0
  obtain ⟨m0, hm0⟩ := exists_nat_gt (10 / d0)
  have h10_lt : 10 / (2 : ℝ) ^ (m0 + 4) < d0 := by
    have hpow : (m0 : ℝ) < (2 : ℝ) ^ (m0 + 4) := by
      have h1 : m0 < 2 ^ (m0 + 4) := lt_of_lt_of_le (by omega : m0 < m0 + 4) (Nat.lt_two_pow_self.le)
      exact_mod_cast h1
    have h1 : 10 / d0 < (2 : ℝ) ^ (m0 + 4) := hm0.trans hpow
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hd0_pos).mp h1
    rwa [mul_comm]
  have h1_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (m0 + 4) := by positivity
  have h10 : 10 * (1 / (2 : ℝ) ^ (m0 + 4)) < d0 := by rw [mul_one_div]; exact h10_lt
  let st := stepSeq m0
  let Sm := stageSeq m0
  let Sm1 := stageSeq (m0 + 1)
  have hSm1_eq : Sm1 = st.next := rfl
  let g := crookedMap st.N st.hN
  have hN2_pos : (0 : ℝ) < ((st.N + 2 : ℕ) : ℝ) := by positivity
  -- Continuous projection π : Sm1.tubeSet → ℝ
  let π : ℝ × ℝ → ℝ := fun p => if hp : p ∈ Sm1.tubeSet then Sm1.proj ⟨p, hp⟩ else 0
  have hπ_cont : ContinuousOn π Sm1.tubeSet := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Sm1.tubeSet.domRestrict π = Sm1.proj := by ext ⟨x, hx⟩; simp [Set.domRestrict, π, hx]
    rw [this]; exact Sm1.proj_continuous
  have hA_sub : A ⊆ Sm1.tubeSet := fun p hp => iInter_subset _ (m0 + 1) (hKC (hAK hp))
  have hB_sub : B ⊆ Sm1.tubeSet := fun p hp => iInter_subset _ (m0 + 1) (hKC (hBK hp))
  have hK_sub : K ⊆ Sm1.tubeSet := fun p hp => iInter_subset _ (m0 + 1) (hKC hp)
  have happrox : ∀ p, (hp : p ∈ Sm1.tubeSet) →
      dist p (Sm.arc.eval (g (π p))) ≤ 1 / (2 : ℝ) ^ (m0 + 4) := by
    intro p hp
    have hπp : π p = st.next.proj ⟨p, hp⟩ := dif_pos hp
    rw [hπp]
    exact st.h_approx ⟨p, hp⟩
  have hg_mem : ∀ u ∈ Icc (0 : ℝ) 1, g u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    have h := crookedMap_mem_Icc st.N st.hN u hu
    exact ⟨le_trans (by positivity) h.1,
      h.2.trans ((div_le_one hN2_pos).mpr (by exact_mod_cast (by omega : st.N + 1 ≤ st.N + 2)))⟩
  -- Symmetric helper: assuming π x < π y with x ∈ X, y ∈ Y, X ∪ Y = K, dist(x, Y) ≥ d0, dist(y, X) ≥ d0
  have hcontra : ∀ (X Y : Set (ℝ × ℝ)) (x y : ℝ × ℝ),
      IsContinuum X → IsContinuum Y → X ⊆ K → Y ⊆ K → X ∪ Y = K →
      x ∈ X → y ∈ Y → (∀ z ∈ Y, d0 ≤ dist x z) → (∀ z ∈ X, d0 ≤ dist y z) →
      π x < π y → False := by
    intro X Y x y hX hY hXK hYK hXY hxX hyY hdx hdy hxy_lt
    have hx_mem : x ∈ Sm1.tubeSet := hK_sub (hXK hxX)
    have hy_mem : y ∈ Sm1.tubeSet := hK_sub (hYK hyY)
    have hu_mem : π x ∈ Icc (0 : ℝ) 1 := by
      have : π x = Sm1.proj ⟨x, hx_mem⟩ := dif_pos hx_mem
      rw [this]; exact Sm1.proj_mem_Icc _
    have hv_mem : π y ∈ Icc (0 : ℝ) 1 := by
      have : π y = Sm1.proj ⟨y, hy_mem⟩ := dif_pos hy_mem
      rw [this]; exact Sm1.proj_mem_Icc _
    have hdist_xy : d0 ≤ dist x y := hdx y hyY
    have hax := happrox x hx_mem
    have hay := happrox y hy_mem
    have hdist_g : 8 * (1 / (2 : ℝ) ^ (m0 + 4)) < dist (Sm.arc.eval (g (π x))) (Sm.arc.eval (g (π y))) := by
      have h1 := dist_triangle x (Sm.arc.eval (g (π x))) y
      have h2 := dist_triangle (Sm.arc.eval (g (π x))) (Sm.arc.eval (g (π y))) y
      rw [dist_comm (Sm.arc.eval (g (π y))) y] at h2
      linarith
    have hgap : 5 / ((st.N + 2 : ℕ) : ℝ) ≤ |g (π x) - g (π y)| := by
      have hlip := st.h_lip (g (π x)) (g (π y)) (hg_mem _ hu_mem) (hg_mem _ hv_mem)
      have hpow : (2 : ℝ) ^ (m0 + 5) = 2 * (2 : ℝ) ^ (m0 + 4) := by
        rw [show m0 + 5 = (m0 + 4) + 1 by omega, pow_add]; ring
      have h5_eq : (5 : ℝ) / (2 : ℝ) ^ (m0 + 5) = (5 / 2) * (1 / (2 : ℝ) ^ (m0 + 4)) := by
        rw [hpow]; ring
      have h5 : 5 / (2 : ℝ) ^ (m0 + 5) < dist (Sm.arc.eval (g (π x))) (Sm.arc.eval (g (π y))) := by
        rw [h5_eq]; linarith
      have hlt : 5 / (2 : ℝ) ^ (m0 + 5) < ((st.N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m0 + 5) * |g (π x) - g (π y)| :=
        h5.trans_le hlip
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (m0 + 5) := by positivity
      have hmul : 5 < ((st.N + 2 : ℕ) : ℝ) * |g (π x) - g (π y)| := by
        have := mul_lt_mul_of_pos_right hlt hpos
        field_simp [hpos.ne'] at this
        linarith
      exact (div_le_iff₀ hN2_pos).mpr (by linarith)
    obtain ⟨w1, w2, hw1, hw12, hw2, hgw1, hgw2⟩ :=
      crookedMap_crooked st.N st.hN (π x) (π y) hu_mem.1 hxy_lt hv_mem.2 hgap
    have hw1_mem : w1 ∈ Icc (0 : ℝ) 1 := ⟨hu_mem.1.trans hw1.le, hw12.le.trans (hw2.le.trans hv_mem.2)⟩
    have hw2_mem : w2 ∈ Icc (0 : ℝ) 1 := ⟨hu_mem.1.trans (hw1.le.trans hw12.le), hw2.le.trans hv_mem.2⟩
    -- w2 is in π '' K since π '' K is connected and contains π x and π y
    have hπK_conn : IsConnected (π '' K) := hK.2.image _ (hπ_cont.mono hK_sub)
    have hw2_in_K : w2 ∈ π '' K :=
      hπK_conn.isPreconnected.Icc_subset (mem_image_of_mem π (hXK hxX)) (mem_image_of_mem π (hYK hyY))
        ⟨hw1.le.trans hw12.le, hw2.le⟩
    obtain ⟨p2, hp2K, hp2_eq⟩ := hw2_in_K
    have hp2_close_x : dist x p2 < d0 := by
      have hp2a := happrox p2 (hK_sub hp2K)
      rw [hp2_eq] at hp2a
      have hglip := st.h_lip (g w2) (g (π x)) (hg_mem _ hw2_mem) (hg_mem _ hu_mem)
      have hgdist : dist (Sm.arc.eval (g w2)) (Sm.arc.eval (g (π x))) ≤ 1 / (2 : ℝ) ^ (m0 + 4) := by
        have h1 : ((st.N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m0 + 5) * |g w2 - g (π x)| ≤
            ((st.N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m0 + 5) * (2 / ((st.N + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hgw2 (by positivity)
        have h2 : ((st.N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m0 + 5) * (2 / ((st.N + 2 : ℕ) : ℝ)) =
            1 / (2 : ℝ) ^ (m0 + 4) := by
          rw [show m0 + 5 = (m0 + 4) + 1 by omega, pow_add]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (m0 + 4) := by positivity
          field_simp [hN2_pos.ne', hpos.ne']
        linarith
      have htri1 := dist_triangle x (Sm.arc.eval (g (π x))) p2
      have htri2 := dist_triangle (Sm.arc.eval (g (π x))) (Sm.arc.eval (g w2)) p2
      rw [dist_comm (Sm.arc.eval (g (π x))) (Sm.arc.eval (g w2)), dist_comm (Sm.arc.eval (g w2)) p2] at htri2
      linarith
    have hp2_not_Y : p2 ∉ Y := fun hp2Y => not_lt_of_ge (hdx p2 hp2Y) hp2_close_x
    have hp2_in_X : p2 ∈ X := by
      rcases (hXY ▸ hp2K : p2 ∈ X ∪ Y) with h | h
      · exact h
      · exact absurd h hp2_not_Y
    -- Since π '' X is connected and contains π x and π p2 = w2, w1 ∈ π '' X!
    have hπX_conn : IsConnected (π '' X) := hX.2.image _ (hπ_cont.mono (hXK.trans hK_sub))
    have hw1_in_X : w1 ∈ π '' X :=
      hπX_conn.isPreconnected.Icc_subset (mem_image_of_mem π hxX) (hp2_eq ▸ mem_image_of_mem π hp2_in_X)
        ⟨hw1.le, hw12.le⟩
    obtain ⟨q1, hq1X, hq1_eq⟩ := hw1_in_X
    have hq1_close_y : dist y q1 < d0 := by
      have hq1a := happrox q1 (hK_sub (hXK hq1X))
      rw [hq1_eq] at hq1a
      have hglip := st.h_lip (g w1) (g (π y)) (hg_mem _ hw1_mem) (hg_mem _ hv_mem)
      have hgdist : dist (Sm.arc.eval (g w1)) (Sm.arc.eval (g (π y))) ≤ 1 / (2 : ℝ) ^ (m0 + 4) := by
        have h1 : ((st.N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m0 + 5) * |g w1 - g (π y)| ≤
            ((st.N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m0 + 5) * (2 / ((st.N + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hgw1 (by positivity)
        have h2 : ((st.N + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m0 + 5) * (2 / ((st.N + 2 : ℕ) : ℝ)) =
            1 / (2 : ℝ) ^ (m0 + 4) := by
          rw [show m0 + 5 = (m0 + 4) + 1 by omega, pow_add]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (m0 + 4) := by positivity
          field_simp [hN2_pos.ne', hpos.ne']
        linarith
      have htri1 := dist_triangle y (Sm.arc.eval (g (π y))) q1
      have htri2 := dist_triangle (Sm.arc.eval (g (π y))) (Sm.arc.eval (g w1)) q1
      rw [dist_comm (Sm.arc.eval (g (π y))) (Sm.arc.eval (g w1)), dist_comm (Sm.arc.eval (g w1)) q1] at htri2
      linarith
    exact not_lt_of_ge (hdy q1 hq1X) hq1_close_y
  have hπab_ne : π a ≠ π b := by
    intro heq
    have ha1 := happrox a (hA_sub haA)
    have hb1 := happrox b (hB_sub hbB)
    rw [heq] at ha1
    have htri := dist_triangle a (Sm.arc.eval (g (π b))) b
    rw [dist_comm (Sm.arc.eval (g (π b))) b] at htri
    have hdab : d0 ≤ dist a b := (min_le_left da db).trans (hda_le b hbB)
    linarith
  rcases lt_or_gt_of_ne hπab_ne with hlt | hgt
  · exact hcontra A B a b hA hB hAK hBK hAB haA hbB
      (fun z hz => (min_le_left da db).trans (hda_le z hz))
      (fun z hz => (min_le_right da db).trans (hdb_le z hz)) hlt
  · exact hcontra B A b a hB hA hBK hAK (by rw [union_comm, hAB]) hbB haA
      (fun z hz => (min_le_right da db).trans (hdb_le z hz))
      (fun z hz => (min_le_left da db).trans (hda_le z hz)) hgt

lemma counterC_no_square_box :
    ∀ K ⊆ counterC, IsContinuum K → K.Nontrivial → boxWidth K ≠ boxHeight K := by
  intro K hKC hK hKnt
  -- First prove boxHeight K ≤ (1/2) * boxWidth K
  have hbox_le : boxHeight K ≤ (1 / 2) * boxWidth K := by
    by_contra hgt
    push_neg at hgt
    let gap := boxHeight K - (1 / 2) * boxWidth K
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    obtain ⟨n, hn⟩ := exists_nat_gt (3 / gap)
    have h3_lt : 3 / (2 : ℝ) ^ (n + 4) < gap := by
      have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 4) := by
        have h1 : n < 2 ^ (n + 4) := lt_of_lt_of_le (by omega : n < n + 4) (Nat.lt_two_pow_self.le)
        exact_mod_cast h1
      have h1 : 3 / gap < (2 : ℝ) ^ (n + 4) := hn.trans hpow
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hgap_pos).mp h1
      rwa [mul_comm]
    let Sn := stageSeq n
    let π : ℝ × ℝ → ℝ := fun p => if hp : p ∈ Sn.tubeSet then Sn.proj ⟨p, hp⟩ else 0
    have hπ_cont : ContinuousOn π Sn.tubeSet := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Sn.tubeSet.domRestrict π = Sn.proj := by ext ⟨x, hx⟩; simp [Set.domRestrict, π, hx]
      rw [this]; exact Sn.proj_continuous
    have hK_sub : K ⊆ Sn.tubeSet := fun p hp => iInter_subset _ n (hKC hp)
    have hI_comp : IsCompact (π '' K) := hK.1.image_of_continuousOn (hπ_cont.mono hK_sub)
    have hI_conn : IsConnected (π '' K) := hK.2.image _ (hπ_cont.mono hK_sub)
    let a := sInf (π '' K)
    let b := sSup (π '' K)
    have hI_eq : π '' K = Icc a b := compact_connected_eq_Icc hI_comp hI_conn
    have ha0 : 0 ≤ a := by
      obtain ⟨p, hpK, hpa⟩ := hI_comp.sInf_mem hI_conn.nonempty
      have : π p = Sn.proj ⟨p, hK_sub hpK⟩ := dif_pos (hK_sub hpK)
      dsimp only [a]; rw [← hpa, this]; exact (Sn.proj_mem_Icc _).1
    have hb1 : b ≤ 1 := by
      obtain ⟨p, hpK, hpb⟩ := hI_comp.sSup_mem hI_conn.nonempty
      have : π p = Sn.proj ⟨p, hK_sub hpK⟩ := dif_pos (hK_sub hpK)
      dsimp only [b]; rw [← hpb, this]; exact (Sn.proj_mem_Icc _).2
    have hab : a ≤ b := by
      obtain ⟨p, hpK⟩ := hK.2.nonempty
      have h1 : a ≤ π p := csInf_le hI_comp.bddBelow (mem_image_of_mem π hpK)
      have h2 : π p ≤ b := le_csSup hI_comp.bddAbove (mem_image_of_mem π hpK)
      linarith
    let L := Sn.arc.eval '' Icc a b
    have hL_comp : IsCompact L :=
      isCompact_Icc.image_of_continuousOn
        ((plInterp_continuousOn Sn.arc.m Sn.arc.hm Sn.arc.pts).mono (Icc_subset_Icc ha0 hb1))
    have hL_ne : L.Nonempty := ⟨Sn.arc.eval a, mem_image_of_mem _ ⟨le_refl a, hab⟩⟩
    have hKL : ∀ p ∈ K, ∃ q ∈ L, dist p q ≤ 1 / (2 : ℝ) ^ (n + 4) := by
      intro p hpK
      have ht : π p ∈ Icc a b := by rw [← hI_eq]; exact mem_image_of_mem π hpK
      refine ⟨Sn.arc.eval (π p), mem_image_of_mem _ ht, ?_⟩
      have hπp : π p = Sn.proj ⟨p, hK_sub hpK⟩ := dif_pos (hK_sub hpK)
      rw [hπp]; exact Sn.dist_eval_proj ⟨p, hK_sub hpK⟩
    have hLK : ∀ q ∈ L, ∃ p ∈ K, dist q p ≤ 1 / (2 : ℝ) ^ (n + 4) := by
      rintro _ ⟨t, ht, rfl⟩
      have ht' : t ∈ π '' K := by rwa [hI_eq]
      obtain ⟨p, hpK, rfl⟩ := ht'
      refine ⟨p, hpK, ?_⟩
      rw [dist_comm]
      have hπp : π p = Sn.proj ⟨p, hK_sub hpK⟩ := dif_pos (hK_sub hpK)
      rw [hπp]; exact Sn.dist_eval_proj ⟨p, hK_sub hpK⟩
    have hH := boxHeight_le_add hK.1 hK.2.nonempty hL_comp hKL
    have hW := boxWidth_le_add hL_comp hL_ne hK.1 hLK
    have hL_box := Sn.h_box a b ha0 hab hb1
    have hWL_nonneg : 0 ≤ boxWidth L := by
      unfold boxWidth
      have hcomp := hL_comp.image continuous_fst
      obtain ⟨p, hp⟩ := hL_ne
      have h1 := csInf_le hcomp.bddBelow (mem_image_of_mem Prod.fst hp)
      have h2 := le_csSup hcomp.bddAbove (mem_image_of_mem Prod.fst hp)
      linarith
    have hcn_le : 1 / 2 - 1 / (2 : ℝ) ^ (n + 2) ≤ 1 / 2 := by
      have : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 2) := by positivity
      linarith
    have hL_box' : boxHeight L ≤ (1 / 2) * boxWidth L := by
      change boxHeight L ≤ _ * boxWidth L at hL_box
      nlinarith
    have h3 : 3 * (1 / (2 : ℝ) ^ (n + 4)) < boxHeight K - (1 / 2) * boxWidth K := by
      rw [mul_one_div]; exact h3_lt
    linarith
  -- Now prove boxWidth K > 0 from K.Nontrivial
  obtain ⟨p, hpK, q, hqK, hpq⟩ := hKnt
  have hW_pos : 0 < boxWidth K := by
    have hcomp1 := hK.1.image continuous_fst
    have hcomp2 := hK.1.image continuous_snd
    have hW_ge : |p.1 - q.1| ≤ boxWidth K := by
      unfold boxWidth
      have hp1 := le_csSup hcomp1.bddAbove (mem_image_of_mem Prod.fst hpK)
      have hp2 := csInf_le hcomp1.bddBelow (mem_image_of_mem Prod.fst hpK)
      have hq1 := le_csSup hcomp1.bddAbove (mem_image_of_mem Prod.fst hqK)
      have hq2 := csInf_le hcomp1.bddBelow (mem_image_of_mem Prod.fst hqK)
      rw [abs_le]; constructor <;> linarith
    have hH_ge : |p.2 - q.2| ≤ boxHeight K := by
      unfold boxHeight
      have hp1 := le_csSup hcomp2.bddAbove (mem_image_of_mem Prod.snd hpK)
      have hp2 := csInf_le hcomp2.bddBelow (mem_image_of_mem Prod.snd hpK)
      have hq1 := le_csSup hcomp2.bddAbove (mem_image_of_mem Prod.snd hqK)
      have hq2 := csInf_le hcomp2.bddBelow (mem_image_of_mem Prod.snd hqK)
      rw [abs_le]; constructor <;> linarith
    by_cases hx : p.1 = q.1
    · have hy : p.2 ≠ q.2 := fun hy => hpq (Prod.ext hx hy)
      have hH_pos : 0 < boxHeight K := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hy)) hH_ge
      linarith
    · exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hx)) hW_ge
  linarith

end OMA.P_mo_446317

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446317.main) := by
  intro hmain
  obtain ⟨K, hKC, hK, hKnt, hsq⟩ :=
    hmain OMA.P_mo_446317.counterC
      ⟨OMA.P_mo_446317.counterC_isCompact, OMA.P_mo_446317.counterC_isConnected⟩
      OMA.P_mo_446317.counterC_nontrivial
      OMA.P_mo_446317.counterC_hereditarily_indecomposable
  exact OMA.P_mo_446317.counterC_no_square_box K hKC hK hKnt hsq

