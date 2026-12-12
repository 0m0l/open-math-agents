import OMAReductions.R_Erdos288_erdos_288_R1

namespace OMA.R_Erdos288_erdos_288_R1_H2_R1

open Finset

/-- Single-block estimate suggested by the unique term of highest 2-adic
order in the interval. Its power of two divides any clearing multiplier. -/
def H1 : Prop :=
  ∀ a b q x : ℕ, 1 ≤ a → a ≤ b → 0 < q →
    (q : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) = x → b + 1 - a ≤ 2 * q

/-- Eventually the attainable numerator residues contain no opposite pair. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ q : ℕ, Q < q → ∀ r s : ℕ,
    (∃ a b x : ℕ, 1 ≤ a ∧ a ≤ b ∧ ((q : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) = x ∧
      ∀ d z : ℕ, 0 < d → (d : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) = z → q ≤ d) ∧ r = x % q) →
    (∃ c e y : ℕ, 1 ≤ c ∧ c ≤ e ∧ ((q : ℚ) * (∑ m ∈ Finset.Icc c e, (m : ℚ)⁻¹) = y ∧
      ∀ d z : ℕ, 0 < d → (d : ℚ) * (∑ m ∈ Finset.Icc c e, (m : ℚ)⁻¹) = z → q ≤ d) ∧ s = y % q) → ¬ q ∣ r + s

lemma clearBlock (a b P : ℕ) (ha : 1 ≤ a)
    (hp : (∏ m ∈ Icc a b, m) ∣ P) :
    (P : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) = ↑(∑ m ∈ Icc a b, P / m) := by
  rw [mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun m hm => ?_
  have hd : m ∣ P := dvd_trans (dvd_prod_of_mem (fun i : ℕ => i) hm) hp
  have hm' : 0 < m := ha.trans (mem_Icc.mp hm).1
  rw [Nat.cast_div hd (by positivity : (m : ℚ) ≠ 0), div_eq_mul_inv]

lemma blockBounds (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 < (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) ∧ (a : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) ≤ ↑(b + 1 - a : ℕ) := by
  constructor
  · apply sum_pos
    · intro m hm
      have : 0 < m := ha.trans (mem_Icc.mp hm).1
      positivity
    · exact ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  rw [mul_sum]
  calc
    _ ≤ ∑ _m ∈ Icc a b, (1 : ℚ) := by
      refine sum_le_sum fun m hm => ?_
      have ham := (mem_Icc.mp hm).1
      have : 0 < m := ha.trans ham
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast ham
    _ = _ := by simp [Nat.card_Icc]

lemma endpoint (h : H1) (a b q x Q : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hq : 0 < q) (hle : q ≤ Q) (hx : (q : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) = x) :
    b ≤ Q * (2 * Q) + 2 * Q := by
  obtain ⟨hp, hu⟩ := blockBounds a b ha hab
  have xp : (0 : ℚ) < x := hx ▸ mul_pos (by positivity : (0 : ℚ) < q) hp
  have xo : (1 : ℚ) ≤ x := by exact_mod_cast (show 1 ≤ x by exact_mod_cast xp)
  have hk : (a : ℚ) ≤ (q : ℚ) * ↑(b + 1 - a : ℕ) := by
    calc
      _ ≤ (a : ℚ) * x := le_mul_of_one_le_right (by positivity) xo
      _ = (q : ℚ) * (a * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹)) := by rw [← hx]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have hk' : a ≤ q * (b + 1 - a) := by exact_mod_cast hk
  have hl := h a b q x ha hab hq hx
  have := hk'.trans (Nat.mul_le_mul hle (show b + 1 - a ≤ 2 * Q by omega))
  omega

lemma complement (u v : ℚ) (hv : 0 < v) (d y n : ℕ)
    (hs : u + v = n) (hy : (d : ℚ) * u = y) :
    (d : ℚ) * v = ↑(d * n - y : ℕ) := by
  have he : (y : ℚ) + d * v = ↑(d * n : ℕ) := by
    rw [← hy, ← mul_add, hs, Nat.cast_mul]
  have le : y ≤ d * n := by
    have ht : (y : ℚ) ≤ ↑(d * n : ℕ) := by rw [← he]; exact le_add_of_nonneg_right (by positivity)
    exact_mod_cast ht
  rw [Nat.cast_sub le, ← he]
  ring

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R1.H2 := by
  classical
  rintro h ⟨Q, hQ⟩
  refine ⟨Q * (2 * Q) + 2 * Q, ?_⟩
  intro a b c e ha hab hc hce _ P hd
  have pp : 0 < P := by
    unfold P
    exact Nat.mul_pos (prod_pos fun m hm => ha.trans (mem_Icc.mp hm).1)
      (prod_pos fun m hm => hc.trans (mem_Icc.mp hm).1)
  have hu := clearBlock a b P ha (dvd_mul_right _ _)
  have hv := clearBlock c e P hc (dvd_mul_left _ _)
  obtain ⟨n, hn⟩ := hd
  have hs : (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) + (∑ m ∈ Finset.Icc c e, (m : ℚ)⁻¹) = n := by
    apply mul_left_cancel₀ (by positivity : (P : ℚ) ≠ 0)
    rw [mul_add, hu, hv, ← Nat.cast_add, hn, Nat.cast_mul]
  have ex : ∃ d : ℕ, 0 < d ∧ ∃ y : ℕ, (d : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) = y :=
    ⟨P, pp, _, hu⟩
  let q := Nat.find ex
  obtain ⟨hq, x, hx⟩ := Nat.find_spec ex
  change 0 < q at hq
  change (q : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) = x at hx
  let y := q * n - x
  have hy : (q : ℚ) * (∑ m ∈ Finset.Icc c e, (m : ℚ)⁻¹) = y :=
    complement _ _ (blockBounds c e hc hce).1 q x n hs hx
  have rx : ((q : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) = x ∧
      ∀ d z : ℕ, 0 < d → (d : ℚ) * (∑ m ∈ Finset.Icc a b, (m : ℚ)⁻¹) = z → q ≤ d) :=
    ⟨hx, fun d z hd' hz => Nat.find_min' ex ⟨hd', z, hz⟩⟩
  have ry : ((q : ℚ) * (∑ m ∈ Finset.Icc c e, (m : ℚ)⁻¹) = y ∧
      ∀ d z : ℕ, 0 < d → (d : ℚ) * (∑ m ∈ Finset.Icc c e, (m : ℚ)⁻¹) = z → q ≤ d) := by
    refine ⟨hy, fun d z hd' hz => ?_⟩
    exact rx.2 d (d * n - z) hd' (complement _ _ (blockBounds a b ha hab).1 d z n
      (by rw [add_comm, hs]) hz)
  have eq : x + y = q * n := by
    have ht : (x : ℚ) + y = q * (n : ℚ) := by rw [← hx, ← hy, ← mul_add, hs]
    exact_mod_cast ht
  have le : q ≤ Q := by
    by_contra! lt
    apply hQ q lt (x % q) (y % q) ⟨a, b, x, ha, hab, rx, rfl⟩ ⟨c, e, y, hc, hce, ry, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod, eq, Nat.mul_mod_right]
  exact ⟨endpoint h a b q x Q ha hab hq le hx, endpoint h c e q y Q hc hce hq le hy⟩

end OMA.R_Erdos288_erdos_288_R1_H2_R1
