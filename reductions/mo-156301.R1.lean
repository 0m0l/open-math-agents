import OMAStatements.S_mo_156301

namespace OMA.R_mo_156301_R1

open Filter
open scoped Topology

/-- Lower discrepancy estimate for the normalized inverses on the base-(pq) grid. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  ∀ L t : ℕ, 0 < L → t ≤ (p * q) ^ L →
  let inv (n : ℕ) := (q ^ n) ^ ((p ^ n).totient - 1) % p ^ n
  let cell (i : ℕ) := (p * q) ^ L * inv (i + L) / p ^ (i + L)
  let below (N : ℕ) := (((Finset.range N).filter fun i => cell i < t).card : ℝ) / N
  ∀ x : ℝ, x < t / ((p * q : ℕ) : ℝ) ^ L → ∀ᶠ N in atTop, x < below N

/-- Upper discrepancy estimate for the normalized inverses on the base-(pq) grid. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
  ∀ L t : ℕ, 0 < L → t ≤ (p * q) ^ L →
  let inv (n : ℕ) := (q ^ n) ^ ((p ^ n).totient - 1) % p ^ n
  let cell (i : ℕ) := (p * q) ^ L * inv (i + L) / p ^ (i + L)
  let below (N : ℕ) := (((Finset.range N).filter fun i => cell i < t).card : ℝ) / N
  ∀ x : ℝ, t / ((p * q : ℕ) : ℝ) ^ L < x → ∀ᶠ N in atTop, below N < x

lemma encode_lt {b : ℕ} (hb : 1 < b) (L : ℕ) (w : Fin L → Fin b) :
    Nat.ofDigits b (List.ofFn fun j => (w j).val) < b ^ L := by
  have h : ∀ d ∈ List.ofFn (fun j => (w j).val), d < b := by
    intro d hd
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact (w j).isLt
  simpa using Nat.ofDigits_lt_base_pow_length hb h

lemma word_iff {b : ℕ} (hb : 0 < b) (L : ℕ) (w : Fin L → Fin b) {y : ℕ} (hy : y < b ^ L) :
    (∀ j : Fin L, y / b ^ j.val % b = (w j).val) ↔ y = Nat.ofDigits b (List.ofFn fun j => (w j).val) := by
  induction L generalizing y with
  | zero => simp at *
            omega
  | succ L ih =>
    have small : y / b < b ^ L := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using hy)
    have tail := ih (fun j => w j.succ) small
    rw [Fin.forall_fin_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      ← Nat.div_div_eq_div_mul, tail, List.ofFn_succ, Nat.ofDigits_cons]
    constructor
    · rintro ⟨low, high⟩
      rw [← low, ← high, Nat.mod_add_div]
    · intro h
      have split := (Nat.div_mod_unique hb).mpr ⟨h.symm, (w 0).isLt⟩
      exact ⟨split.2, split.1⟩

lemma residue_spec {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (n : ℕ) :
    let a := (q ^ n) ^ ((p ^ n).totient - 1) % p ^ n
    let r := q ^ n * a
    r < (p * q) ^ n ∧ Nat.ModEq (p ^ n) r 1 ∧
      Nat.ModEq (q ^ n) r 0 := by
  dsimp only
  have pp := pow_pos hp.pos n
  have qp := pow_pos hq.pos n
  have phi := Nat.totient_pos.mpr pp
  have euler := Nat.ModEq.pow_totient (Nat.coprime_pow_primes n n hq hp hne.symm)
  refine ⟨?_, ?_, Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)⟩
  · rw [mul_pow, mul_comm (p ^ n)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ pp) qp
  · have h := (Nat.mod_modEq ((q ^ n) ^ ((p ^ n).totient - 1)) (p ^ n)).mul_left (q ^ n)
    apply h.trans
    rw [← pow_succ', show (p ^ n).totient - 1 + 1 = (p ^ n).totient by omega]
    exact euler

lemma coherent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (r : ℕ → ℕ)
    (spec : ∀ n, r n < (p * q) ^ n ∧ Nat.ModEq (p ^ n) (r n) 1 ∧ Nat.ModEq (q ^ n) (r n) 0)
    {n m : ℕ} (h : n ≤ m) :
    r m % (p * q) ^ n = r n := by
  obtain ⟨lt, pn, qn⟩ := spec n
  obtain ⟨_, pm, qm⟩ := spec m
  have eq := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_pow_primes n n hp hq hne)).mp
    ⟨(pm.of_dvd (pow_dvd_pow _ h)).trans pn.symm, (qm.of_dvd (pow_dvd_pow _ h)).trans qn.symm⟩
  rw [← mul_pow] at eq
  exact Eq.trans eq (Nat.mod_eq_of_lt lt)

lemma cell_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : ℕ → ℕ) (L i : ℕ) :
    (q ^ (i + L) * a (i + L)) / (p * q) ^ i = (p * q) ^ L * a (i + L) / p ^ (i + L) := by
  let b := p * q
  have bp : 0 < b := Nat.mul_pos hp.pos hq.pos
  calc
    _ = ((q ^ (i + L) * a (i + L)) * b ^ L) / (b ^ i * b ^ L) :=
      (Nat.mul_div_mul_right _ _ (pow_pos bp L)).symm
    _ = (b ^ L * a (i + L) * q ^ (i + L)) / (p ^ (i + L) * q ^ (i + L)) := by
      rw [← pow_add, show b ^ (i + L) = p ^ (i + L) * q ^ (i + L) by exact mul_pow ..]
      ac_rfl
    _ = _ := Nat.mul_div_mul_right _ _ (pow_pos hq.pos _)

lemma word_cell {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (r : ℕ → ℕ)
    (spec : ∀ n, r n < (p * q) ^ n ∧ Nat.ModEq (p ^ n) (r n) 1 ∧ Nat.ModEq (q ^ n) (r n) 0)
    (L i : ℕ) (w : Fin L → Fin (p * q)) :
    (∀ j : Fin L, r (i + j.val + 1) / (p * q) ^ (i + j.val) % (p * q) = (w j).val) ↔
    r (i + L) / (p * q) ^ i = Nat.ofDigits (p * q) (List.ofFn fun j => (w j).val) := by
  let b := p * q
  have bp : 0 < b := Nat.mul_pos hp.pos hq.pos
  have size : r (i + L) / b ^ i < b ^ L := by
    apply (Nat.div_lt_iff_lt_mul (pow_pos bp i)).mpr
    rw [mul_comm, ← pow_add]
    exact (spec _).1
  rw [← word_iff bp L w size]
  apply forall_congr'
  intro j
  have h := coherent hp hq hne r spec (show i + j.val + 1 ≤ i + L by omega)
  change r (i + L) % b ^ (i + j.val + 1) = _ at h
  rw [← h, pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.div_div_eq_div_mul, ← pow_add]

lemma card_cell (f : ℕ → ℕ) (t N : ℕ) :
    ((Finset.range N).filter fun i => f i = t).card + ((Finset.range N).filter fun i => f i < t).card =
      ((Finset.range N).filter fun i => f i < t + 1).card := by
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · congr 1
    apply Finset.filter_congr
    intros
    omega
  · refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    simp only [Finset.mem_filter] at hi hj
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_156301.main := by
  intro lo hi p q hp hq hne
  let a (n : ℕ) := (q ^ n) ^ ((p ^ n).totient - 1) % p ^ n
  let r (n : ℕ) := q ^ n * a n
  have spec (n : ℕ) : r n < (p * q) ^ n ∧ Nat.ModEq (p ^ n) (r n) 1 ∧
      Nat.ModEq (q ^ n) (r n) 0 := residue_spec hp hq hne n
  refine ⟨r, spec, ?_⟩
  intro digit L hL w
  let b := p * q
  let t := Nat.ofDigits b (List.ofFn fun j => (w j).val)
  let cell (i : ℕ) := b ^ L * a (i + L) / p ^ (i + L)
  let below (z N : ℕ) := (((Finset.range N).filter (fun i => cell i < z)).card : ℝ) / N
  have big : 1 < b := by dsimp [b]; nlinarith [hp.two_le, hq.two_le]
  have small : t < b ^ L := encode_lt big L w
  have cdf (z : ℕ) (hz : z ≤ b ^ L) :
      Tendsto (below z) atTop (𝓝 ((z : ℝ) / (b : ℝ) ^ L)) :=
    tendsto_order.mpr ⟨lo p q hp hq hne L z hL hz, hi p q hp hq hne L z hL hz⟩
  have delta := (cdf (t + 1) small).sub (cdf t small.le)
  have eq (N : ℕ) :
      (((Finset.range N).filter fun i => ∀ j : Fin L,
        r (i + j.val + 1) / b ^ (i + j.val) % b = (w j).val).card : ℝ) / N =
        below (t + 1) N - below t N := by
    have block (i : ℕ) := (word_cell hp hq hne r spec L i w).trans
      (show r (i + L) / b ^ i = t ↔ cell i = t by rw [show r (i + L) / b ^ i = cell i from cell_eq hp hq a L i])
    rw [Finset.filter_congr (fun i _ => block i)]
    dsimp only [below]
    rw [← sub_div]
    congr 1
    have add := card_cell cell t N
    exact eq_sub_iff_add_eq.mpr (by exact_mod_cast add)
  convert delta using 1
  · funext N
    exact eq N
  · congr 1
    change 1 / (b : ℝ) ^ L = ((t + 1 : ℕ) : ℝ) / (b : ℝ) ^ L - (t : ℝ) / (b : ℝ) ^ L
    push_cast
    ring

end OMA.R_mo_156301_R1
