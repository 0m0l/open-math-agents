import OMAReductions.R_mse_158293_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Entropy route to the collision bound.

A residue modulo `2^L` is the same data as the parities of the next `L` terms together with one
free bit (`0` or `2` modulo `4`) at each even term. The invariant law with full entropy `log 2`
gives `2/3` of the entropy to the parities and `1/3` to the free bits.

`H1` : for most times the length `L` parity word is not much more frequent than `2^(-2L/3)`.
`H2` : for most times the residue class, given its parity word, is not much more frequent than
`2^(-L/3)`.

Each hypothesis allows a subexponential loss and a small exceptional set of times. Together they
force full entropy on every limit of the empirical residue laws. The conditional entropy of the
next binary digit decreases with the level and is at most `log 2`, so it equals `log 2` at every
level. Thus the digits are exactly balanced in the limit, every class modulo `2^L` has limiting
frequency at most `2 / 2^L`, and the normalized collision energy is bounded.
-/

namespace OMA.R_mse_158293_R1_H2_R2

open OMA.S_mse_158293 Filter Topology Finset

open scoped Classical in
/-- Parity words are rarely heavier than `2^(-(2/3-η)L)`. -/
def H1 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  (((range K).filter fun k =>
    (K : ℝ) < (2 : ℝ) ^ ((2 / 3 - η) * (L : ℝ)) *
      (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)).card : ℝ)
    ≤ η * K

open scoped Classical in
/-- Given the parity word, residue classes are rarely heavier than `2^(-(1/3-η)L)`. -/
def H2 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  (((range K).filter fun k =>
    (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ) <
      (2 : ℝ) ^ ((1 / 3 - η) * (L : ℝ)) *
        (((range K).filter fun j => u j % 2 ^ L = u k % 2 ^ L).card : ℝ)).card : ℝ)
    ≤ η * K

/-! ### The function `a log (c / a)` -/

private noncomputable def psi (a c : ℝ) : ℝ := a * Real.log c - a * Real.log a

lemma psi_zero (c : ℝ) : psi 0 c = 0 := by simp [psi]

lemma psi_tangent {a c x : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hx : 0 < x) :
    psi a c ≤ a * Real.log x + (c / x - a) := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [psi_zero]
    have : 0 ≤ c / x := div_nonneg hac hx.le
    linarith
  · have hc : 0 < c := ha'.trans_le hac
    have h := Real.log_le_sub_one_of_pos (show 0 < c / (a * x) by positivity)
    rw [Real.log_div hc.ne' (by positivity), Real.log_mul ha'.ne' hx.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h ha'.le
    have e : a * (c / (a * x) - 1) = c / x - a := by field_simp
    rw [e] at h2
    unfold psi
    linarith

lemma psi_mono {a c c' : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (h : c ≤ c') : psi a c ≤ psi a c' := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [psi_zero]
  · unfold psi
    have := mul_le_mul_of_nonneg_left (Real.log_le_log (ha'.trans_le hac) h) ha
    linarith

lemma psi_sum {ι : Type*} (s : Finset ι) (a c : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hac : ∀ i ∈ s, a i ≤ c i) :
    ∑ i ∈ s, psi (a i) (c i) ≤ psi (∑ i ∈ s, a i) (∑ i ∈ s, c i) := by
  have hA : 0 ≤ ∑ i ∈ s, a i := sum_nonneg ha
  have hAC : ∑ i ∈ s, a i ≤ ∑ i ∈ s, c i := sum_le_sum hac
  rcases hA.eq_or_lt with h0 | hpos
  · have hz := (sum_eq_zero_iff_of_nonneg ha).mp h0.symm
    rw [← h0, psi_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro i hi
    rw [hz i hi, psi_zero]
  · have hC := hpos.trans_le hAC
    set A := ∑ i ∈ s, a i with hAdef
    set D := ∑ i ∈ s, c i with hDdef
    calc
      _ ≤ ∑ i ∈ s, (a i * Real.log (D / A) + (c i / (D / A) - a i)) :=
        sum_le_sum fun i hi => psi_tangent (ha i hi) (hac i hi) (by positivity)
      _ = A * Real.log (D / A) + (D / (D / A) - A) := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div]
      _ = psi A D := by
        rw [Real.log_div hC.ne' hpos.ne']
        have : D / (D / A) = A := by field_simp
        rw [this]
        unfold psi
        ring

lemma psi_half {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (h : a * Real.log 2 + (c / 2 - a) ≤ psi a c) : a = c / 2 := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [psi_zero] at h
    linarith
  · have hc : 0 < c := ha'.trans_le hac
    by_contra hne
    have h1 : c / (a * 2) ≠ 1 := by
      intro e
      rw [div_eq_one_iff_eq (by positivity)] at e
      exact hne (by linarith)
    have h2 := Real.log_lt_sub_one_of_pos (show 0 < c / (a * 2) by positivity) h1
    rw [Real.log_div hc.ne' (by positivity), Real.log_mul ha'.ne' (by norm_num)] at h2
    have h3 := mul_lt_mul_of_pos_left h2 ha'
    have e : a * (c / (a * 2) - 1) = c / 2 - a := by field_simp
    rw [e] at h3
    unfold psi at h
    linarith

/-! ### Arithmetic of the map on residue classes -/

lemma branch (L v m : ℕ) (h : v % 4 = m % 4) :
    f v % 2 ^ (L + 1) = f m % 2 ^ (L + 1) ↔ v % 2 ^ (L + 2) = m % 2 ^ (L + 2) := by
  have key : (2 : ℤ) * ((f v : ℤ) - f m) = 3 * ((v : ℤ) - m) := by
    unfold f
    split_ifs <;> push_cast <;> omega
  have e1 := Nat.modEq_iff_dvd (n := 2 ^ (L + 1)) (a := f m) (b := f v)
  have e2 := Nat.modEq_iff_dvd (n := 2 ^ (L + 2)) (a := m) (b := v)
  have c : IsCoprime ((2 : ℤ) ^ (L + 2)) 3 := by
    apply IsCoprime.pow_left
    exact ⟨-1, 1, by norm_num⟩
  rw [eq_comm, eq_comm (a := v % _)]
  change Nat.ModEq _ _ _ ↔ Nat.ModEq _ _ _
  rw [e1, e2]
  push_cast
  constructor
  · intro hd
    have : (2 : ℤ) ^ (L + 2) ∣ 3 * ((v : ℤ) - m) := by
      rw [← key, pow_succ']
      exact mul_dvd_mul_left 2 hd
    exact c.dvd_of_dvd_mul_left this
  · intro hd
    have : (2 : ℤ) * 2 ^ (L + 1) ∣ 2 * ((f v : ℤ) - f m) := by
      rw [key, ← pow_succ']
      exact Dvd.dvd.mul_left hd 3
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp this

lemma mod_four {L v m : ℕ} (h : v % 2 ^ (L + 2) = m % 2 ^ (L + 2)) : v % 4 = m % 4 := by
  have d : 4 ∣ 2 ^ (L + 2) := ⟨2 ^ L, by rw [pow_add]; ring⟩
  exact Nat.ModEq.of_dvd d h

lemma f_congr {L v m : ℕ} (h : v % 2 ^ (L + 1) = m % 2 ^ (L + 1)) :
    f v % 2 ^ L = f m % 2 ^ L := by
  cases L with
  | zero => simp [Nat.mod_one]
  | succ L => exact (branch L v m (mod_four h)).mpr h

/-! ### Exactly invariant families of residue laws -/

/-- The properties of a limit of the empirical residue laws. -/
private structure Law (P : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ L y, 0 ≤ P L y
  total : ∀ L, ∑ y ∈ range (2 ^ L), P L y = 1
  split : ∀ L y, y < 2 ^ L → P (L + 1) y + P (L + 1) (y + 2 ^ L) = P L y
  inv : ∀ L y, y < 2 ^ L →
    P L y = ∑ m ∈ (range (2 ^ (L + 1))).filter (fun m => f m % 2 ^ L = y), P (L + 1) m

lemma sum_double (L : ℕ) (F : ℕ → ℝ) :
    ∑ m ∈ range (2 ^ (L + 1)), F m = ∑ y ∈ range (2 ^ L), (F y + F (y + 2 ^ L)) := by
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [Nat.add_comm (2 ^ L) y]

variable {P : ℕ → ℕ → ℝ}

private noncomputable def S (P : ℕ → ℕ → ℝ) (L : ℕ) : ℝ :=
  - ∑ y ∈ range (2 ^ L), P L y * Real.log (P L y)

private noncomputable def h (P : ℕ → ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑ m ∈ range (2 ^ (L + 1)), psi (P (L + 1) m) (P L (m % 2 ^ L))

lemma mod_low {L y : ℕ} (hy : y < 2 ^ L) : y % 2 ^ L = y ∧ (y + 2 ^ L) % 2 ^ L = y := by
  rw [Nat.add_mod_right]
  exact ⟨Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy⟩

lemma Law.child_le (hP : Law P) (L m : ℕ) (hm : m < 2 ^ (L + 1)) :
    P (L + 1) m ≤ P L (m % 2 ^ L) := by
  have h1 := hP.nonneg (L + 1)
  rcases Nat.lt_or_ge m (2 ^ L) with hl | hl
  · rw [Nat.mod_eq_of_lt hl]
    linarith [hP.split L m hl, h1 (m + 2 ^ L)]
  · obtain ⟨y, rfl⟩ : ∃ y, m = y + 2 ^ L := ⟨m - 2 ^ L, by omega⟩
    have hy : y < 2 ^ L := by rw [pow_succ] at hm; omega
    rw [(mod_low hy).2]
    linarith [hP.split L y hy, h1 y]

lemma Law.S_succ (hP : Law P) (L : ℕ) : S P (L + 1) = S P L + h P L := by
  have e : ∑ m ∈ range (2 ^ (L + 1)), P (L + 1) m * Real.log (P L (m % 2 ^ L)) =
      ∑ y ∈ range (2 ^ L), P L y * Real.log (P L y) := by
    rw [sum_double]
    apply sum_congr rfl
    intro y hy
    have hy := mem_range.mp hy
    rw [(mod_low hy).1, (mod_low hy).2, ← add_mul, hP.split L y hy]
  unfold S h psi
  rw [sum_sub_distrib, e]
  ring

/-- The conditional entropy of the next digit decreases with the level. -/
lemma Law.h_anti (hP : Law P) (L : ℕ) (hL : 1 ≤ L) : h P (L + 1) ≤ h P L := by
  have maps : ∀ m ∈ range (2 ^ (L + 1 + 1)), f m % 2 ^ (L + 1) ∈ range (2 ^ (L + 1)) :=
    fun m _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  unfold h
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro y hy
  have hy := mem_range.mp hy
  let s := (range (2 ^ (L + 1 + 1))).filter (fun m => f m % 2 ^ (L + 1) = y)
  have hs : ∀ m ∈ s, m < 2 ^ (L + 1 + 1) ∧ f m % 2 ^ (L + 1) = y := fun m hm => by
    simpa [s] using hm
  have low : ∑ m ∈ s, P (L + 1) (m % 2 ^ (L + 1)) ≤ P L (y % 2 ^ L) := by
    rw [hP.inv L (y % 2 ^ L) (Nat.mod_lt _ (by positivity))]
    have inj : Set.InjOn (fun m => m % 2 ^ (L + 1)) (s : Set ℕ) := by
      intro a ha b hb hab
      have ha := hs a ha
      have hb := hs b hb
      obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
      have h4 : a % 4 = b % 4 := mod_four hab
      have := (branch (j + 1) a b h4).mp (ha.2.trans hb.2.symm)
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
    rw [← sum_image (f := fun m => P (L + 1) m) inj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hz
      have hm := hs m hm
      rw [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      rw [f_congr (Nat.mod_mod m (2 ^ (L + 1))), ← hm.2]
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ L))).symm
    · intro i _ _
      exact hP.nonneg _ _
  have up := psi_sum s (fun m => P (L + 1 + 1) m) (fun m => P (L + 1) (m % 2 ^ (L + 1)))
    (fun m _ => hP.nonneg _ _) (fun m hm => hP.child_le (L + 1) m (hs m hm).1)
  have e : ∑ m ∈ s, P (L + 1 + 1) m = P (L + 1) y := (hP.inv (L + 1) y hy).symm
  rw [e] at up
  apply up.trans
  apply psi_mono (hP.nonneg _ _) _ low
  rw [← e]
  exact sum_le_sum fun m hm => hP.child_le (L + 1) m (hs m hm).1

lemma Law.h_le (hP : Law P) (L n : ℕ) (hL : 1 ≤ L) : h P (L + n) ≤ h P L := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (hP.h_anti (L + n) (by omega)).trans ih

lemma Law.S_le (hP : Law P) (L n : ℕ) (hL : 1 ≤ L) : S P (L + n) ≤ S P L + n * h P L := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := hP.S_succ (L + n)
    have b := hP.h_le L n hL
    rw [← Nat.add_assoc, a]
    push_cast
    linarith

/-- Full entropy rate. -/
private def Full (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, (1 - δ) * (L * Real.log 2) ≤ S P L

lemma Law.h_ge (hP : Law P) (hF : Full P) (L : ℕ) (hL : 1 ≤ L) : Real.log 2 ≤ h P L := by
  by_contra hlt
  push Not at hlt
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := Real.log 2 - h P L with hc
  have cpos : 0 < c := by linarith
  have ev := hF (c / (2 * Real.log 2)) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ev
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * S P L / c)
  let N := n + M
  have a := hM (L + N) (by omega)
  have b := hP.S_le L N hL
  have e : (1 - c / (2 * Real.log 2)) * (((L + N : ℕ) : ℝ) * Real.log 2) =
      ((L + N : ℕ) : ℝ) * (Real.log 2 - c / 2) := by field_simp
  rw [e] at a
  push_cast at a
  have hh : h P L = Real.log 2 - c := by rw [hc]; ring
  rw [hh] at b
  have hN : (n : ℝ) ≤ N := by exact_mod_cast Nat.le_add_right n M
  have h1 : 2 * S P L < n * c := (div_lt_iff₀ cpos).mp hn
  have h2 : (n : ℝ) * c ≤ N * c := mul_le_mul_of_nonneg_right hN cpos.le
  have hnn : 0 ≤ h P L := by
    unfold h
    apply sum_nonneg
    intro m hm
    have hm := mem_range.mp hm
    have := psi_mono (hP.nonneg (L + 1) m) le_rfl (hP.child_le L m hm)
    refine le_trans (le_of_eq ?_) this
    unfold psi
    ring
  have h3 : 0 ≤ (L : ℝ) * (Real.log 2 - c / 2) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    linarith
  nlinarith

/-- Full entropy forces exact balance of the next digit. -/
lemma Law.balance (hP : Law P) (hF : Full P) (L : ℕ) (hL : 1 ≤ L) (m : ℕ)
    (hm : m < 2 ^ (L + 1)) : P (L + 1) m = P L (m % 2 ^ L) / 2 := by
  have hh := hP.h_ge hF L hL
  have parent : ∑ m ∈ range (2 ^ (L + 1)), P L (m % 2 ^ L) = 2 := by
    rw [sum_double]
    calc
      _ = ∑ y ∈ range (2 ^ L), (P L y + P L y) := by
        apply sum_congr rfl
        intro y hy
        have hy := mem_range.mp hy
        rw [(mod_low hy).1, (mod_low hy).2]
      _ = 2 := by rw [sum_add_distrib, hP.total]; norm_num
  let g : ℕ → ℝ := fun m => P (L + 1) m * Real.log 2 + (P L (m % 2 ^ L) / 2 - P (L + 1) m) -
    psi (P (L + 1) m) (P L (m % 2 ^ L))
  have g0 : ∀ m ∈ range (2 ^ (L + 1)), 0 ≤ g m := fun m hm =>
    sub_nonneg.mpr (psi_tangent (hP.nonneg _ _) (hP.child_le L m (mem_range.mp hm)) two_pos)
  have gs : ∑ m ∈ range (2 ^ (L + 1)), g m = Real.log 2 - h P L := by
    simp only [g]
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, parent,
      hP.total]
    unfold h
    ring
  have gz : ∑ m ∈ range (2 ^ (L + 1)), g m = 0 :=
    le_antisymm (by rw [gs]; linarith) (sum_nonneg g0)
  have z := (sum_eq_zero_iff_of_nonneg g0).mp gz m (mem_range.mpr hm)
  apply psi_half (hP.nonneg _ _) (hP.child_le L m hm)
  simp only [g] at z
  linarith

lemma Law.le_one (hP : Law P) (L y : ℕ) (hy : y < 2 ^ L) : P L y ≤ 1 := by
  rw [← hP.total L]
  exact single_le_sum (f := fun y => P L y) (fun i _ => hP.nonneg L i) (mem_range.mpr hy)

lemma Law.bound (hP : Law P) (hF : Full P) (L : ℕ) (hL : 1 ≤ L) :
    ∀ y < 2 ^ L, P L y ≤ 2 / 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => intro y hy; simpa using hP.le_one 1 y hy
  | succ L hL ih =>
    intro y hy
    rw [hP.balance hF L hL y hy]
    have := ih (y % 2 ^ L) (Nat.mod_lt _ (by positivity))
    rw [pow_succ]
    rw [← div_div]
    linarith

/-! ### Empirical counts and their limits -/

private noncomputable def J (L y v : ℕ) : ℝ := if v % 2 ^ L = y then 1 else 0

private noncomputable def N (L y K : ℕ) : ℝ := ∑ k ∈ range K, J L y (u k)

lemma J_nonneg (L y v : ℕ) : 0 ≤ J L y v := by unfold J; split_ifs <;> norm_num
lemma J_le (L y v : ℕ) : J L y v ≤ 1 := by unfold J; split_ifs <;> norm_num

lemma N_card (L y K : ℕ) : N L y K = (((range K).filter fun k => u k % 2 ^ L = y).card : ℝ) := by
  unfold N J
  rw [Finset.sum_boole]

lemma N_nonneg (L y K : ℕ) : 0 ≤ N L y K := sum_nonneg fun _ _ => J_nonneg _ _ _

lemma N_le (L y K : ℕ) : N L y K ≤ K := by
  calc
    _ ≤ ∑ _k ∈ range K, (1 : ℝ) := sum_le_sum fun _ _ => J_le _ _ _
    _ = _ := by simp

lemma N_sum (L K : ℕ) (T : Finset ℕ) :
    ∑ y ∈ T, N L y K = (((range K).filter fun k => u k % 2 ^ L ∈ T).card : ℝ) := by
  unfold N J
  rw [sum_comm, ← Finset.sum_boole]
  apply sum_congr rfl
  intro k _
  rw [Finset.sum_ite_eq]

lemma N_total (L K : ℕ) : ∑ y ∈ range (2 ^ L), N L y K = K := by
  rw [N_sum, filter_true_of_mem, card_range]
  intro k _
  exact mem_range.mpr (Nat.mod_lt _ (by positivity))

lemma N_split (L y K : ℕ) (hy : y < 2 ^ L) :
    N (L + 1) y K + N (L + 1) (y + 2 ^ L) K = N L y K := by
  unfold N
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have pos : 0 < 2 ^ L := by positivity
  have hv := Nat.mod_pow_succ (b := 2) (k := L) (x := u k)
  have a1 := Nat.mod_lt (u k) pos
  unfold J
  rw [hv]
  rcases Nat.mod_two_eq_zero_or_one (u k / 2 ^ L) with b1 | b1 <;> rw [b1] <;>
    simp only [mul_zero, mul_one, add_zero] <;> split_ifs <;> first | omega | norm_num

lemma u_succ (k : ℕ) : u (k + 1) = f (u k) := Function.iterate_succ_apply' _ _ _

lemma N_inv (L y K : ℕ) :
    |N L y K - ∑ m ∈ (range (2 ^ (L + 1))).filter (fun m => f m % 2 ^ L = y), N (L + 1) m K|
      ≤ 1 := by
  have e : ∑ m ∈ (range (2 ^ (L + 1))).filter (fun m => f m % 2 ^ L = y), N (L + 1) m K =
      ∑ k ∈ range K, J L y (u (k + 1)) := by
    rw [N_sum, ← Finset.sum_boole]
    apply sum_congr rfl
    intro k _
    unfold J
    rw [u_succ]
    apply if_congr _ rfl rfl
    rw [mem_filter, mem_range, f_congr (Nat.mod_mod (u k) (2 ^ (L + 1)))]
    exact and_iff_right (Nat.mod_lt _ (by positivity))
  rw [e]
  have h1 := Finset.sum_range_succ (fun k => J L y (u k)) K
  have h2 := Finset.sum_range_succ' (fun k => J L y (u k)) K
  have a := J_nonneg L y (u K)
  have b := J_le L y (u K)
  have c := J_nonneg L y (u 0)
  have d := J_le L y (u 0)
  unfold N
  rw [abs_le]
  constructor <;> linarith

lemma exists_limit (F : Ultrafilter ℕ) : ∃ P : ℕ → ℕ → ℝ,
    ∀ L y, Tendsto (fun K : ℕ => N L y K / K) F (𝓝 (P L y)) := by
  have one (L y : ℕ) : ∃ p : ℝ, Tendsto (fun K : ℕ => N L y K / K) F (𝓝 p) := by
    have hm : ∀ K : ℕ, N L y K / K ∈ Set.Icc (0 : ℝ) 1 := fun K =>
      ⟨div_nonneg (N_nonneg _ _ _) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (N_le _ _ _) (Nat.cast_nonneg _)⟩
    obtain ⟨p, _, hp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds
      (F.map fun K : ℕ => N L y K / K) (by
        rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        exact Filter.univ_mem' hm)
    exact ⟨p, hp⟩
  choose P hP using one
  exact ⟨P, hP⟩

lemma limit_law (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop) (P : ℕ → ℕ → ℝ)
    (hP : ∀ L y, Tendsto (fun K : ℕ => N L y K / K) F (𝓝 (P L y))) : Law P where
  nonneg L y := ge_of_tendsto' (hP L y) fun K =>
    div_nonneg (N_nonneg _ _ _) (Nat.cast_nonneg _)
  total L := by
    have t := tendsto_finsetSum (range (2 ^ L)) fun y _ => hP L y
    apply tendsto_nhds_unique t
    apply tendsto_const_nhds.congr'
    filter_upwards [hF (eventually_gt_atTop 0)] with K hK
    rw [← sum_div, N_total]
    exact (div_self (by exact_mod_cast (show K ≠ 0 by exact Nat.pos_iff_ne_zero.mp hK))).symm
  split L y hy := by
    apply tendsto_nhds_unique ((hP (L + 1) y).add (hP (L + 1) (y + 2 ^ L)))
    refine (hP L y).congr fun K => ?_
    rw [← add_div, N_split L y K hy]
  inv L y _ := by
    have t := tendsto_finsetSum ((range (2 ^ (L + 1))).filter (fun m => f m % 2 ^ L = y))
      fun m _ => hP (L + 1) m
    have z : Tendsto (fun K : ℕ => (1 : ℝ) / K) F (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left hF
    have d := (hP L y).sub t
    have d0 : Tendsto (fun K : ℕ => N L y K / K -
        ∑ m ∈ (range (2 ^ (L + 1))).filter (fun m => f m % 2 ^ L = y), N (L + 1) m K / K)
        F (𝓝 0) := by
      apply squeeze_zero_norm _ z
      intro K
      rw [Real.norm_eq_abs, ← sum_div, ← sub_div, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (N_inv L y K) (Nat.cast_nonneg _)
    exact sub_eq_zero.mp (tendsto_nhds_unique d d0)

open scoped Classical in
/-- The two hypotheses combine to a bound for heavy residue classes. -/
lemma heavy (h1 : H1) (h2 : H2) (η : ℝ) (hη : 0 < η) : ∀ᶠ L : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
    (((range K).filter fun k =>
      (K : ℝ) < (2 : ℝ) ^ ((1 - 2 * η) * (L : ℝ)) * N L (u k % 2 ^ L) K).card : ℝ)
        ≤ 2 * η * K := by
  filter_upwards [h1 η hη, h2 η hη] with L a b
  filter_upwards [a, b] with K a b
  have sub : ((range K).filter fun k =>
      (K : ℝ) < (2 : ℝ) ^ ((1 - 2 * η) * (L : ℝ)) * N L (u k % 2 ^ L) K) ⊆
      ((range K).filter fun k =>
        (K : ℝ) < (2 : ℝ) ^ ((2 / 3 - η) * (L : ℝ)) * (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)) ∪
      ((range K).filter fun k =>
        (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ) < (2 : ℝ) ^ ((1 / 3 - η) * (L : ℝ)) * (((range K).filter fun j => u j % 2 ^ L = u k % 2 ^ L).card : ℝ)) := by
    intro k hk
    rw [mem_filter] at hk
    rw [mem_union, mem_filter, mem_filter]
    by_cases hc : (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ) < (2 : ℝ) ^ ((1 / 3 - η) * (L : ℝ)) * (((range K).filter fun j => u j % 2 ^ L = u k % 2 ^ L).card : ℝ)
    · exact Or.inr ⟨hk.1, hc⟩
    · left
      refine ⟨hk.1, hk.2.trans_le ?_⟩
      have e : N L (u k % 2 ^ L) K = (((range K).filter fun j => u j % 2 ^ L = u k % 2 ^ L).card : ℝ) := by rw [N_card]
      rw [e, show (1 - 2 * η) * (L : ℝ) = (2 / 3 - η) * L + (1 / 3 - η) * L by ring,
        Real.rpow_add two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (not_lt.mp hc) (by positivity)
  have c := (card_le_card sub).trans (card_union_le _ _)
  have c' : (((range K).filter fun k =>
      (K : ℝ) < (2 : ℝ) ^ ((1 - 2 * η) * (L : ℝ)) * N L (u k % 2 ^ L) K).card : ℝ) ≤ _ :=
    Nat.cast_le.mpr c
  rw [Nat.cast_add] at c'
  linarith

open scoped Classical in
lemma limit_full (h1 : H1) (h2 : H2) (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (P : ℕ → ℕ → ℝ) (hP : ∀ L y, Tendsto (fun K : ℕ => N L y K / K) F (𝓝 (P L y))) :
    Full P := by
  have law := limit_law F hF P hP
  intro δ hδ
  let η := min (δ / 4) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have η1 : η ≤ δ / 4 := min_le_left _ _
  have η2 : η ≤ 1 / 4 := min_le_right _ _
  filter_upwards [heavy h1 h2 η hη] with L hL
  set B : ℝ := (2 : ℝ) ^ ((1 - 2 * η) * (L : ℝ)) with hB
  have Bpos : 0 < B := Real.rpow_pos_of_pos two_pos _
  have logB : Real.log B = (1 - 2 * η) * L * Real.log 2 := Real.log_rpow two_pos _
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have Lnn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have logB0 : 0 ≤ Real.log B := by
    rw [logB]
    exact mul_nonneg (mul_nonneg (by linarith) Lnn) l2.le
  let T := (range (2 ^ L)).filter fun y => 1 < B * P L y
  have hT : ∑ y ∈ T, P L y ≤ 2 * η := by
    apply le_of_tendsto (tendsto_finsetSum T fun y _ => hP L y)
    have ev : ∀ᶠ K : ℕ in (F : Filter ℕ), ∀ y ∈ T, 1 < B * (N L y K / K) :=
      (Filter.eventually_all_finset _).mpr fun y hy =>
        ((hP L y).const_mul B).eventually (lt_mem_nhds (mem_filter.mp hy).2)
    filter_upwards [ev, hF hL, hF (eventually_gt_atTop 0)] with K e hK K0
    have K0' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from K0)
    rw [← sum_div, div_le_iff₀ K0', N_sum]
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hK
    apply monotone_filter_right
    intro k _ hk
    have := e _ hk
    rwa [← mul_div_assoc, lt_div_iff₀ K0', one_mul] at this
  have main : ∑ y ∈ range (2 ^ L), (P L y - if 1 < B * P L y then P L y else 0) * Real.log B ≤
      S P L := by
    unfold S
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro y hy
    have p0 := law.nonneg L y
    have p1 := law.le_one L y (mem_range.mp hy)
    split_ifs with hc
    · rw [sub_self, zero_mul]
      have := Real.log_nonpos p0 p1
      nlinarith
    · rw [sub_zero]
      rcases p0.eq_or_lt with hz | hz
      · rw [← hz]; simp
      · have := Real.log_nonpos (by positivity) (not_lt.mp hc)
        rw [Real.log_mul Bpos.ne' hz.ne'] at this
        nlinarith
  rw [← sum_mul, sum_sub_distrib, law.total, ← sum_filter] at main
  change (1 - ∑ y ∈ T, P L y) * Real.log B ≤ S P L at main
  refine le_trans ?_ main
  calc
    _ ≤ (1 - 2 * η) * Real.log B := by
      rw [logB]
      have : 1 - δ ≤ (1 - 2 * η) * (1 - 2 * η) := by nlinarith
      have := mul_le_mul_of_nonneg_right this (mul_nonneg Lnn l2.le)
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) logB0

theorem main : H1 → H2 → OMA.R_mse_158293_R1.H2 := by
  intro h1 h2 η hη
  filter_upwards [eventually_ge_atTop ⌈3 / η⌉₊] with L hL
  have hL3 : 3 ≤ η * L := by
    have := Nat.ceil_le.mp hL
    rw [div_le_iff₀ hη] at this
    linarith
  dsimp only
  change _ ∈ (atTop : Filter ℕ)
  rw [Filter.mem_iff_ultrafilter]
  intro F hF
  obtain ⟨P, hP⟩ := exists_limit F
  have law := limit_law F hF P hP
  have full := limit_full h1 h2 F hF P hP
  have Qpos : (0 : ℝ) < 2 ^ (L + 1) := by positivity
  have lim : Tendsto (fun K : ℕ => (∑ r ∈ range (2 ^ (L + 1)), (N (L + 1) r K / K) ^ 2) *
      (2 : ℝ) ^ (L + 1)) F
      (𝓝 ((∑ r ∈ range (2 ^ (L + 1)), (P (L + 1) r) ^ 2) * (2 : ℝ) ^ (L + 1))) :=
    (tendsto_finsetSum _ fun r _ => (hP (L + 1) r).pow 2).mul_const _
  have small : (∑ r ∈ range (2 ^ (L + 1)), (P (L + 1) r) ^ 2) * (2 : ℝ) ^ (L + 1) < 3 := by
    have : ∑ r ∈ range (2 ^ (L + 1)), (P (L + 1) r) ^ 2 ≤
        ∑ r ∈ range (2 ^ (L + 1)), P (L + 1) r * (2 / 2 ^ (L + 1)) := by
      apply sum_le_sum
      intro r hr
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (law.bound full (L + 1) (by omega) r (mem_range.mp hr))
        (law.nonneg _ _)
    rw [← sum_mul, law.total, one_mul, le_div_iff₀ Qpos] at this
    linarith
  have fin : ∀ᶠ K : ℕ in (F : Filter ℕ),
      (∑ r ∈ range (2 ^ (L + 1)),
        (((range K).filter fun k => u k % 2 ^ (L + 1) = r).card : ℝ) ^ 2) *
        ((2 ^ (L + 1) : ℕ) : ℝ) ≤ η * L * (K : ℝ) ^ 2 := by
    filter_upwards [lim.eventually (gt_mem_nhds small), hF (eventually_gt_atTop 0)] with K a K0
    have K0' : (0 : ℝ) < K := by exact_mod_cast (show 0 < K from K0)
    simp only [div_pow] at a
    rw [← sum_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at a
    simp only [N_card] at a
    push_cast
    refine a.le.trans ?_
    exact mul_le_mul_of_nonneg_right hL3 (by positivity)
  exact fin

end OMA.R_mse_158293_R1_H2_R2
