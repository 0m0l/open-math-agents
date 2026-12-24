import OMAStatements.S_mo_290923

/-!
MathOverflow 290923: two countably generated cones of nonnegative sequences in `ℓ¹` that meet only
at `0`, but admit no nonzero separating continuous linear functional.

Index the generators by `j ↔ (k, m) = Nat.unpair j` and let `e_k` be the unit vectors. Take
`a_j = e_k + (1/(m+1)) e_{2(j+k+1)}` and `b_j = e_k + (1/(m+1)) e_{2(j+k+1)+1}`.
* Every nonzero element of the cone spanned by the `a_j` is nonnegative, and its last nonzero
  coordinate has an even index; for the `b_j` that index is odd. So the cones meet only at `0`
  (proved by `Submodule.span_induction`).
* If `φ ≥ 0` on the `a_j` and `φ ≤ 0` on the `b_j`, then `|φ e_k| ≤ ‖φ‖/(m+1)` for every `m`, so
  `φ e_k = 0` for all `k`. Since `f = ∑ f_k e_k` in `ℓ¹`, this forces `φ = 0`.
-/

namespace OMA.MO290923

/-- Unit vectors of `ℓ¹`. -/
noncomputable def e (k : ℕ) : lp (fun _ : ℕ => ℝ) 1 := lp.single 1 k (1 : ℝ)

/-- Position of the small bump of the `j`-th generator; its parity is `r`. -/
def P (r j : ℕ) : ℕ := 2 * (j + (Nat.unpair j).1 + 1) + r

/-- The generators: `r = 0` for the first cone, `r = 1` for the second. -/
noncomputable def gen (r j : ℕ) : lp (fun _ : ℕ => ℝ) 1 :=
  e (Nat.unpair j).1 + (1 / ((Nat.unpair j).2 + 1 : ℝ)) • e (P r j)

lemma e_apply (k n : ℕ) : e k n = if n = k then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]

lemma gen_apply (r j n : ℕ) : gen r j n = (if n = (Nat.unpair j).1 then 1 else 0) +
    1 / ((Nat.unpair j).2 + 1 : ℝ) * (if n = P r j then 1 else 0) := by
  simp only [gen, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_apply]

lemma lt_P (r j : ℕ) : (Nat.unpair j).1 < P r j := by unfold P; omega

lemma gen_nonneg (r j n : ℕ) : 0 ≤ gen r j n := by
  rw [gen_apply]
  have : (0 : ℝ) < (Nat.unpair j).2 + 1 := by positivity
  split_ifs <;> positivity

/-- Elements of the `r`-cone are nonnegative, and if nonzero, their last nonzero coordinate has
parity `r`. -/
def Q (r : ℕ) (x : lp (fun _ : ℕ => ℝ) 1) : Prop :=
  (∀ n, 0 ≤ x n) ∧ (x = 0 ∨ ∃ N, N % 2 = r ∧ 0 < x N ∧ ∀ n, N < n → x n = 0)

lemma Q_span (r : ℕ) (hr : r < 2) :
    ∀ x ∈ Submodule.span {c : ℝ // 0 ≤ c} (Set.range (gen r)), Q r x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨gen_nonneg r j, Or.inr ⟨P r j, by unfold P; omega, ?_, fun n hn => ?_⟩⟩
    · rw [gen_apply, if_neg (lt_P r j).ne', if_pos rfl]
      positivity
    · rw [gen_apply, if_neg (by have := lt_P r j; omega), if_neg hn.ne']
      ring
  | zero => exact ⟨fun n => le_refl _, Or.inl rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun n => by simp only [lp.coeFn_add, Pi.add_apply]; linarith [hx0 n, hy0 n], ?_⟩
    rcases hx1 with rfl | ⟨N₁, hN₁, hp₁, hz₁⟩
    · simpa using hy1
    rcases hy1 with rfl | ⟨N₂, hN₂, hp₂, hz₂⟩
    · simpa using Or.inr ⟨N₁, hN₁, hp₁, hz₁⟩
    right
    simp only [lp.coeFn_add, Pi.add_apply]
    rcases le_total N₁ N₂ with h | h
    · refine ⟨N₂, hN₂, by linarith [hx0 N₂], fun n hn => ?_⟩
      rw [hz₁ n (by omega), hz₂ n hn, add_zero]
    · refine ⟨N₁, hN₁, by linarith [hy0 N₁], fun n hn => ?_⟩
      rw [hz₁ n hn, hz₂ n (by omega), add_zero]
  | smul c x _ hx =>
    obtain ⟨hx0, hx1⟩ := hx
    have hc := c.2
    have happ : ∀ n, (c • x) n = (c : ℝ) * x n := fun n => rfl
    refine ⟨fun n => by rw [happ]; exact mul_nonneg hc (hx0 n), ?_⟩
    rcases hx1 with rfl | ⟨N, hN, hp, hz⟩
    · exact Or.inl (smul_zero c)
    rcases hc.eq_or_lt with h0 | hpos
    · left
      have : c = 0 := Subtype.ext h0.symm
      rw [this, zero_smul]
    · exact Or.inr ⟨N, hN, by rw [happ]; positivity, fun n hn => by rw [happ, hz n hn, mul_zero]⟩

lemma disjoint_cones :
    (Submodule.span {c : ℝ // 0 ≤ c} (Set.range (gen 0)) : Set (lp (fun _ : ℕ => ℝ) 1)) ∩
      Submodule.span {c : ℝ // 0 ≤ c} (Set.range (gen 1)) = {0} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨ha, hb⟩ => ?_, fun h => h ▸ ⟨zero_mem _, zero_mem _⟩⟩
  obtain ⟨-, ha⟩ := Q_span 0 (by norm_num) x ha
  obtain ⟨-, hb⟩ := Q_span 1 (by norm_num) x hb
  rcases ha with h | ⟨N₁, hN₁, hp₁, hz₁⟩
  · exact h
  rcases hb with h | ⟨N₂, hN₂, hp₂, hz₂⟩
  · exact h
  exfalso
  rcases lt_trichotomy N₁ N₂ with h | h | h
  · linarith [hz₁ N₂ h]
  · omega
  · linarith [hz₂ N₁ h]

lemma phi_zero (φ : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℝ) (hA : ∀ j, 0 ≤ φ (gen 0 j))
    (hB : ∀ j, φ (gen 1 j) ≤ 0) : φ = 0 := by
  have hnorm : ∀ k, ‖φ (e k)‖ ≤ ‖φ‖ := fun k => by
    have := φ.le_opNorm (e k)
    rwa [e, lp.norm_single zero_lt_one, norm_one, mul_one] at this
  have hek : ∀ k, φ (e k) = 0 := by
    intro k
    by_contra hne
    have hpos : 0 < |φ (e k)| := abs_pos.2 hne
    obtain ⟨m, hm⟩ := exists_nat_gt (‖φ‖ / |φ (e k)|)
    have hm' : ‖φ‖ / ((m : ℝ) + 1) < |φ (e k)| := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hm
      nlinarith
    have h1 := hA (Nat.pair k m)
    have h2 := hB (Nat.pair k m)
    simp only [gen, Nat.unpair_pair, map_add, map_smul, smul_eq_mul] at h1 h2
    have b1 := hnorm (P 0 (Nat.pair k m))
    have b2 := hnorm (P 1 (Nat.pair k m))
    rw [Real.norm_eq_abs, abs_le] at b1 b2
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have c1 : 1 / ((m : ℝ) + 1) * φ (e (P 0 (Nat.pair k m))) ≤ ‖φ‖ / ((m : ℝ) + 1) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right b1.2 hm1.le
    have c2 : -(‖φ‖ / ((m : ℝ) + 1)) ≤ 1 / ((m : ℝ) + 1) * φ (e (P 1 (Nat.pair k m))) := by
      rw [one_div_mul_eq_div, ← neg_div]; exact div_le_div_of_nonneg_right b2.1 hm1.le
    rcases abs_cases (φ (e k)) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  ext f
  have hs := (lp.hasSum_single ENNReal.one_ne_top f).mapL φ
  have hterm : ∀ i, φ (lp.single 1 i (f i)) = 0 := fun i => by
    have : lp.single 1 i (f i) = f i • e i := by
      ext n
      simp [e, lp.single_apply, Pi.single_apply]
    rw [this, map_smul, hek, smul_zero]
  simp only [hterm] at hs
  simpa using hs.unique hasSum_zero

end OMA.MO290923

open OMA.MO290923 in
theorem OMA.solution : type_of% @OMA.S_mo_290923.main := by
  intro h
  obtain ⟨φ, hφ, hA, hB⟩ := h (gen 0) (gen 1) (gen_nonneg 0) (gen_nonneg 1) disjoint_cones
  exact hφ (phi_zero φ (fun j => hA _ (Submodule.subset_span ⟨j, rfl⟩))
    (fun j => hB _ (Submodule.subset_span ⟨j, rfl⟩)))
