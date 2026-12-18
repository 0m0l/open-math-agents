import OMAStatements.S_mo_370354
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_370354.Pf
open OMA.S_mo_370354

theorem lsum_eq {r : ℕ} (f : Fin r → ℚ) : ((List.finRange r).map f).sum = ∑ i, f i := by
  rw [Fin.sum_univ_def]

theorem dot_eq {m : ℕ} (u v : Fin m → ℚ) : dotVec u v = ∑ t, u t * v t := by
  rw [dotVec, lsum_eq]

theorem dot_lin {r m : ℕ} (c : Fin r → ℚ) (Ω : Fin r → Fin m → ℚ) (w : Fin m → ℚ) :
    dotVec (fun t => ∑ i, c i * Ω i t) w = ∑ i, c i * dotVec (Ω i) w := by
  simp only [dot_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem dot_add {m : ℕ} (u u' w : Fin m → ℚ) :
    dotVec (fun t => u t + u' t) w = dotVec u w + dotVec u' w := by
  simp only [dot_eq, add_mul, Finset.sum_add_distrib]

theorem dot_comm {m : ℕ} (u w : Fin m → ℚ) : dotVec u w = dotVec w u := by
  simp only [dot_eq, mul_comm]

theorem dot_smul {m : ℕ} (c : ℚ) (u w : Fin m → ℚ) :
    dotVec (fun t => c * u t) w = c * dotVec u w := by
  simp only [dot_eq, mul_assoc, Finset.mul_sum]

theorem weyl_eq {r m : ℕ} (P : List (Fin m → ℚ)) (Ω : Fin r → Fin m → ℚ) (n : Fin r → ℕ) :
    weylDim P Ω n = (P.map fun α => (∑ i, (n i : ℚ) * dotVec (Ω i) α +
      dotVec (fun t => ((List.finRange r).map fun i => Ω i t).sum) α) /
        dotVec (fun t => ((List.finRange r).map fun i => Ω i t).sum) α).prod := by
  unfold weylDim
  simp only []
  congr 1
  apply List.map_congr_left
  intro α _
  rw [dot_add]
  congr 2
  simp only [lsum_eq]
  exact dot_lin _ _ _

theorem quad_eq {r m : ℕ} (Ω : Fin r → Fin m → ℚ) (ρ : Fin m → ℚ) (n : Fin r → ℕ) :
    dotVec (fun t => ((List.finRange r).map fun i => (n i : ℚ) * Ω i t).sum)
      (fun t => ((List.finRange r).map fun i => (n i : ℚ) * Ω i t).sum + 2 * ρ t) =
    ∑ i, ∑ j, (n i : ℚ) * ((n j : ℚ) * dotVec (Ω i) (Ω j)) + 2 * ∑ i, (n i : ℚ) * dotVec (Ω i) ρ := by
  simp only [lsum_eq]
  rw [dot_lin]
  simp only [dot_comm _ (fun t => (∑ i, (n i : ℚ) * Ω i t) + 2 * ρ t)]
  simp only [dot_add, dot_lin, dot_smul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [dot_comm]
  · apply Finset.sum_congr rfl; intro i _
    rw [dot_comm]; ring

end OMA.S_mo_370354.Pf
namespace OMA.S_mo_370354.Pf
open OMA.S_mo_370354

theorem prod_mono {m : ℕ} (f g : (Fin m → ℚ) → ℚ) :
    ∀ L : List (Fin m → ℚ), (∀ α ∈ L, 0 ≤ f α ∧ f α ≤ g α) →
      0 ≤ (L.map f).prod ∧ (L.map f).prod ≤ (L.map g).prod := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a L ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (fun α hα => h α (List.mem_cons_of_mem _ hα))
    obtain ⟨h3, h4⟩ := h a List.mem_cons_self
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg h3 h1, mul_le_mul h4 h2 h1 (h3.trans h4)⟩

theorem idx_mono {r m : ℕ} (P : List (Fin m → ℚ)) (Ω : Fin r → Fin m → ℚ) (dimG : ℚ)
    (hA : ∀ α ∈ P, ∀ i, 0 ≤ dotVec (Ω i) α)
    (hB : ∀ α ∈ P, 0 < dotVec (fun t => ((List.finRange r).map fun i => Ω i t).sum) α)
    (hG : ∀ i j, 0 ≤ dotVec (Ω i) (Ω j))
    (hH : ∀ i, 0 ≤ dotVec (Ω i) (fun t => ((List.finRange r).map fun i => Ω i t).sum))
    (hd : 0 < dimG) (a b : Fin r → ℕ) (hab : ∀ i, a i ≤ b i) :
    0 ≤ dynkinIdxSU P Ω dimG a ∧ dynkinIdxSU P Ω dimG a ≤ dynkinIdxSU P Ω dimG b := by
  unfold dynkinIdxSU
  simp only []
  rw [quad_eq, quad_eq, weyl_eq, weyl_eq]
  have hc : ∀ i, (a i : ℚ) ≤ (b i : ℚ) := fun i => by exact_mod_cast hab i
  have ha0 : ∀ i, (0 : ℚ) ≤ (a i : ℚ) := fun i => by positivity
  have hW := prod_mono
    (fun α => (∑ i, (a i : ℚ) * dotVec (Ω i) α +
      dotVec (fun t => ((List.finRange r).map fun i => Ω i t).sum) α) /
        dotVec (fun t => ((List.finRange r).map fun i => Ω i t).sum) α)
    (fun α => (∑ i, (b i : ℚ) * dotVec (Ω i) α +
      dotVec (fun t => ((List.finRange r).map fun i => Ω i t).sum) α) /
        dotVec (fun t => ((List.finRange r).map fun i => Ω i t).sum) α) P (by
      intro α hα
      have hb := hB α hα
      have hs : ∑ i, (a i : ℚ) * dotVec (Ω i) α ≤ ∑ i, (b i : ℚ) * dotVec (Ω i) α :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i) (hA α hα i))
      have hs0 : 0 ≤ ∑ i, (a i : ℚ) * dotVec (Ω i) α :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (ha0 i) (hA α hα i))
      constructor
      · apply div_nonneg _ hb.le; linarith
      · apply div_le_div_of_nonneg_right _ hb.le; linarith)
  have hQ1 : ∑ i, ∑ j, (a i : ℚ) * ((a j : ℚ) * dotVec (Ω i) (Ω j)) ≤
      ∑ i, ∑ j, (b i : ℚ) * ((b j : ℚ) * dotVec (Ω i) (Ω j)) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      mul_le_mul (hc i) (mul_le_mul_of_nonneg_right (hc j) (hG i j))
        (mul_nonneg (ha0 j) (hG i j)) ((ha0 i).trans (hc i))))
  have hQ2 : ∑ i, (a i : ℚ) * dotVec (Ω i) (fun t => ((List.finRange r).map fun i => Ω i t).sum) ≤
      ∑ i, (b i : ℚ) * dotVec (Ω i) (fun t => ((List.finRange r).map fun i => Ω i t).sum) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hc i) (hH i))
  have hQ10 : 0 ≤ ∑ i, ∑ j, (a i : ℚ) * ((a j : ℚ) * dotVec (Ω i) (Ω j)) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (ha0 i) (mul_nonneg (ha0 j) (hG i j))))
  have hQ20 : 0 ≤ ∑ i, (a i : ℚ) * dotVec (Ω i) (fun t => ((List.finRange r).map fun i => Ω i t).sum) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (ha0 i) (hH i))
  constructor
  · apply mul_nonneg (div_nonneg hW.1 hd.le); linarith
  · apply mul_le_mul (div_le_div_of_nonneg_right hW.2 hd.le) (by linarith) (by linarith)
    exact div_nonneg (hW.1.trans hW.2) hd.le

theorem e7_mono (a b : Fin 7 → ℕ) (hab : ∀ i, a i ≤ b i) :
    0 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 a ∧
      dynkinIdxSU e7PosRoots e7Omegas 133 a ≤ dynkinIdxSU e7PosRoots e7Omegas 133 b :=
  idx_mono _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) a b hab

end OMA.S_mo_370354.Pf
namespace OMA.S_mo_370354.Pf
open OMA.S_mo_370354

theorem der_C {r : ℕ} {d idx : Fin r → ℤ} {I : MvPolynomial (Fin r) ℤ → ℤ}
    (h : isDynkinDerivation d idx I) (a : ℤ) : I (MvPolynomial.C a) = 0 := by
  obtain ⟨hadd, hmul, _⟩ := h
  have h1 : I 1 = 0 := by
    have := hmul 1 1
    simp only [mul_one, map_one, one_mul] at this
    linarith
  have h0 : I 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linarith
  induction a using Int.induction_on with
  | zero => simpa using h0
  | succ k ih =>
    have := hadd (MvPolynomial.C (k : ℤ)) 1
    rw [← map_one MvPolynomial.C, ← map_add] at this
    rw [map_one] at this
    rw [this, ih, h1]; simp
  | pred k ih =>
    have := hadd (MvPolynomial.C (-(k : ℤ) - 1)) 1
    rw [← map_one MvPolynomial.C, ← map_add] at this
    rw [map_one] at this
    simp only [sub_add_cancel] at this
    rw [ih, h1] at this
    linarith

theorem der_formula {r : ℕ} {d idx : Fin r → ℤ} {I : MvPolynomial (Fin r) ℤ → ℤ}
    (h : isDynkinDerivation d idx I) (p : MvPolynomial (Fin r) ℤ) :
    I p = ∑ i, idx i * MvPolynomial.eval d (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [der_C h a]; simp
  | add p q hp hq => rw [h.1, hp, hq, ← Finset.sum_add_distrib]; simp [mul_add]
  | mul_X p i hp =>
    rw [h.2.1, h.2.2, hp]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
      MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib]
    have hs : ∑ x, idx x * (MvPolynomial.eval d p * MvPolynomial.eval d
        ((Pi.single x (1 : MvPolynomial (Fin r) ℤ) : Fin r → MvPolynomial (Fin r) ℤ) i)) = MvPolynomial.eval d p * idx i := by
      simp only [Pi.single_apply, apply_ite (MvPolynomial.eval d), map_one, map_zero, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    rw [hs, Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _; ring

theorem part2 :
    ((∀ {r : ℕ} (d idx : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ) (g : ℤ),
        isDynkinDerivation d idx I → (∀ i : Fin r, g ∣ idx i) →
        ∀ p : MvPolynomial (Fin r) ℤ, g ∣ I p) ∧
      (∀ (I : MvPolynomial (Fin 6) ℤ → ℤ),
        isDynkinDerivation ![27, 78, 351, 2925, 351, 27] ![6, 24, 150, 1800, 150, 6] I →
        ∀ p : MvPolynomial (Fin 6) ℤ, dualE6 p = p → (12 : ℤ) ∣ I p)) := by
  refine ⟨?_, ?_⟩
  · intro r d idx I g hI hg p
    rw [der_formula hI p]
    exact Finset.dvd_sum (fun i _ => Dvd.dvd.mul_right (hg i) _)
  · intro I hI p hp
    rw [der_formula hI p]
    have hσ : Function.Injective (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) := by decide
    have hd : (![27, 78, 351, 2925, 351, 27] : Fin 6 → ℤ) ∘ (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) =
        ![27, 78, 351, 2925, 351, 27] := by
      funext x; fin_cases x <;> rfl
    have hp' : MvPolynomial.rename (![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) p = p := hp
    have key : ∀ x : Fin 6, MvPolynomial.eval ![27, 78, 351, 2925, 351, 27]
        (MvPolynomial.pderiv ((![5, 1, 4, 3, 2, 0] : Fin 6 → Fin 6) x) p) =
        MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv x p) := by
      intro x
      conv_lhs => rw [← hp']
      rw [MvPolynomial.pderiv_rename hσ, MvPolynomial.eval_rename, hd]
    have k0 := key 0
    have k2 := key 2
    simp only [Matrix.cons_val] at k0 k2
    rw [Fin.sum_univ_six, k0, k2]
    refine ⟨MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 0 p) +
      2 * MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 1 p) +
      25 * MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 2 p) +
      150 * MvPolynomial.eval ![27, 78, 351, 2925, 351, 27] (MvPolynomial.pderiv 3 p), ?_⟩
    show (6:ℤ) * _ + 24 * _ + 150 * _ + 1800 * _ + 150 * _ + 6 * _ = _
    ring

end OMA.S_mo_370354.Pf
namespace OMA.S_mo_370354.Pf
open OMA.S_mo_370354

abbrev IE7 : (Fin 7 → ℕ) → ℚ := dynkinIdxSU e7PosRoots e7Omegas 133

theorem fund_ge12 : ∀ i : Fin 7, 12 ≤ IE7 (fundWt i) := by decide +kernel
theorem fund_ge36 : ∀ i : Fin 7, i ≠ 6 → 36 ≤ IE7 (fundWt i) := by decide +kernel
theorem two6 : IE7 (fun j => if j = 6 then 2 else 0) = 660 := by decide +kernel
theorem I0 : IE7 0 = 0 := by decide +kernel
theorem I36 : IE7 (fundWt 0) = 36 := by decide +kernel
theorem I12 : IE7 (fundWt 6) = 12 := by decide +kernel

theorem fund_le (n : Fin 7 → ℕ) (i : Fin 7) (h : n i ≠ 0) : ∀ j, fundWt i j ≤ n j := by
  intro j
  unfold fundWt
  split_ifs with hj
  · subst hj; omega
  · omega

theorem nonneg (n : Fin 7 → ℕ) : 0 ≤ IE7 n := by
  have h1 := (e7_mono 0 n (fun _ => Nat.zero_le _)).2
  have h0 : dynkinIdxSU e7PosRoots e7Omegas 133 0 = 0 := I0
  show 0 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n
  linarith

theorem bound12 (n : Fin 7 → ℕ) (hn : n ≠ 0) : 12 ≤ IE7 n := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext h)
  exact (fund_ge12 i).trans (e7_mono _ _ (fund_le n i hi)).2

theorem bound36 (n : Fin 7 → ℕ) (hn : n ≠ 0) (ho : (n 1 + n 4 + n 6) % 2 = 0) : 36 ≤ IE7 n := by
  by_cases hex : ∃ i, i ≠ 6 ∧ n i ≠ 0
  · obtain ⟨i, hi6, hi⟩ := hex
    exact (fund_ge36 i hi6).trans (e7_mono _ _ (fund_le n i hi)).2
  · push Not at hex
    have h6 : 2 ≤ n 6 := by
      have h1 := hex 1 (by decide)
      have h4 := hex 4 (by decide)
      have : n 6 ≠ 0 := by
        intro h0
        apply hn
        funext j
        by_cases hj : j = 6
        · subst hj; exact h0
        · exact hex j hj
      omega
    have := (e7_mono (fun j => if j = 6 then 2 else 0) n (by
      intro j
      split_ifs with hj
      · subst hj; exact h6
      · exact Nat.zero_le _)).2
    have h2 : dynkinIdxSU e7PosRoots e7Omegas 133 (fun j => if j = 6 then 2 else 0) = 660 := two6
    show 36 ≤ dynkinIdxSU e7PosRoots e7Omegas 133 n
    linarith

theorem list_sum_gap (c : ℚ) (hc : 0 < c) :
    ∀ xs : List ℚ, (∀ x ∈ xs, x = 0 ∨ c ≤ x) → xs.sum = 0 ∨ c ≤ xs.sum := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons a xs ih =>
    intro h
    have ha := h a List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons]
    rcases ha with ha | ha <;> rcases hs with hs | hs
    · left; rw [ha, hs]; ring
    · right; linarith
    · right; linarith
    · right; linarith

theorem not_six (k : ℤ) (S : ℚ) (hS : S = 0 ∨ 12 ≤ S) (h : ((6 : ℤ) : ℚ) = (k : ℚ) * S) : False := by
  push_cast at h
  rcases hS with hS | hS
  · rw [hS] at h; norm_num at h
  · rcases lt_trichotomy k 0 with hk | hk | hk
    · have : (k : ℚ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith
    · subst hk; simp at h
    · have : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith

theorem term_gap (n : Fin 7 → ℕ) : IE7 n = 0 ∨ 12 ≤ IE7 n := by
  by_cases hn : n = 0
  · left; rw [hn]; exact I0
  · right; exact bound12 n hn

theorem not_classical6 : ¬ isClassicalE7 6 := by
  rintro (⟨k, L, h⟩ | ⟨k, Lo, Ls, ho, h⟩)
  · refine not_six k _ (list_sum_gap 12 (by norm_num) _ ?_) h
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hx
    exact term_gap n
  · have h1 := list_sum_gap 12 (by norm_num) (Lo.map (fun n => dynkinIdxSU e7PosRoots e7Omegas 133 n / 2)) (by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
      by_cases hz : n = 0
      · left; rw [hz]; have := I0; simp only [IE7] at this; rw [this]; norm_num
      · right
        have := bound36 n hz (ho n hn)
        simp only [IE7] at this
        linarith)
    have h2 := list_sum_gap 12 (by norm_num) (Ls.map (dynkinIdxSU e7PosRoots e7Omegas 133)) (by
      intro x hx
      obtain ⟨n, _, rfl⟩ := List.mem_map.1 hx
      exact term_gap n)
    refine not_six k _ ?_ h
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; rw [h1, h2]; ring
    · right; linarith
    · right
      have : 0 ≤ (Ls.map (dynkinIdxSU e7PosRoots e7Omegas 133)).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨n, _, rfl⟩ := List.mem_map.1 hx
        exact nonneg n
      linarith
    · right; linarith

theorem classical_mk (k : ℤ) (a b : ℕ) :
    isClassicalE7 (k * (12 * a + 18 * b)) := by
  right
  refine ⟨k, List.replicate b (fundWt 0), List.replicate a (fundWt 6), ?_, ?_⟩
  · intro n hn
    rw [List.mem_replicate] at hn
    rw [hn.2]
    decide
  · simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    have e1 := I36
    have e2 := I12
    simp only [IE7] at e1 e2
    rw [e1, e2]
    push_cast
    ring

theorem part4 : ((isVirtuallyClassicalE7 6 ∧ ¬ isClassicalE7 6) ∧
      (∀ c : ℤ, (6 : ℤ) ∣ c → isVirtuallyClassicalE7 c) ∧
      (∀ m : ℤ, 2 ≤ |m| → isClassicalE7 (6 * m))) := by
  have h6 : isVirtuallyClassicalE7 6 := by
    have h18 : isClassicalE7 18 := by simpa using classical_mk 1 0 1
    have h12 : isClassicalE7 12 := by simpa using classical_mk 1 1 0
    have := AddSubgroup.sub_mem _ (AddSubgroup.subset_closure (show (18 : ℤ) ∈ {x : ℤ | isClassicalE7 x} from h18))
      (AddSubgroup.subset_closure (show (12 : ℤ) ∈ {x : ℤ | isClassicalE7 x} from h12))
    unfold isVirtuallyClassicalE7
    norm_num at this
    exact this
  refine ⟨⟨h6, not_classical6⟩, ?_, ?_⟩
  · rintro c ⟨j, rfl⟩
    have := AddSubgroup.zsmul_mem _ h6 j
    unfold isVirtuallyClassicalE7
    simpa [mul_comm] using this
  · intro m hm
    obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, (|m| : ℤ) * 6 = 12 * a + 18 * b := by
      have hN : 0 ≤ |m| := abs_nonneg m
      obtain ⟨N, hN'⟩ : ∃ N : ℕ, |m| = N := ⟨|m|.toNat, by omega⟩
      rw [hN'] at hm ⊢
      rcases Nat.even_or_odd N with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t, 0, by subst ht; push_cast; ring⟩
      · refine ⟨t - 1, 1, ?_⟩
        have : 1 ≤ t := by omega
        subst ht; push_cast [this]; ring
    rcases le_or_gt 0 m with hm0 | hm0
    · have := classical_mk 1 a b
      rw [abs_of_nonneg hm0] at hab
      convert this using 1
      linarith
    · have := classical_mk (-1) a b
      rw [abs_of_neg hm0] at hab
      convert this using 1
      linarith

end OMA.S_mo_370354.Pf
namespace OMA.S_mo_370354.Pf
open OMA.S_mo_370354

theorem part1 : ((f4PosRoots.length = 24 ∧ e6PosRoots.length = 36 ∧
        e7PosRoots.length = 63 ∧ e8PosRoots.length = 120) ∧
      (∀ i j : Fin 4, dotVec (f4Omegas i) (fun t => 2 * f4Simple j t / dotVec (f4Simple j) (f4Simple j)) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 6, dotVec (e6Omegas i) (e6Simple j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 7, dotVec (e7Omegas i) (e7Simple j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin 8, dotVec (e8Omegas i) (e8Simple j) = if i = j then 1 else 0) ∧
      (∀ i : Fin 4, dynkinIdxSU f4PosRoots f4Omegas 52 (fundWt i) = (![18, 882, 126, 6] : Fin 4 → ℚ) i) ∧
      (∀ i : Fin 6, dynkinIdxSU e6PosRoots e6Omegas 78 (fundWt i) = (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℚ) i) ∧
      (∀ i : Fin 7, dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt i) = (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i) ∧
      dynkinIdxSU e7PosRoots e7Omegas 133 (fun j => if j = 6 then 2 else 0) = 660 ∧
      (∀ i : Fin 8, dynkinIdxSU e8PosRoots e8Omegas 248 (fundWt i) =
        (![1500, 85500, 5292000, 8345660400, 141605100, 1778400, 14700, 60] : Fin 8 → ℚ) i)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

end OMA.S_mo_370354.Pf

open OMA.S_mo_370354 OMA.S_mo_370354.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_370354.main :=
  ⟨part1, part2, ⟨fun n hn => bound12 n hn, fun n hn ho => bound36 n hn ho⟩, part4⟩
