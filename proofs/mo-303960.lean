import OMAStatements.S_mo_303960
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Crux: the Prouhet doubling construction with two half-interval copies
preserves a zero atom on just one side. Resolve that atom at small height.
In the reverse direction a single spike costs at most 2/(n Im z) at every
spectral parameter, independently of the size of the spike.
-/

open Complex OMA.S_mo_303960
noncomputable section
namespace SpectralSeparation

variable {ι : Type} [Fintype ι]

lemma diff (x : ι → ℝ) (k : ℕ) :
    (∑ i, ((x i + 1)/2)^k) - (∑ i, (x i/2)^k) =
    (∑ j ∈ Finset.range k, (∑ i, x i ^ j) * (k.choose j : ℝ)) / 2^k := by
  simp only [div_pow, ← Finset.sum_div, ← sub_div, add_pow, Finset.sum_range_succ,
    one_pow, mul_one, Nat.choose_self, Nat.cast_one, Finset.sum_add_distrib, add_sub_cancel_right]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

def Match (d : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x y : ι → ℝ), Fintype.card ι = 2^d ∧
    (∀ i, 0 ≤ x i ∧ x i ≤ 1 ∧ 0 < y i ∧ y i ≤ 1) ∧
    (∃ i, x i = 0) ∧ ∀ k ≤ d, (∑ i, x i ^ k) = ∑ i, y i ^ k

theorem matchAll (d : ℕ) : Match d := by
  induction d with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, by simp, fun _ => by simp,
      ⟨(),rfl⟩, ?_⟩
    intro k hk
    simp [Nat.eq_zero_of_le_zero hk]
  | succ d ih =>
    obtain ⟨ι,fi,x,y,hc,hb,⟨a,ha⟩,he⟩ := ih
    refine ⟨ι ⊕ ι, inferInstance,
      Sum.elim (fun i => x i / 2) (fun i => (y i + 1) / 2),
      Sum.elim (fun i => y i / 2) (fun i => (x i + 1) / 2),
      by simp [hc,pow_succ,mul_two], ?_, ⟨Sum.inl a, by simp [ha]⟩, ?_⟩
    · rintro (i|i) <;> obtain ⟨h₁,h₂,h₃,h₄⟩ := hb i <;>
        simp only [Sum.elim_inl,Sum.elim_inr] <;> constructor <;> try linarith
      all_goals exact ⟨by linarith, by linarith, by linarith⟩
    · intro k hk
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
      have h : (∑ i, ((x i + 1)/2)^k) - (∑ i, (x i/2)^k) =
          (∑ i, ((y i + 1)/2)^k) - (∑ i, (y i/2)^k) := by
        rw [diff,diff]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by
          rw [he j (Nat.le_of_lt_succ ((Finset.mem_range.mp hj).trans_le hk))]
      linarith

lemma spikeBound {n : ℕ} (x y : Fin n → ℝ) (j : Fin n)
    (hj : ∀ i, i ≠ j → x i = y i) {h : ℝ} (hh : 0 < h) (z : ℂ) (hz : h ≤ z.im) :
    ‖resolvent x z - resolvent y z‖ ≤ (n:ℝ)⁻¹ * (h⁻¹ + h⁻¹) := by
  have B (a : ℝ) : ‖((a:ℂ)-z)⁻¹‖ ≤ h⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ hh
    rw [norm_sub_rev]
    exact hz.trans (by simpa using Complex.im_le_norm (z - (a:ℂ)))
  unfold OMA.S_mo_303960.resolvent
  rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single j, norm_smul,
    Fintype.card_fin, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  · exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (B _) (B _))) (by positivity)
  · intro i _ hi
    rw [hj i hi, sub_self]
  · simp

theorem tails : TailSeparation := by
  intro h ε M hh hε hM
  obtain ⟨n,hn⟩ := exists_nat_gt ((h⁻¹ + h⁻¹)/ε)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let j : Fin n := ⟨0, by exact_mod_cast hn'⟩
  let x : Fin n → ℝ := fun i => if i = j then M*n + 1 else 0
  let y : Fin n → ℝ := fun _ => 0
  have he (i) (hi : i ≠ j) : x i = y i := by simp [x,y,hi]
  refine ⟨n,x,y,j,he,?_,fun z hz => (spikeBound x y j he hh z hz).trans_lt ?_⟩
  · simp [moment,x,y,ite_pow]
    rw [lt_div_iff₀ hn']
    nlinarith [sq_nonneg (M * n), mul_pos hM hn']
  · rw [inv_mul_lt_iff₀ hn']
    exact (div_lt_iff₀ hε).mp hn

theorem localGap : LocalSeparation := by
  intro d
  obtain ⟨ι,fi,x,y,hc,hb,⟨a,ha⟩,he⟩ := matchAll d
  refine ⟨ι,fi,x,y,hc,fun i => ⟨⟨(hb i).1,(hb i).2.1⟩, (hb i).2.2.1.le, (hb i).2.2.2⟩,
    fun k hk => by unfold moment; rw [he k hk], ?_⟩
  intro M δ hM hδ
  have hn : 0 < (Fintype.card ι : ℝ) := by rw [hc]; positivity
  let B := ∑ i, (y i)⁻¹
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => (inv_pos.mpr (hb i).2.2.1).le
  have hp : 0 < (Fintype.card ι : ℝ)*M + B := by positivity
  obtain ⟨η,hη,hsmall⟩ := exists_between (lt_min hδ (inv_pos.mpr hp))
  obtain ⟨hδ',h'⟩ := lt_min_iff.mp hsmall
  have hlarge := (inv_lt_inv₀ (inv_pos.mpr hp) hη).mpr h'
  rw [inv_inv] at hlarge
  refine ⟨η,hη,hδ',lt_of_lt_of_le ?_ (Complex.im_le_norm _)⟩
  let f (t : ℝ) := (((t:ℂ)-η*I)⁻¹).im
  have fx : η⁻¹ ≤ ∑ i, f (x i) := by
    have nonneg (i) (_ : i ∈ Finset.univ) : 0 ≤ f (x i) := by
      simp only [f, Complex.inv_im, sub_im, ofReal_im, mul_I_im, ofReal_re, zero_sub, neg_neg]
      exact div_nonneg hη.le (normSq_nonneg _)
    have h := Finset.single_le_sum nonneg (Finset.mem_univ a)
    have e : f (x a) = η⁻¹ := by
      simp [f,ha,Complex.inv_im,Complex.normSq_apply]
    exact e ▸ h
  have fy : (∑ i, f (y i)) ≤ B := by
    apply Finset.sum_le_sum
    intro i _
    refine (Complex.im_le_norm _).trans ?_
    rw [norm_inv]
    exact inv_anti₀ (hb i).2.2.1 (by simpa using Complex.re_le_norm ((y i:ℂ)-η*I))
  rw [Complex.sub_im, OMA.S_mo_303960.resolvent, OMA.S_mo_303960.resolvent, Complex.smul_im, Complex.smul_im, smul_eq_mul,
    smul_eq_mul, ← mul_sub, Complex.im_sum, Complex.im_sum, lt_inv_mul_iff₀ hn]
  change (Fintype.card ι : ℝ)*M < (∑ i, f (x i)) - ∑ i, f (y i)
  linarith

end SpectralSeparation

theorem OMA.solution : type_of% @OMA.S_mo_303960.main :=
  ⟨SpectralSeparation.localGap, SpectralSeparation.tails⟩
