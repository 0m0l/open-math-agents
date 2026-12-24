import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @wholien
/-
Separated variables in the Adamczewski–Faverjon purity reduction.
Expand a polynomial as a finite sum of products of one-variable functions.
Uniqueness of their convergent power series permits extracting one coordinate
at a time. In the quotient by block relations, every scalar relation between
one block's coefficient sequences then holds between its specialized classes.
The basis argument below lets the other blocks supply quotient-valued weights.
-/

noncomputable section
namespace SeparatedBlocks
open Finset MvPolynomial FormalMultilinearSeries
open scoped NNReal ENNReal

abbrev K := ↥(algebraicClosure ℚ ℂ)

def Expands (f : ℂ → ℂ) (a : ℕ → K) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => algebraMap K ℂ (a n) * z ^ n) (f z)

lemma unique (c : ℕ → ℂ) (h : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => c n * z ^ n) 0) :
    c = 0 := by
  apply (ofScalars_series_eq_zero ℂ).mp
  apply HasFPowerSeriesAt.eq_zero (x := (0 : ℂ))
  refine ⟨↑(1 / 2 : ℝ≥0), ?_, by norm_num, ?_⟩
  · apply le_radius_of_summable
    simpa only [ofScalars_norm, norm_mul, norm_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, norm_div, norm_one, Complex.norm_ofNat] using
      (h (1 / 2) (by norm_num)).summable.norm
  · intro z hz
    have h' : ‖z‖ < 1 / 2 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hz
      simpa using hz
    simpa only [ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply] using
      h z (lt_trans h' (by norm_num))

lemma Expands.mul {f g : ℂ → ℂ} {a b : ℕ → K} (hf : Expands f a) (hg : Expands g b) :
    Expands (fun z => f z * g z) (fun n => ∑ k ∈ range (n+1), a k * b (n-k)) := by
  intro z hz
  have F := hf z hz
  have G := hg z hz
  have H := hasSum_sum_range_mul_of_summable_norm F.summable.norm G.summable.norm
  rw [F.tsum_eq, G.tsum_eq] at H
  apply H.congr_fun
  intro n
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [map_mul, show z ^ n = z ^ k * z ^ (n-k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
  ring

variable {A : Type} [CommRing A] [Algebra K A] {T : Type} [Fintype T]

lemma weighted (a : T → ℕ → K) (v w : T → A)
    (transfer : ∀ c : T → K, (∀ n, ∑ t, c t * a t n = 0) → ∑ t, c t • v t = 0)
    (h : ∀ n, ∑ t, a t n • w t = 0) : ∑ t, w t * v t = 0 := by
  classical
  let b := Module.Free.chooseBasis K A
  let S := univ.biUnion fun t => (b.repr (w t)).support
  have decomp (t : T) : w t = ∑ i ∈ S, b.coord i (w t) • b i := by
    have hs : (b.repr (w t)).support ⊆ S :=
      subset_biUnion_of_mem (fun u => (b.repr (w u)).support) (mem_univ t)
    simpa only [Module.Basis.coord_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs (fun i c => c • b i) (by simp)] using
      (b.linearCombination_repr (w t)).symm
  calc
    _ = ∑ t, ∑ i ∈ S, b i * (b.coord i (w t) • v t) := by
      apply sum_congr rfl
      intro t _
      conv_lhs => rw [decomp t, sum_mul]
      simp only [smul_mul_assoc, mul_smul_comm]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro i _
      rw [← mul_sum, transfer (fun t => b.coord i (w t)) _, mul_zero]
      intro n
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero, mul_comm] using
        congrArg (b.coord i) (h n)

variable {ι : Type}

lemma separate (f : T → ι → ℂ → ℂ) (a : T → ι → ℕ → K) (v : T → ι → A)
    (ha : ∀ t i, Expands (f t i) (a t i))
    (transfer : ∀ i (c : T → K), (∀ n, ∑ t, c t * a t i n = 0) → ∑ t, c t • v t i = 0)
    (s : Finset ι) (c : T → K)
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < 1) →
      ∑ t, algebraMap K ℂ (c t) * ∏ i ∈ s, f t i (z i) = 0) :
    ∑ t, c t • ∏ i ∈ s, v t i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    have hc : ∑ t, c t = 0 := by
      apply (algebraMap K ℂ).injective
      simpa [map_sum] using h 0 (by simp)
    simp [← sum_smul, hc]
  | @insert i s hi ih =>
    have step (n : ℕ) : ∑ t, (c t * a t i n) • ∏ j ∈ s, v t j = 0 := by
      apply ih
      intro z hz
      let r := fun t => ∏ j ∈ s, f t j (z j)
      let q := fun k => ∑ t, algebraMap K ℂ (c t * a t i k) * r t
      suffices q = 0 from congrFun this n
      apply unique
      intro x hx
      have he : ∑ t, (algebraMap K ℂ (c t) * r t) * f t i x = 0 := by
        have hu : ∀ j, ‖Function.update z i x j‖ < 1 := by
          intro j
          by_cases hj : j = i
          · simpa [hj] using hx
          · simpa [Function.update_of_ne hj] using hz j
        rw [← h _ hu]
        refine sum_congr rfl fun t _ => ?_
        have hr : ∏ j ∈ s, f t j (Function.update z i x j) = r t := by
          refine prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        rw [prod_insert hi, Function.update_self, hr]
        ring
      have hs := hasSum_sum (s := univ) fun t _ =>
        (ha t i x hx).mul_left (algebraMap K ℂ (c t) * r t)
      rw [he] at hs
      apply hs.congr_fun
      intro k
      dsimp [q]
      rw [sum_mul]
      refine sum_congr rfl fun t _ => ?_
      ring
    have hw := weighted (fun t => a t i) (fun t => v t i)
      (fun t => c t • ∏ j ∈ s, v t j) (transfer i) (fun n => by
        simpa only [smul_smul, mul_comm] using step n)
    simpa only [prod_insert hi, smul_mul_assoc, mul_smul_comm, mul_comm] using hw

structure Block {n : ℕ} (x : ℂ) (v : Fin n → ℂ) where
  f : ℂ → ℂ
  a : ℕ → K
  U : MvPolynomial (Fin n) K
  hs : Expands f a
  he : aeval v U = f x

variable {n : ℕ} {x : ℂ} {v : Fin n → ℂ}

def Block.unit (x : ℂ) (v : Fin n → ℂ) : Block x v where
  f := fun _ => 1
  a := fun k => if k = 0 then 1 else 0
  U := 1
  hs := by
    intro z _
    apply (hasSum_ite_eq 0 (1 : ℂ)).congr_fun
    intro k
    by_cases hk : k = 0 <;> simp [hk]
  he := map_one _

def Block.mul (b d : Block x v) : Block x v where
  f := fun z => b.f z * d.f z
  a := fun k => ∑ j ∈ range (k+1), b.a j * d.a (k-j)
  U := b.U * d.U
  hs := b.hs.mul d.hs
  he := by rw [map_mul, b.he, d.he]

lemma block_transfer (b : T → Block x v) (hx : ‖x‖ < 1)
    (ρ : MvPolynomial (Fin n) K →ₐ[K] A) (hρ : ∀ U, aeval v U = 0 → ρ U = 0)
    (c : T → K) (hc : ∀ k, ∑ t, c t * (b t).a k = 0) :
    ∑ t, c t • ρ (b t).U = 0 := by
  have hs := hasSum_sum (s := univ) fun t _ =>
    ((b t).hs x hx).mul_left (algebraMap K ℂ (c t))
  have hz : HasSum (fun _ : ℕ => (0 : ℂ)) (∑ t, algebraMap K ℂ (c t) * (b t).f x) := by
    apply hs.congr_fun
    intro k
    simpa only [map_zero, zero_mul, map_sum, map_mul, sum_mul, mul_assoc] using
      (congrArg (fun u => algebraMap K ℂ u * x ^ k) (hc k)).symm
  have he : aeval v (∑ t, c t • (b t).U) = 0 := by
    simp only [map_sum, map_smul, Block.he]
    simpa only [Algebra.smul_def] using hz.unique hasSum_zero
  simpa only [map_sum, map_smul] using hρ _ he

variable [Fintype ι] {m : ι → ℕ} {β : ι → ℂ} {V : ∀ i, Fin (m i) → ℂ}
  {ρ : ∀ i, MvPolynomial (Fin (m i)) K →ₐ[K] A}

def Rep (β : ι → ℂ) (V : ∀ i, Fin (m i) → ℂ)
    (ρ : ∀ i, MvPolynomial (Fin (m i)) K →ₐ[K] A) (F : (ι → ℂ) → ℂ) (y : A) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (c : T → K) (b : T → ∀ i, Block (β i) (V i)),
    (∀ z, F z = ∑ t, algebraMap K ℂ (c t) * ∏ i, (b t i).f (z i)) ∧
    y = ∑ t, c t • ∏ i, ρ i (b t i).U

variable {F G : (ι → ℂ) → ℂ} {y w : A}

lemma Rep.const (c : K) : Rep β V ρ (fun _ => algebraMap K ℂ c) (algebraMap K A c) := by
  refine ⟨Unit, inferInstance, fun _ => c, fun _ i => Block.unit (β i) (V i), ?_, ?_⟩ <;>
    simp [Block.unit, Algebra.smul_def]

lemma Rep.add (h : Rep β V ρ F y) (k : Rep β V ρ G w) : Rep β V ρ (fun z => F z + G z) (y+w) := by
  obtain ⟨S, _, c, b, hf, hy⟩ := h
  obtain ⟨T, _, d, e, hg, hw⟩ := k
  refine ⟨S ⊕ T, inferInstance, Sum.elim c d, Sum.elim b e, ?_, ?_⟩ <;>
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hf, hg, hy, hw, forall_const]

lemma Rep.factor (h : Rep β V ρ F y) (i : ι) (d : Block (β i) (V i)) :
    Rep β V ρ (fun z => F z * d.f (z i)) (y * ρ i d.U) := by
  classical
  obtain ⟨T, _, c, b, hf, hy⟩ := h
  let e : ∀ j, Block (β j) (V j) := Function.update (fun j => Block.unit (β j) (V j)) i d
  have pe (z : ι → ℂ) : ∏ j, (e j).f (z j) = d.f (z i) := by
    rw [prod_eq_single i]
    · simp [e]
    · intro j _ hj; simp [e, Function.update_of_ne hj, Block.unit]
    · simp
  have pu : ∏ j, ρ j (e j).U = ρ i d.U := by
    rw [prod_eq_single i]
    · simp [e]
    · intro j _ hj; simp [e, Function.update_of_ne hj, Block.unit]
    · simp
  refine ⟨T, inferInstance, c, fun t j => (b t j).mul (e j), ?_, ?_⟩
  · intro z
    simp only [hf, Block.mul, prod_mul_distrib, pe, sum_mul, mul_assoc]
  · simp only [hy, Block.mul, map_mul, prod_mul_distrib, pu, sum_mul, smul_mul_assoc]

lemma Rep.vanish (h : Rep β V ρ F y) (hx : ∀ i, ‖β i‖ < 1)
    (hρ : ∀ i U, aeval (V i) U = 0 → ρ i U = 0)
    (hz : ∀ z, (∀ i, ‖z i‖ < 1) → F z = 0) : y = 0 := by
  obtain ⟨T, _, c, b, hf, hy⟩ := h
  rw [hy]
  exact separate (fun t i => (b t i).f) (fun t i => (b t i).a)
    (fun t i => ρ i (b t i).U) (fun t i => (b t i).hs)
    (fun i => block_transfer (fun t => b t i) (hx i) (ρ i) (hρ i)) univ c
    (fun z h => (hf z).symm.trans (hz z h))

def Block.param (b : K) (v : Fin n → ℂ) : Block (algebraMap K ℂ b) v where
  f := id
  a := fun k => if k = 1 then 1 else 0
  U := C b
  hs := by
    intro z _
    apply (hasSum_ite_eq 1 z).congr_fun
    intro k
    by_cases hk : k = 1 <;> simp [hk]
  he := aeval_C v b

lemma coefficients (b : ι → K) (P : MvPolynomial ι K) :
    Rep (fun i => algebraMap K ℂ (b i)) V ρ (fun z => aeval z P)
      (algebraMap K A (eval b P)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [aeval_C, eval_C] using (Rep.const (β := fun i => algebraMap K ℂ (b i))
      (V := V) (ρ := ρ) c)
  | add P Q hp hq => simpa only [map_add] using hp.add hq
  | mul_X P i hp =>
    have hC : ρ i (C (b i)) = algebraMap K A (b i) := (ρ i).commutes _
    simpa only [map_mul, aeval_X, eval_X, Block.param, id_eq, hC] using
      hp.factor i (Block.param (b i) (V i))

lemma represent (b : ι → K) (g : ∀ i, Fin (m i) → ℂ → ℂ)
    (hg : ∀ i j, ∃ a, Expands (g i j) a)
    (π : MvPolynomial (Σ i, Fin (m i)) K →ₐ[K] A)
    (P : MvPolynomial (Σ i, Fin (m i)) (MvPolynomial ι K)) :
    Rep (fun i => algebraMap K ℂ (b i))
      (fun i j => g i j (algebraMap K ℂ (b i)))
      (fun i => π.comp (rename (Sigma.mk (β := fun j => Fin (m j)) i)))
      (fun z => eval₂ (aeval z).toRingHom (fun p => g p.1 p.2 (z p.1)) P)
      (π (MvPolynomial.map (eval b) P)) := by
  let v := fun i j => g i j (algebraMap K ℂ (b i))
  let r := fun i => π.comp (rename (Sigma.mk (β := fun j => Fin (m j)) i))
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : π (C (eval b c)) = algebraMap K A (eval b c) := π.commutes _
    simp only [eval₂_C, map_C, hC]
    exact coefficients (V := v) (ρ := r) b c
  | add P Q hp hq => simpa only [eval₂_add, map_add] using hp.add hq
  | mul_X P p hp =>
    obtain ⟨a, ha⟩ := hg p.1 p.2
    let d : Block (algebraMap K ℂ (b p.1)) (v p.1) :=
      ⟨g p.1 p.2, a, X p.2, ha, aeval_X _ _⟩
    simpa only [eval₂_mul, eval₂_X, map_mul, map_X, d, AlgHom.comp_apply, rename_X]
      using hp.factor p.1 d

lemma expands_nat (a : ℕ → ℕ) (B : ℕ) (h : ∀ k, a k ≤ B) :
    Expands (fun z => ∑' k, (a k : ℂ) * z ^ k) (fun k => (a k : K)) := by
  intro z hz
  simp only [map_natCast]
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (B : ℝ))
  intro k
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h k) (by positivity)

end SeparatedBlocks

open SeparatedBlocks MvPolynomial

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro ι _ m B a β G hβ ha Qt hQt
  let b := fun i => algebraMap ℚ K (β i)
  have hb (i : ι) : algebraMap K ℂ (b i) = (β i : ℂ) := by simp [b]
  let V := fun i j => G i j (β i : ℂ)
  let I : Ideal (MvPolynomial (Σ i, Fin (m i)) K) :=
    Ideal.span {P | ∃ (i : ι) (U : MvPolynomial (Fin (m i)) K),
      P = MvPolynomial.rename (Sigma.mk i) U ∧ MvPolynomial.aeval (V i) U = 0}
  change MvPolynomial.map (eval b) Qt ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := represent (A := MvPolynomial (Σ i, Fin (m i)) K ⧸ I) b G
    (fun i j => ⟨_, expands_nat (a i j) (B i) (ha i j)⟩)
    (Ideal.Quotient.mkₐ K I) Qt
  refine h.vanish ?_ ?_ hQt
  · intro i
    rw [hb, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast (hβ i).1 : 0 < (β i : ℝ))]
    exact_mod_cast (hβ i).2
  · intro i U hu
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    exact ⟨i, U, rfl, by simpa only [hb, V] using hu⟩

end
