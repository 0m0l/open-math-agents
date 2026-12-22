import OMAStatements.S_mo_104559
import Mathlib
-- Credit: @pankajarm
open Topology

namespace OMA.X260A

open OMA.S_mo_104559

noncomputable def ch (t : ℝ) (n : ℤ) : ℂ := Complex.exp (((n : ℝ) * t : ℝ) * Complex.I)

lemma ch_norm (t : ℝ) (n : ℤ) : ‖ch t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ch_add (t : ℝ) (a b : ℤ) : ch t (a + b) = ch t a * ch t b := by
  unfold ch; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ch_zero (t : ℝ) : ch t 0 = 1 := by simp [ch]

lemma ch_at_zero (n : ℤ) : ch 0 n = 1 := by simp [ch]

lemma sm_iff (f : Seq) (c : ℤ → ℂ) (hn : ∀ a, ‖c a‖ = 1) :
    Summable (fun n => f n * c n) ↔ Summable f := by
  rw [← summable_norm_iff, ← summable_norm_iff (E := ℂ)]
  simp [hn]

def eqv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (q.1 + q.2, q.1)
  invFun p := (p.2, p.1 - p.2)
  left_inv q := by simp
  right_inv p := by simp

lemma key (f g : Seq) (hf : Summable f) (hg : Summable g) (c : ℤ → ℂ)
    (hc : ∀ a b, c (a + b) = c a * c b) (hn : ∀ a, ‖c a‖ = 1) :
    Summable (fun p : ℤ × ℤ => f p.2 * g (p.1 - p.2) * c p.1) ∧
    ∑' p : ℤ × ℤ, f p.2 * g (p.1 - p.2) * c p.1 = (∑' k, f k * c k) * (∑' m, g m * c m) := by
  have hcomp : (fun p : ℤ × ℤ => f p.2 * g (p.1 - p.2) * c p.1) ∘ eqv =
      fun q : ℤ × ℤ => (f q.1 * c q.1) * (g q.2 * c q.2) := by
    funext q; simp only [Function.comp, eqv, Equiv.coe_fn_mk, add_sub_cancel_left, hc]; ring
  have h1 : Summable fun k => ‖f k * c k‖ := by
    simpa [norm_mul, hn] using (summable_norm_iff.mpr hf)
  have h2 : Summable fun k => ‖g k * c k‖ := by
    simpa [norm_mul, hn] using (summable_norm_iff.mpr hg)
  have hs := summable_mul_of_summable_norm h1 h2
  rw [← hcomp] at hs
  refine ⟨eqv.summable_iff.mp hs, ?_⟩
  rw [tsum_mul_tsum_of_summable_norm h1 h2, ← hcomp]
  exact (Equiv.tsum_eq eqv _).symm

lemma conv_summable (f g : Seq) (hf : Summable f) (hg : Summable g) : Summable (conv f g) := by
  have := (key f g hf hg (fun _ => 1) (fun _ _ => by simp) (fun _ => by simp)).1.prod
  simp only [mul_one] at this
  exact this

noncomputable def psiF (f : Seq) (t : ℝ) : ℂ := ∑' n : ℤ, f n * ch t n

lemma psi_cont (f : Seq) : Continuous (psiF f) := by
  by_cases hf : Summable f
  · have hn := summable_norm_iff.mpr hf
    refine continuous_tsum (u := fun n => ‖f n‖) (fun n => ?_) hn (fun n t => ?_)
    · unfold ch; fun_prop
    · rw [norm_mul, ch_norm, mul_one]
  · have : psiF f = fun _ => 0 := by
      funext t
      exact tsum_eq_zero_of_not_summable (fun h => hf ((sm_iff f _ (ch_norm t)).mp h))
    rw [this]; exact continuous_const

noncomputable def Psi (f : Seq) : C(ℝ, ℂ) := ⟨psiF f, psi_cont f⟩

lemma Psi_apply (f : Seq) (t : ℝ) : Psi f t = ∑' n : ℤ, f n * ch t n := rfl

lemma Psi_sub (f g : Seq) (hf : Summable f) (hg : Summable g) : Psi (f - g) = Psi f - Psi g := by
  ext t
  simp only [ContinuousMap.sub_apply, Psi_apply]
  rw [← ((sm_iff f _ (ch_norm t)).mpr hf).tsum_sub ((sm_iff g _ (ch_norm t)).mpr hg)]
  congr 1; funext n; simp only [Pi.sub_apply]; ring

lemma Psi_zero : Psi 0 = 0 := by
  ext t; simp [Psi_apply]

lemma Psi_delta (a : ℤ) (t : ℝ) : Psi (delta a) t = ch t a := by
  rw [Psi_apply, tsum_eq_single a]
  · simp [delta]
  · intro n hn; simp [delta, hn]

lemma Psi_one : Psi (delta 0) = 1 := by
  ext t; rw [Psi_delta, ch_zero]; rfl

lemma Psi_conv (f g : Seq) (hf : Summable f) (hg : Summable g) :
    Psi (conv f g) = Psi f * Psi g := by
  ext t
  obtain ⟨hs, he⟩ := key f g hf hg (ch t) (ch_add t) (ch_norm t)
  simp only [ContinuousMap.mul_apply, Psi_apply]
  rw [← he, hs.tsum_prod]
  congr 1; funext n
  rw [conv, ← tsum_mul_right]

def pull (p : Ideal C(ℝ, ℂ)) : Set Seq := {f | Summable f ∧ Psi f ∈ p}

lemma pull_prime (p : Ideal C(ℝ, ℂ)) (hp : p.IsPrime) : Prime (pull p) where
  inside f h := h.1
  zero := ⟨summable_zero, by rw [Psi_zero]; exact p.zero_mem⟩
  sub f hf g hg := ⟨hf.1.sub hg.1, by rw [Psi_sub f g hf.1 hg.1]; exact p.sub_mem hf.2 hg.2⟩
  absorb f hf g hg := ⟨⟨conv_summable f g hf.1 hg, by
      rw [Psi_conv f g hf.1 hg]; exact p.mul_mem_right _ hf.2⟩,
    ⟨conv_summable g f hg hf.1, by rw [Psi_conv g f hg hf.1]; exact p.mul_mem_left _ hf.2⟩⟩
  proper h := by
    have := h.2
    rw [Psi_one] at this
    exact hp.ne_top ((Ideal.eq_top_iff_one p).mpr this)
  prime f g hf hg h := by
    have := h.2
    rw [Psi_conv f g hf hg] at this
    rcases hp.mem_or_mem this with h1 | h1
    · exact Or.inl ⟨hf, h1⟩
    · exact Or.inr ⟨hg, h1⟩

noncomputable def ev0 : C(ℝ, ℂ) →+* ℂ where
  toFun F := F 0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma delta_summable (a : ℤ) : Summable (delta a) := (hasSum_ite_eq a (1 : ℂ)).summable

lemma exp_ne (d : ℝ) (h0 : 0 < d) (h1 : d ≤ 1) : Complex.exp ((d : ℂ) * Complex.I) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have him := congrArg Complex.im hn
  simp at him
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith
  · subst hn0; simp at him; linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith

lemma nzd : Psi (delta 1 - delta 0) ∈ nonZeroDivisors C(ℝ, ℂ) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  ext t
  by_contra hyt
  have hU : IsOpen {s : ℝ | y s ≠ 0} := isOpen_compl_singleton.preimage y.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t hyt
  have key2 : ∀ s, y s ≠ 0 → Complex.exp ((s : ℂ) * Complex.I) = 1 := by
    intro s hs
    have := congrArg (fun F : C(ℝ, ℂ) => F s) hy
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply] at this
    rw [Psi_sub _ _ (delta_summable 1) (delta_summable 0)] at this
    simp only [ContinuousMap.sub_apply, Psi_delta, ch_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs
    · have : ch s 1 = 1 := sub_eq_zero.mp h
      simpa [ch] using this
  set d := min (ε / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdε : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmem : t + d ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith
  have e1 := key2 t hyt
  have e2 := key2 (t + d) (hball hmem)
  apply exp_ne d hd0 hd1
  have : Complex.exp (((t + d : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) * Complex.exp ((d : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, e1, one_mul] at e2
  exact e2

lemma opens_mono (P Q : Spec) (h : P.val ⊆ Q.val) (U : Set Spec) (hU : IsOpen U) :
    Q ∈ U → P ∈ U := by
  induction hU with
  | basic s hs =>
    obtain ⟨f, -, rfl⟩ := hs
    exact fun hQ hP => hQ (h hP)
  | univ => exact fun _ => trivial
  | inter s t _ _ ihs iht => exact fun hQ => ⟨ihs hQ.1, iht hQ.2⟩
  | sUnion S _ ih =>
    rintro ⟨s, hs, hq⟩
    exact ⟨s, hs, ih s hs hq⟩

theorem chainP : ∃ P Q : Spec, P.val ⊂ Q.val := by
  let m : Ideal C(ℝ, ℂ) := RingHom.ker ev0
  have hm : m.IsPrime := RingHom.ker_isPrime ev0
  obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := m) bot_le
  have hpp : p.IsPrime := hp.1.1
  have hdis := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp
  refine ⟨⟨pull p, pull_prime p hpp⟩, ⟨pull m, pull_prime m hm⟩, ?_, ?_⟩
  · intro f hf; exact ⟨hf.1, hpm hf.2⟩
  · intro hsub
    have hx : delta 1 - delta 0 ∈ pull m := by
      refine ⟨(delta_summable 1).sub (delta_summable 0), ?_⟩
      show ev0 _ = 0
      show (Psi (delta 1 - delta 0)) 0 = 0
      rw [Psi_sub _ _ (delta_summable 1) (delta_summable 0)]
      simp only [ContinuousMap.sub_apply, Psi_delta, ch_at_zero, sub_self]
    have := (hsub hx).2
    exact Set.disjoint_left.mp hdis this nzd

theorem notT2 : ¬ T2Space Spec := by
  intro hT
  obtain ⟨P, Q, hPQ⟩ := chainP
  have hne : P ≠ Q := fun h => hPQ.2 (h ▸ le_refl _)
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := t2_separation hne
  have := opens_mono P Q hPQ.1 V hV hQV
  exact Set.disjoint_left.mp hUV hPU this

theorem solve : Infinite ℤ ∧ (∀ n : ℤ, (Set.range fun m : ℤ => m + n - m).Finite) ∧
    (∃ P Q : Spec, P.val ⊂ Q.val) ∧ ¬ T2Space Spec := by
  refine ⟨inferInstance, fun n => ?_, chainP, notT2⟩
  have : (Set.range fun m : ℤ => m + n - m) = {n} := by
    ext x; simp [eq_comm]
  rw [this]; exact Set.finite_singleton n

end OMA.X260A

theorem OMA.solution : type_of% @OMA.S_mo_104559.main := OMA.X260A.solve
