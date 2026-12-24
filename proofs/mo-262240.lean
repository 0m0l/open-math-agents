import OMAStatements.S_mo_262240

open OMA.S_mo_262240 MvPolynomial

namespace Pencil

noncomputable section

def cut (n : ℕ) : Equation →ₐ[ℂ] Equation :=
  aeval (fun i : Fin 5 => if i.val < n then 0 else X i)

lemma chain (n : ℕ) (hn : n < 5) :
    RingHom.ker (cut n) < RingHom.ker (cut (n+1)) := by
  have he : (cut (n+1)).comp (cut n) = cut (n+1) := by
    ext i
    by_cases h : i.val < n
    · simp [cut, h, Nat.le_of_lt h]
    · simp [cut, h]
  refine lt_of_le_not_ge (fun p hp => ?_) ?_
  · change cut n p = 0 at hp
    change cut (n+1) p = 0
    exact (DFunLike.congr_fun he p).symm.trans (by simp [hp])
  · intro h
    let i : Fin 5 := ⟨n, hn⟩
    have hm : X i ∈ RingHom.ker (cut (n+1)) := by
      simp [RingHom.mem_ker, cut, i]
    have := h hm
    simp [RingHom.mem_ker, cut, i] at this

lemma lower (n : ℕ) (hn : n ≤ 5) :
    (n : ℕ∞) ≤ (RingHom.ker (cut n)).height := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := RingHom.ker_isPrime (cut n)
    have := RingHom.ker_isPrime (cut (n+1))
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih (by omega)) _).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (chain n hn))

lemma atOrigin {f : Equation} {d : ℕ} (h : f.IsHomogeneous d) (hd : d ≠ 0) :
    eval (0 : Point) f = 0 := by
  rw [eval_zero, constantCoeff_eq]
  exact h.coeff_eq_zero (by simp [Ne.symm hd])

lemma common {f g w : Equation} (hf : f.IsHomogeneous 3)
    (hg : g.IsHomogeneous 2) (hw : w.IsHomogeneous 5) :
    ∃ x : Point, x ≠ 0 ∧ eval x f = 0 ∧ eval x g = 0 ∧ eval x w = 0 := by
  classical
  by_contra! h
  let s : Finset Equation := {f,g,w}
  let I := Ideal.span (s : Set Equation)
  have hi : I ≤ RingHom.ker (eval (0 : Point)) := by
    apply Ideal.span_le.mpr
    simp [s, Set.insert_subset_iff, RingHom.mem_ker, -eval_zero, atOrigin hf (by decide),
      atOrigin hg (by decide), atOrigin hw (by decide)]
  have := RingHom.ker_isPrime (eval (0 : Point))
  obtain ⟨p,hp,-⟩ := Ideal.exists_minimalPrimes_le hi
  have hz : RingHom.ker (cut 5) ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro q hq
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    have hh := mem_zeroLocus_iff.mp hx
    rw [aeval_eq_eval] at hh
    have hx0 : x = 0 := by
      by_contra hx0
      exact h x hx0 (hh f (Ideal.subset_span (by simp [s])))
        (hh g (Ideal.subset_span (by simp [s]))) (hh w (Ideal.subset_span (by simp [s])))
    subst x
    have he : (aeval (0 : Point)).comp (cut 5) = aeval (0 : Point) := by
      ext i
      simp [cut]
    change cut 5 q = 0 at hq
    exact (DFunLike.congr_fun he q).symm.trans (by simp [hq])
  have hle : I.radical ≤ p := (Ideal.radical_mono hp.1.2).trans_eq hp.1.1.isRadical.radical
  have hh := (lower 5 le_rfl).trans ((Ideal.height_mono (hz.trans hle)).trans
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := s) hp))
  have hs : s.card ≤ 3 := by
    unfold s
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (by
      simpa using Finset.card_insert_le g ({w} : Finset Equation)))
  have : 5 ≤ s.card := by exact_mod_cast hh
  omega

def W : Equation := ∑ i : Fin 5, X i ^ 5

lemma homW : W.IsHomogeneous 5 := by
  exact IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X ℂ i).pow 5)

lemma derivW (x : Point) (i : Fin 5) : eval x (pderiv i W) = 5 * x i ^ 4 := by
  simp [W, map_sum, pderiv_X, Pi.single_apply]

lemma coord {x : Point} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

lemma smoothW : SmoothEquation W := by
  constructor
  · intro h
    have := derivW (fun _ => 1) 0
    norm_num [h] at this
  · intro x hx _
    obtain ⟨i,hi⟩ := coord hx
    exact ⟨i, by rw [derivW]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hi)⟩

lemma grad (f g : Equation) (t : ℂ) (x : Point) (i : Fin 5) :
    eval x (pderiv i (fiber f g W t)) =
      eval x (pderiv i (f * g)) + t * (5 * x i ^ 4) := by
  unfold fiber
  rw [map_add, pderiv_mul (f := C t), pderiv_C, zero_mul, zero_add,
    map_add, map_mul (eval x), eval_C, derivW]

lemma nonzero {f g : Equation} (hf : f ≠ 0) (hg : g ≠ 0)
    {x : Point} (hx : x ≠ 0) (hxf : eval x f = 0) (hxg : eval x g = 0)
    (t : ℂ) : fiber f g W t ≠ 0 := by
  by_cases ht : t = 0
  · simpa [ht, fiber] using mul_ne_zero hf hg
  obtain ⟨i,hi⟩ := coord hx
  intro h
  have he := grad f g t x i
  simp [h, hxf, hxg, ht, hi] at he

abbrev D := {d : Fin 5 →₀ ℕ // d.degree = 16}

instance : Finite D :=
  ((Finsupp.finite_of_degree_le (σ := Fin 5) 16).subset
    (show {d | d.degree = 16} ⊆ _ from fun _ h => le_of_eq h)).to_subtype

def vec (x : Point) (d : D) : ℂ := eval x (monomial d.val 1)

def row (q : Equation) : (D → ℂ) →ₗ[ℂ] ℂ :=
  ∑ e ∈ q.support, if h : e.degree = 16 then
    coeff e q • LinearMap.proj (⟨e,h⟩ : D) else 0

lemma row_eval {q : Equation} (h : q.IsHomogeneous 16) (x : Point) :
    row q (vec x) = eval x q := by
  unfold row
  conv_rhs => rw [q.as_sum, map_sum]
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : e.degree = 16 := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.mp he)
  simp [hd, vec, eval_monomial]

lemma splitD (d : D) : ∃ (i : Fin 5) (e : Fin 5 →₀ ℕ),
    e.degree = 12 ∧ d.val = e + Finsupp.single i 4 := by
  have h : ∃ i, 4 ≤ d.val i := by
    by_contra! hn
    have hh := d.property
    have hb : ∑ i, d.val i ≤ ∑ _i : Fin 5, 3 :=
      Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (hn i)
    rw [← Finsupp.degree_eq_sum, hh] at hb
    norm_num at hb
  obtain ⟨i,hi⟩ := h
  have hl : Finsupp.single i 4 ≤ d.val := Finsupp.single_le_iff.mpr hi
  obtain ⟨e,he⟩ := exists_add_of_le hl
  rw [add_comm] at he
  refine ⟨i,e,?_,he⟩
  have hh := d.property
  rw [he, map_add, Finsupp.degree_single] at hh
  omega

lemma vec_ne {x : Point} (hx : x ≠ 0) : vec x ≠ 0 := by
  obtain ⟨i,hi⟩ := coord hx
  intro h
  have he := congrFun h (⟨Finsupp.single i 16, Finsupp.degree_single i 16⟩ : D)
  simp [vec, ← X_pow_eq_monomial, hi] at he

lemma badFinite {f g : Equation} (hfg : (f*g).IsHomogeneous 5)
    (hne : ∀ t, fiber f g W t ≠ 0) :
    {t : ℂ | ¬ SmoothEquation (fiber f g W t)}.Finite := by
  choose i e he hd using splitD
  let q : D → Equation := fun d => monomial (e d) 1 * pderiv (i d) (f*g)
  have hq (d : D) : (q d).IsHomogeneous 16 :=
    (isHomogeneous_monomial (1 : ℂ) (he d)).mul hfg.pderiv
  let T : Module.End ℂ (D → ℂ) := LinearMap.pi (fun d => row (q d))
  have hinj : Function.Injective (fun t : ℂ => -(t * 5)) :=
    fun a b h => mul_right_cancel₀ (by norm_num : (5 : ℂ) ≠ 0) (neg_injective h)
  refine (T.finite_hasEigenvalue.preimage hinj.injOn).subset ?_
  intro t ht
  change ¬ SmoothEquation _ at ht
  unfold SmoothEquation at ht
  rw [and_iff_right (hne t)] at ht
  push Not at ht
  obtain ⟨x,hx,_,hs⟩ := ht
  change T.HasEigenvalue (-(t * 5))
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := vec x)
  refine Module.End.hasEigenvector_iff.mpr ⟨?_,vec_ne hx⟩
  rw [Module.End.mem_eigenspace_iff]
  funext d
  change row (q d) (vec x) = -(t * 5) * vec x d
  rw [row_eval (hq d)]
  have hs' := hs (i d)
  rw [grad] at hs'
  unfold q vec
  rw [map_mul, eq_neg_of_add_eq_zero_left hs', hd d, monomial_add_single,
    map_mul, map_pow, eval_X]
  ring

abbrev A := MvPolynomial (Fin 5) (Polynomial ℂ)

lemma specialize (f g w : Equation) (t : ℂ) :
    map (Polynomial.evalRingHom t) (totalEquation f g w) = fiber f g w t := by
  have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
    ext z
    simp
  simp [totalEquation, fiber, map_map, he, MvPolynomial.map_id]

lemma cancelPrime {f g w : Equation} (hne : ∀ t, fiber f g w t ≠ 0)
    {r : Polynomial ℂ} (hr : Irreducible r) (y : A)
    (hy : totalEquation f g w ∣ C r * y) : totalEquation f g w ∣ y := by
  have hp : Prime (C r : A) := (MvPolynomial.prime_C_iff _).mpr hr.prime
  have hn : ¬ (C r ∣ totalEquation f g w) := by
    obtain ⟨t,ht⟩ := Complex.exists_root (Polynomial.degree_pos_of_irreducible hr)
    intro h
    have hh := map_dvd (map (Polynomial.evalRingHom t)) h
    rw [specialize, map_C, Polynomial.coe_evalRingHom, show Polynomial.eval t r = 0 from ht,
      map_zero, zero_dvd_iff] at hh
    exact hne _ hh
  obtain ⟨z,hz⟩ := hy
  obtain ⟨b,hb⟩ := (hp.dvd_or_dvd (show C r ∣ totalEquation f g w * z from ⟨y,hz.symm⟩)).resolve_left hn
  refine ⟨b, mul_left_cancel₀ hp.ne_zero ?_⟩
  rw [hz, hb, mul_left_comm]

lemma flat {f g w : Equation} (hne : ∀ t, fiber f g w t ≠ 0) :
    Module.Flat (Polynomial ℂ) (A ⧸ Ideal.span {totalEquation f g w}) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot, Module.isTorsionFree_iff_smul_eq_zero]
  intro r
  induction r using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun _ _ => Or.inl rfl
  | unit u hu => exact fun _ h => Or.inr (hu.smul_eq_zero.mp h)
  | mul a i ha hi ih =>
    intro y hy
    right
    rw [mul_smul] at hy
    apply (ih y · |>.resolve_left ha)
    generalize a • y = z at *
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    let I : Ideal A := Ideal.span {totalEquation f g w}
    have hm : i • Ideal.Quotient.mk I b = Ideal.Quotient.mk I (C i * b) := by
      rw [← MvPolynomial.smul_eq_C_mul]
      exact (map_smul (Ideal.Quotient.mkₐ (Polynomial ℂ) I) i b).symm
    rw [hm] at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy ⊢
    exact cancelPrime hne hi b hy

lemma central {f g w : Equation} (hf : SmoothEquation f) (hg : SmoothEquation g)
    (x : Point) (hx : x ≠ 0) :
    CentralSingular f g w x ↔ eval x f = 0 ∧ eval x g = 0 ∧ eval x w = 0 := by
  simp only [CentralSingular, fiber, map_zero, zero_mul, add_zero, pderiv_mul, map_add,
    map_mul, mul_eq_zero]
  constructor
  · rintro ⟨h,hs,hw⟩
    rcases h with h | h
    · obtain ⟨i,hi⟩ := hf.2 x hx h
      exact ⟨h, by simpa [h,hi] using hs i, hw⟩
    · obtain ⟨i,hi⟩ := hg.2 x hx h
      exact ⟨by simpa [h,hi] using hs i, h, hw⟩
  · rintro ⟨h,k,l⟩
    simp [h,k,l]

end

end Pencil

open Pencil

theorem OMA.solution : type_of% @OMA.S_mo_262240.main := by
  intro f g hf hg sf sg _
  obtain ⟨x,hx,hxf,hxg,hxw⟩ := common hf hg homW
  have hn := nonzero sf.1 sg.1 hx hxf hxg
  have hp : (f*g).IsHomogeneous 5 := hf.mul hg
  refine ⟨W, homW, smoothW, flat hn, fun t => ⟨hp.add (homW.C_mul t), hn t⟩,
    ?_, badFinite hp hn, central sf sg, x, hx, (central sf sg x hx).mpr ⟨hxf,hxg,hxw⟩⟩
  intro y _
  simp [fiber]
