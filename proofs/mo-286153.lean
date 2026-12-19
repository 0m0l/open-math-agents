import OMAStatements.S_mo_286153

open OMA.S_mo_286153

namespace OMA.P_mo_286153

open Polynomial

def S : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  zero_mem' := differentiable_const _
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := Differentiable.const_smul hf c

noncomputable def D : Module.End ℂ S where
  toFun f := ⟨deriv f.1, f.2.deriv⟩
  map_add' f g := by
    ext x
    exact deriv_add (f.2 x) (g.2 x)
  map_smul' c f := by
    ext x
    exact deriv_const_smul c (f.2 x)

noncomputable def E (a : ℂ) (k : ℕ) : S :=
  ⟨fun z => z ^ k * Complex.exp (a * z), by change Differentiable ℂ (fun z : ℂ => z ^ k * Complex.exp (a * z)); fun_prop⟩

noncomputable def W : Submodule ℂ S :=
  Submodule.span ℂ {g | ∃ a : ℂ, a ≠ 0 ∧ ∃ k : ℕ, g = E a k}

lemma e_mem (a : ℂ) (ha : a ≠ 0) (k : ℕ) : E a k ∈ W :=
  Submodule.subset_span ⟨a, ha, k, rfl⟩

noncomputable def L (a : ℂ) : Module.End ℂ S := D - a • 1

lemma l_zero (a b : ℂ) : L a (E b 0) = (b - a) • E b 0 := by
  ext x
  have h : HasDerivAt (fun z : ℂ => Complex.exp (b*z)) (Complex.exp (b*x) * (b * 1)) x := ((hasDerivAt_id x).const_mul b).cexp
  change deriv (fun z : ℂ => z ^ 0 * Complex.exp (b * z)) x - a * (x ^ 0 * Complex.exp (b*x)) = _
  simp only [pow_zero, one_mul]
  rw [h.deriv]
  change _ = (b-a) * (x^0 * Complex.exp (b*x))
  ring

lemma l_succ (a b : ℂ) (k : ℕ) :
    L a (E b (k+1)) = (k+1 : ℕ) • E b k + (b-a) • E b (k+1) := by
  ext x
  have h : HasDerivAt (fun z : ℂ => z^(k+1) * Complex.exp (b*z)) ((↑(k+1) : ℂ) * x^(k+1-1) * 1 * Complex.exp (b*x) + x^(k+1) * (Complex.exp (b*x) * (b*1))) x := ((hasDerivAt_id x).pow (k+1)).mul (((hasDerivAt_id x).const_mul b).cexp)
  change deriv (fun z : ℂ => z ^ (k+1) * Complex.exp (b * z)) x - a * (x ^ (k+1) * Complex.exp (b*x)) = _
  rw [h.deriv]
  change _ = (k+1) • (x^k * Complex.exp (b*x)) + (b-a) * (x^(k+1) * Complex.exp (b*x))
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one, nsmul_eq_mul]
  ring

lemma preimage_gen (a b : ℂ) (hb : b ≠ 0) (k : ℕ) :
    ∃ g ∈ W, L a g = E b k := by
  by_cases h : a = b
  · subst a
    refine ⟨(↑(k+1) : ℂ)⁻¹ • E b (k+1), W.smul_mem _ (e_mem b hb _), ?_⟩
    rw [map_smul, l_succ]
    simp only [sub_self, zero_smul, add_zero, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k), one_smul]
  · have hn : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    induction k with
    | zero =>
      refine ⟨(b-a)⁻¹ • E b 0, W.smul_mem _ (e_mem b hb _), ?_⟩
      rw [map_smul, l_zero, smul_smul, inv_mul_cancel₀ hn, one_smul]
    | succ k ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      refine ⟨(b-a)⁻¹ • (E b (k+1) - (k+1) • g),
        W.smul_mem _ (W.sub_mem (e_mem b hb _) (W.nsmul_mem hg _)), ?_⟩
      rw [map_smul, map_sub, map_nsmul, hg', l_succ]
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hn, one_smul]

lemma preimage_w (a : ℂ) (f : S) (hf : f ∈ W) : ∃ g ∈ W, L a g = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,hb,k,rfl⟩ := hx
    exact preimage_gen a b hb k
  | zero => exact ⟨0, W.zero_mem, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hux⟩ := hx
    obtain ⟨v,hv,hvy⟩ := hy
    exact ⟨u+v, W.add_mem hu hv, by rw [map_add,hux,hvy]⟩
  | smul c x _ hx =>
    obtain ⟨u,hu,hux⟩ := hx
    exact ⟨c • u, W.smul_mem c hu, by rw [map_smul,hux]⟩

lemma kernel_l (a : ℂ) (ha : a ≠ 0) (f : S) (h : L a f = 0) : f ∈ W := by
  have hd (x : ℂ) : deriv f.1 x = a * f.1 x := by
    have hh := congrArg (fun g : S => g.1 x) h
    change deriv f.1 x - a * f.1 x = 0 at hh
    exact sub_eq_zero.mp hh
  let g : ℂ → ℂ := fun z => f.1 z * Complex.exp (-a * z)
  have hg (x : ℂ) : HasDerivAt g 0 x := by
    have hh : HasDerivAt g (deriv f.1 x * Complex.exp (-a*x) + f.1 x * (Complex.exp (-a*x) * (-a*1))) x :=
      (f.2 x).hasDerivAt.mul (((hasDerivAt_id x).const_mul (-a)).cexp)
    rwa [show deriv f.1 x * Complex.exp (-a*x) + f.1 x * (Complex.exp (-a*x) * (-a*1)) = 0 by rw [hd]; ring] at hh
  have hc (x : ℂ) : g x = g 0 := is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt) (fun z => (hg z).deriv) x 0
  have he : f = g 0 • E a 0 := by
    ext x
    change f.1 x = g 0 * (x^0 * Complex.exp (a*x))
    rw [← hc x]
    dsimp [g]
    rw [pow_zero, one_mul, mul_assoc, ← Complex.exp_add]
    rw [show -a*x+a*x = 0 by ring, Complex.exp_zero, mul_one]
  rw [he]
  exact W.smul_mem _ (e_mem a ha 0)

lemma mem_of_l (a : ℂ) (ha : a ≠ 0) (f : S) (hf : L a f ∈ W) : f ∈ W := by
  obtain ⟨g,hg,h⟩ := preimage_w a _ hf
  have h' := kernel_l a ha (f-g) (by rw [map_sub,h,sub_self])
  simpa using W.add_mem h' hg

lemma eval_factor (a : ℂ) : aeval D (X - C a) = L a := by
  simp [L, Algebra.algebraMap_eq_smul_one]

lemma classify (p : ℂ[X]) (hp : p.coeff 0 ≠ 0) (f : S) (hf : aeval D p f ∈ W) : f ∈ W := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p f with
  | h n ih =>
    by_cases hz : n = 0
    · have hp' := eq_C_of_natDegree_eq_zero (hn.trans hz)
      rw [hp', aeval_C, Algebra.algebraMap_eq_smul_one] at hf
      have hh : (p.coeff 0) • f ∈ W := by
        simpa only [LinearMap.smul_apply, Module.End.one_apply] using hf
      simpa [smul_smul, inv_mul_cancel₀ hp] using W.smul_mem (p.coeff 0)⁻¹ hh
    · have hdeg : p.degree ≠ 0 := by
        intro h
        exact hz (hn.symm.trans (natDegree_eq_zero_iff_degree_le_zero.mpr h.le))
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p hdeg
      obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr ha
      have hm : p.coeff 0 = (-a) * q.coeff 0 := by rw [hq, mul_comm, mul_coeff_zero]; simp [mul_comm]
      have ha' : a ≠ 0 := by intro h; simp [h] at hm; exact hp hm
      have hq' : q.coeff 0 ≠ 0 := by intro h; simp [h] at hm; exact hp hm
      have hq0 : q ≠ 0 := by intro h; simp [h] at hq'; 
      have hlt : q.natDegree < n := by
        rw [← hn, hq, natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C]
        omega
      rw [hq,map_mul,eval_factor,Module.End.mul_apply] at hf
      exact ih q.natDegree hlt q hq' f (mem_of_l a ha' _ hf) rfl

lemma kill_gen (a : ℂ) (k : ℕ) : (L a ^ (k+1)) (E a k) = 0 := by
  induction k with
  | zero => simp [l_zero]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, l_succ, sub_self, zero_smul, add_zero, map_nsmul, ih, nsmul_zero]

lemma annihilates (f : S) (hf : f ∈ W) :
    ∃ p : ℂ[X], p.coeff 0 ≠ 0 ∧ aeval D p f = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,k,rfl⟩ := hx
    refine ⟨(X-C a)^(k+1), ?_, ?_⟩
    · simp [coeff_zero_eq_eval_zero, ha]
    · rw [map_pow,eval_factor]
      exact kill_gen a k
  | zero => exact ⟨1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,hp,hpx⟩ := hx
    obtain ⟨q,hq,hqy⟩ := hy
    refine ⟨p*q, by simpa [mul_coeff_zero] using mul_ne_zero hp hq, ?_⟩
    rw [map_add]
    have h1 : aeval D (p*q) x = 0 := by rw [mul_comm,map_mul,Module.End.mul_apply,hpx,map_zero]
    have h2 : aeval D (p*q) y = 0 := by rw [map_mul,Module.End.mul_apply,hqy,map_zero]
    rw [h1,h2,add_zero]
  | smul c x _ hx =>
    obtain ⟨p,hp,hpx⟩ := hx
    exact ⟨p,hp,by rw [map_smul,hpx,smul_zero]⟩

lemma pow_d (f : S) (n : ℕ) : ((D^n) f).1 = iteratedDeriv n f.1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Module.End.mul_apply,iteratedDeriv_succ]; change deriv ((D^n) f).1 = _; rw [ih]

noncomputable def peval (f : S) : ℂ[X] →ₗ[ℂ] S where
  toFun p := aeval D p f
  map_add' p q := by simp
  map_smul' c p := by change aeval D (c • p) f = c • aeval D p f; rw [map_smul]; rfl

lemma span_poly (f : S) :
    derivativeTail f.1 0 = LinearMap.range (S.subtype.comp (peval f)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨X^k, ?_⟩
    change (aeval D (X^k) f).1 = iteratedDeriv (0+k) f.1
    simp [pow_d]
  · rintro _ ⟨p,rfl⟩
    change (aeval D p f).1 ∈ derivativeTail f.1 0
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using (derivativeTail f.1 0).add_mem hp hq
    | monomial n c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      change c • ((D^n) f).1 ∈ _
      rw [pow_d]
      exact (derivativeTail f.1 0).smul_mem c (Submodule.subset_span ⟨n,by simp⟩)

lemma tail_shift (f : S) (n : ℕ) : derivativeTail f.1 n = derivativeTail ((D^n) f).1 0 := by
  unfold derivativeTail
  congr 1
  congr 1
  funext k
  simp only [zero_add]
  rw [← pow_d,← pow_d,← Module.End.mul_apply,← pow_add,add_comm]

lemma map_w : W.map S.subtype = nonzeroFrequencyPolynomials := by
  rw [W,Submodule.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨_,⟨a,ha,k,rfl⟩,rfl⟩
    exact ⟨a,ha,k,rfl⟩
  · rintro ⟨a,ha,k,rfl⟩
    exact ⟨E a k,⟨a,ha,k,rfl⟩,rfl⟩

end OMA.P_mo_286153

open OMA.P_mo_286153 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_286153.main := by
  intro f hf
  let u : S := ⟨f,hf⟩
  change (∀ n, derivativeTail u.1 n = derivativeTail u.1 0) ↔ u.1 ∈ nonzeroFrequencyPolynomials
  rw [← map_w]
  constructor
  · intro h
    have hm : u.1 ∈ derivativeTail u.1 1 := by
      rw [h]
      exact Submodule.subset_span ⟨0,by simp⟩
    rw [tail_shift,span_poly] at hm
    obtain ⟨p,hp⟩ := hm
    have he : aeval D p (D u) = u := by
      apply Subtype.ext
      change (aeval D p (D u)).1 = u.1
      exact hp
    have hz : aeval D (1-p*X) u = 0 := by
      simp [map_sub, map_mul, he, Module.End.mul_apply]
    have hw := classify (1-p*X) (by simp [mul_coeff_zero]) u (hz ▸ W.zero_mem)
    exact ⟨u,hw,rfl⟩
  · rintro ⟨v,hv,he⟩
    have huv : v = u := Subtype.ext he
    subst v
    obtain ⟨p,hp,hz⟩ := annihilates u hv
    let q := C (-(p.coeff 0)⁻¹) * p.divX
    have hq : aeval D (q*X) u = u := by
      have h := congrArg (fun r : ℂ[X] => aeval D r u) (divX_mul_X_add p)
      rw [hz,map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] at h
      change aeval D p.divX (D u) + p.coeff 0 • u = 0 at h
      have h' : aeval D p.divX (D u) = -(p.coeff 0 • u) := eq_neg_of_add_eq_zero_left h
      simp [q,map_mul,Module.End.mul_apply,Algebra.algebraMap_eq_smul_one,h',smul_smul,inv_mul_cancel₀ hp]
    intro n
    rw [tail_shift,span_poly,span_poly]
    apply le_antisymm
    · rintro _ ⟨r,rfl⟩
      refine ⟨r*X^n, ?_⟩
      change (aeval D (r*X^n) u).1 = (aeval D r ((D^n) u)).1
      rw [map_mul,aeval_X_pow,Module.End.mul_apply]
    · rintro _ ⟨r,rfl⟩
      have hpow : aeval D ((q*X)^n) u = u := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ,map_mul,Module.End.mul_apply,hq,ih]
      refine ⟨r*q^n, ?_⟩
      have hh : (q*X)^n = q^n * X^n := mul_pow _ _ _
      rw [hh,map_mul,aeval_X_pow,Module.End.mul_apply] at hpow
      change (aeval D (r*q^n) ((D^n) u)).1 = (aeval D r u).1
      rw [map_mul,Module.End.mul_apply,hpow]
