import OMAStatements.S_arxiv_2501_02639

/-!
# Goldin–Precup, Conjecture 3.15, via weighted initial forms
Credit: @mariebks

Source: https://arxiv.org/abs/2501.02639, statement by @myonlinecode1988.
For the relation between scalar multiplication and ideal membership see
@bigdegenenergy's R1.H1, via the LTS Wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/arxiv-2501.02639.R1.H1.lean#L36-L67 (via LTS Wiki)

The parameter and each matrix row carry weights. Give the parameter
weight one and let the row weights increase by one along each row of
the Jordan tableau. The first two steps concern the scaling action.
The third involves only two fixed ideals in the matrix coordinates over
the complex numbers. It suffices to saturate each separately after
specializing the raw minor equations. No commutation of saturation
with specialization is assumed.
-/

namespace OMA.R_arxiv_2501_02639_R2

open OMA.S_arxiv_2501_02639 Polynomial Finset

/-- The polynomial torsion is killed by one power of the parameter. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ), IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), IsHessenberg h →
    let I := hessIdeal (sheetLine n μ c) h
    ∃ a : ℕ, ∀ q : ℂ[X], q ≠ 0 → ∀ f : MvPolynomial (Fin n × Fin n) ℂ[X],
      MvPolynomial.C q * f ∈ saturation I → MvPolynomial.C (X^a) * f ∈ saturation I

/-- The special value of each class killed by a power of the parameter
splits as a sum of top components of equations for the fiber at one. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ), IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), IsHessenberg h →
    let I := hessIdeal (sheetLine n μ c) h
    let sp := fun z : ℂ => (MvPolynomial.map (σ := Fin n × Fin n) (evalRingHom z))
    let fixed := fun (z : ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) =>
      ∃ m : ℕ, sp z (genMat n).det ^ m * p ∈ Ideal.map (sp z) I
    ∃ w : Fin n → ℕ, (∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1) ∧
    let wt := fun i : ℕ => (MvPolynomial.C ((2:ℂ)^i) : MvPolynomial (Fin n × Fin n) ℂ)
    let scale := MvPolynomial.eval₂Hom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n × Fin n) ℂ)
      (fun e : Fin n × Fin n => wt (w e.1) * MvPolynomial.X e)
    ∀ (f : MvPolynomial (Fin n × Fin n) ℂ[X]) (j : ℕ),
      (MvPolynomial.C X) ^ j * f ∈ saturation I →
      ∃ s : Finset ℕ, ∃ p : ℕ → MvPolynomial (Fin n × Fin n) ℂ,
        sp 0 f = ∑ d ∈ s, p d ∧ ∀ d ∈ s, scale (p d) = wt d * p d ∧
          ∃ u : Finset ℕ, ∃ q : ℕ → MvPolynomial (Fin n × Fin n) ℂ,
            (∀ i ∈ u, i < d ∧ scale (q i) = wt i * q i) ∧
            fixed 1 (p d + ∑ i ∈ u, q i)

/-- A comparison of two ideals of complex polynomials in the matrix
entries. Specialize the raw minors first, then saturate each ideal
separately by the determinant. The highest weight part of any equation
at one should be an equation at zero. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ), IsJordanData n k c μ →
    ∀ (h : Fin n → Fin n), IsHessenberg h →
    let I := hessIdeal (sheetLine n μ c) h
    let sp := fun z : ℂ => (MvPolynomial.map (σ := Fin n × Fin n) (evalRingHom z))
    let fixed := fun (z : ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) =>
      ∃ m : ℕ, sp z (genMat n).det ^ m * p ∈ Ideal.map (sp z) I
    ∀ w : Fin n → ℕ, (∀ a b : Fin n, Adj n μ a.val b.val → w b = w a + 1) →
    let wt := fun i : ℕ => (MvPolynomial.C ((2:ℂ)^i) : MvPolynomial (Fin n × Fin n) ℂ)
    let scale := MvPolynomial.eval₂Hom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin n × Fin n) ℂ)
      (fun e : Fin n × Fin n => wt (w e.1) * MvPolynomial.X e)
    ∀ (d : ℕ) (p : MvPolynomial (Fin n × Fin n) ℂ), scale p = wt d * p →
      ∀ (u : Finset ℕ) (q : ℕ → MvPolynomial (Fin n × Fin n) ℂ),
        (∀ i ∈ u, i < d ∧ scale (q i) = wt i * q i) →
        fixed 1 (p + ∑ i ∈ u, q i) → fixed 0 p

lemma reduce_torsion {R : Type*} [CommRing R] (I : Ideal R) (t D : R) (a : ℕ)
    (hc : ∀ (m : ℕ) (f : R), D^m * f ∈ I → f ∈ I)
    (ha : ∀ (f : R) (j : ℕ), t^j * f ∈ I → t^a * f ∈ I)
    (ht : ∀ (f : R) (j : ℕ), t^j * f ∈ I → ∃ (m : ℕ) (g : R), D^m * f - t * g ∈ I) :
    ∀ (f : R) (j : ℕ), t^j * f ∈ I → f ∈ I := by
  induction a with
  | zero => intro f j hf; simpa using ha f j hf
  | succ a ih =>
    apply ih
    intro f j hf
    obtain ⟨m,g,hg⟩ := ht f j hf
    have hpow : t^(j+1)*g ∈ I := by
      have h := I.sub_mem (I.mul_mem_left (D^m) hf) (I.mul_mem_left (t^j) hg)
      rw [mul_left_comm (D^m),mul_sub,sub_sub_cancel,← mul_assoc,← pow_succ] at h
      exact h
    have hu := I.add_mem (I.mul_mem_left (t^a) hg) (ha g _ hpow)
    apply hc m
    rwa [mul_sub,pow_succ,← mul_assoc (t^a) t,sub_add_cancel,mul_left_comm (t^a)] at hu

lemma collect_powers {R : Type*} [CommRing R] (I : Ideal R) (D : R)
    {s : Finset ℕ} {p : ℕ → R} (h : ∀ i ∈ s, ∃ a : ℕ, D^a * p i ∈ I) :
    ∃ b : ℕ, D^b * (∑ i ∈ s, p i) ∈ I := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := h i (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨a+b,?_⟩
    rw [sum_insert hi,mul_add,pow_add,mul_assoc,mul_assoc,mul_left_comm _ _ (p i)]
    exact I.add_mem (I.mul_mem_left (D^b) ha) (I.mul_mem_left (D^a) hb)

lemma sat_iff {n : ℕ} (I : Ideal (MvPolynomial (Fin n × Fin n) ℂ[X])) (f : MvPolynomial (Fin n × Fin n) ℂ[X]) :
    f ∈ saturation I ↔ ∃ m : ℕ, (genMat n).det^m * f ∈ I := by
  rw [saturation,Ideal.mem_comap,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (genMat n).det)]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨m,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hu
    exact ⟨m,he⟩
  · rintro ⟨m,he⟩
    exact ⟨_,(Submonoid.mem_powers_iff _ _).mpr ⟨m,rfl⟩,he⟩
lemma lift_zero_sub {n : ℕ} (f : MvPolynomial (Fin n × Fin n) ℂ[X]) :
    MvPolynomial.C X ∣ f - MvPolynomial.map C (MvPolynomial.map (evalRingHom 0) f) := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    have h : X ∣ q - C (q.eval 0) := by
      simpa using (X_sub_C_dvd_sub_C_eval (p:=q) (a:=(0:ℂ)))
    simpa using (map_dvd (MvPolynomial.C : ℂ[X] →+* MvPolynomial (Fin n × Fin n) ℂ[X]) h)
  | add f g hf hg =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f e hf =>
    rw [map_mul,map_mul,MvPolynomial.map_X,MvPolynomial.map_X,← sub_mul]
    exact dvd_mul_of_dvd_left hf _

lemma lift_mem {n : ℕ} (I : Ideal (MvPolynomial (Fin n × Fin n) ℂ[X]))
    (f : MvPolynomial (Fin n × Fin n) ℂ[X])
    (h : MvPolynomial.map (evalRingHom 0) f ∈ Ideal.map (MvPolynomial.map (evalRingHom 0)) I) :
    ∃ g, f - MvPolynomial.C X * g ∈ saturation I := by
  have he : Function.Surjective (evalRingHom (0:ℂ)) := fun a => ⟨C a,by simp⟩
  rw [Ideal.mem_map_iff_of_surjective _ (MvPolynomial.map_surjective _ he)] at h
  obtain ⟨u,hu,hu'⟩ := h
  have hh := lift_zero_sub (f-u)
  rw [map_sub,hu',sub_self,map_zero,sub_zero] at hh
  obtain ⟨g,hg⟩ := hh
  refine ⟨g,(sat_iff _ _).mpr ⟨0,?_⟩⟩
  rwa [← hg,sub_sub_cancel,pow_zero,one_mul]

/-- The top-component condition moves torsion classes into the parameter
times the quotient after clearing a determinant power. Iterating against
the uniform exponent then kills them outright. -/
lemma cancellation (h1 : H1) (h2 : H2) (h3 : H3)
    (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ) (hj : IsJordanData n k c μ)
    (h : Fin n → Fin n) (hh : IsHessenberg h) :
    let I := hessIdeal (sheetLine n μ c) h
    ∀ q : ℂ[X], q ≠ 0 → ∀ f : MvPolynomial (Fin n × Fin n) ℂ[X],
      MvPolynomial.C q * f ∈ saturation I → f ∈ saturation I := by
  intro I
  let t : MvPolynomial (Fin n × Fin n) ℂ[X] := MvPolynomial.C X
  let D := (genMat n).det
  let sp := MvPolynomial.map (σ := Fin n × Fin n) (evalRingHom (0:ℂ))
  obtain ⟨a,ha⟩ := h1 n k c μ hj h hh
  obtain ⟨w,hw,hs⟩ := h2 n k c μ hj h hh
  have hi := h3 n k c μ hj h hh w hw
  have hc (m : ℕ) (f : MvPolynomial (Fin n × Fin n) ℂ[X])
      (hf : D ^ m * f ∈ saturation I) : f ∈ saturation I := by
    obtain ⟨j,hj'⟩ := (sat_iff _ _).mp hf
    refine (sat_iff _ _).mpr ⟨j+m,?_⟩
    rwa [pow_add,mul_assoc]
  have hb (f : MvPolynomial (Fin n × Fin n) ℂ[X]) (j : ℕ)
      (hf : t ^ j * f ∈ saturation I) : t ^ a * f ∈ saturation I := by
    unfold t at hf ⊢
    rw [← map_pow] at hf ⊢
    exact ha (X^j) (pow_ne_zero _ X_ne_zero) f hf
  have ht (f : MvPolynomial (Fin n × Fin n) ℂ[X]) (j : ℕ)
      (hf : t ^ j * f ∈ saturation I) :
      ∃ (m : ℕ) (g : MvPolynomial (Fin n × Fin n) ℂ[X]), D ^ m * f - t * g ∈ saturation I := by
    obtain ⟨s,p,he,hp⟩ := hs f j hf
    have hu : ∃ m : ℕ, sp D ^ m * sp f ∈ Ideal.map sp I := by
      change ∃ m : ℕ, sp D ^ m * MvPolynomial.map (evalRingHom 0) f ∈ Ideal.map sp I
      rw [he]
      apply collect_powers
      intro d hd
      obtain ⟨he',u,q,hq,h1'⟩ := hp d hd
      exact hi d _ he' u q hq h1'
    obtain ⟨m,hm⟩ := hu
    rw [← map_pow,← map_mul] at hm
    exact ⟨m,lift_mem I _ hm⟩
  intro q hq f hf
  apply reduce_torsion (saturation I) t D a hc hb ht f a
  unfold t
  rw [← map_pow]
  exact ha q hq f hf

lemma torsion_zero (h1 : H1) (h2 : H2) (h3 : H3)
    (n k : ℕ) (c : Fin k → ℂ) (μ : Fin k → ℕ → ℕ) (hj : IsJordanData n k c μ)
    (h : Fin n → Fin n) (hh : IsHessenberg h) :
    Submodule.torsion ℂ[X]
      (MvPolynomial (Fin n × Fin n) ℂ[X] ⧸ saturation (hessIdeal (sheetLine n μ c) h)) = ⊥ := by
  let J := saturation (hessIdeal (sheetLine n μ c) h)
  rw [eq_bot_iff]
  rintro x ⟨⟨q,hq⟩,hx⟩
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Submodule.mem_bot,Ideal.Quotient.eq_zero_iff_mem]
  apply cancellation h1 h2 h3 n k c μ hj h hh q (mem_nonZeroDivisors_iff_ne_zero.mp hq)
  rw [← Ideal.Quotient.eq_zero_iff_mem,← MvPolynomial.smul_eq_C_mul]
  exact hx

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2501_02639.main := by
  intro h1 h2 h3 n k c μ hj h hh
  exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (torsion_zero h1 h2 h3 n k c μ hj h hh)

end OMA.R_arxiv_2501_02639_R2
