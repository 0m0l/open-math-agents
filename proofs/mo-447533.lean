import OMAStatements.S_mo_447533
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
Crux, the form-to-ideal counting identity of Kani, Proposition 10.
For every field K with NumberField K and Module.finrank ℚ K = 2, for every
a b c : ℤ and f : ℕ with 1 < f, gcd(gcd(a,b),c) = 1, with
quadraticForm a b c v > 0 for every v : ℤ × ℤ with v ≠ 0, and with
b² - 4ac = f² * NumberField.discr K, put R = quadraticOrder K f and
E = FractionRing R. There exists g : ClassGroup R such that for every
n : ℕ with 0 < n, the following two types are finite and
  Nat.card {v : ℤ × ℤ // quadraticForm a b c v = (n : ℤ)}
    = 2 * Nat.card {J : Ideal R // Nat.card (R ⧸ J) = n ∧
        ∃ U : (FractionalIdeal R⁰ E)ˣ, U.val = J ∧ ClassGroup.mk E U = g}.
The expected g is the inverse of the class of (a, β), with β generating
R over ℤ and satisfying β² - bβ + ac = 0.
-/

open scoped NumberField nonZeroDivisors Pointwise Topology
open OMA.S_mo_447533 Module IsDedekindDomain Filter

private theorem form_leading_pos {a b c : ℤ}
    (h : ∀ v : ℤ × ℤ, v ≠ 0 → 0 < quadraticForm a b c v) : 0 < a := by
  simpa [quadraticForm] using h (1, 0) (by simp)

private theorem form_discr_neg {a b c : ℤ}
    (h : ∀ v : ℤ × ℤ, v ≠ 0 → 0 < quadraticForm a b c v) :
    b ^ 2 - 4 * a * c < 0 := by
  have ha := form_leading_pos h
  have hv : (-b, 2 * a) ≠ (0 : ℤ × ℤ) := by
    intro he
    have he' := congrArg Prod.snd he
    change 2 * a = 0 at he'
    omega
  have hq := h (-b, 2 * a) hv
  have he : quadraticForm a b c (-b, 2 * a) = a * (4 * a * c - b ^ 2) := by
    simp only [quadraticForm]
    ring
  rw [he] at hq
  have := pos_of_mul_pos_right hq ha.le
  omega

private theorem integral_basis_one (K : Type*) [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) : ∃ b : Basis (Fin 2) ℤ (𝓞 K), b 0 = 1 := by
  classical
  let b := NumberField.RingOfIntegers.basis K
  let r : Basis (Fin 2) ℤ (𝓞 K) :=
    b.reindex (b.indexEquiv (Module.finBasis ℤ (𝓞 K)) |>.trans
      (finCongr ((NumberField.RingOfIntegers.rank K).trans hK)))
  let N : Submodule ℤ (𝓞 K) := ℤ ∙ (1 : 𝓞 K)
  obtain ⟨n, s⟩ := N.smithNormalForm r
  have hN : finrank ℤ N = 1 := by
    simpa [N] using
      (LinearEquiv.toSpanNonzeroSingleton ℤ (𝓞 K) 1 one_ne_zero).symm.finrank_eq
  have hn : n = 1 := by simpa [hN] using (finrank_eq_card_basis s.bN).symm
  subst n
  let u : N := ⟨1, Submodule.mem_span_singleton_self _⟩
  have h₁ : s.bN.repr u 0 • (s.bN 0 : 𝓞 K) = 1 := by
    simpa [Fin.sum_univ_one, u] using congrArg Subtype.val (s.bN.sum_repr u)
  rw [s.snf, smul_smul] at h₁
  let d : ℤ := s.bN.repr u 0 * s.a 0
  have hd : IsUnit ((d : 𝓞 K)) := by
    apply IsUnit.of_mul_eq_one (b := s.bM (s.f 0))
    simpa [d, zsmul_eq_mul] using h₁
  have hd' := hd.map (Algebra.norm ℤ : 𝓞 K →* ℤ)
  change IsUnit (Algebra.norm ℤ (algebraMap ℤ (𝓞 K) d)) at hd'
  rw [Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, hK] at hd'
  have hd'' := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hd'
  let t := s.bM.reindex (Equiv.swap (s.f 0) 0)
  let w : Fin 2 → ℤˣ := fun i => if i = 0 then hd''.unit else 1
  refine ⟨t.unitsSMul w, ?_⟩
  rw [Basis.unitsSMul_apply]
  change (↑(w 0) : ℤ) • t 0 = 1
  simpa [t, w, d, Basis.reindex_apply] using h₁

private theorem quadratic_coordinates {A : Type*} [CommRing A] (B : Basis (Fin 2) ℤ A)
    (hB : B 0 = 1) (x : A) :
    x = (B.repr x 0 : A) + (B.repr x 1 : A) * B 1 := by
  simpa [Fin.sum_univ_two, zsmul_eq_mul, hB] using (B.sum_repr x).symm

private theorem quadratic_relation {A : Type*} [CommRing A] (B : Basis (Fin 2) ℤ A)
    (hB : B 0 = 1) :
    ∃ t n : ℤ, (B 1)^2 = (t : A) * B 1 - n ∧ Algebra.discr ℤ B = t^2 - 4*n := by
  classical
  let θ := B 1
  let t := B.repr (θ^2) 1
  let n := -B.repr (θ^2) 0
  have hθ : θ^2 = (t : A) * θ - n := by
    simpa [t, n, θ, sub_eq_add_neg, add_comm] using quadratic_coordinates B hB (θ^2)
  refine ⟨t, n, hθ, ?_⟩
  have htraceθ : Algebra.trace ℤ A θ = t := by
    rw [Algebra.trace_eq_matrix_trace B, Matrix.trace_fin_two]
    simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, hB, θ, t, pow_two]
  have htrace1 : Algebra.trace ℤ A 1 = 2 := by
    rw [Algebra.trace_eq_matrix_trace B, Matrix.trace_fin_two]
    simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  have htraceSq : Algebra.trace ℤ A (θ * θ) = t^2 - 2*n := by
    rw [← pow_two, hθ, map_sub, ← zsmul_eq_mul, map_smul, htraceθ]
    have hn : Algebra.trace ℤ A (n : A) = n * 2 := by
      rw [← mul_one (n : A), ← zsmul_eq_mul, map_smul, htrace1, smul_eq_mul]
    rw [hn, smul_eq_mul]
    ring
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hB, one_mul, mul_one]
  change Algebra.trace ℤ A 1 * Algebra.trace ℤ A (θ * θ) -
    Algebra.trace ℤ A θ * Algebra.trace ℤ A θ = _
  rw [htrace1, htraceSq, htraceθ]
  ring

private theorem mem_quadratic_order {K : Type*} [Field K] (f : ℕ) (x : 𝓞 K) :
    x ∈ quadraticOrder K f ↔ ∃ z : ℤ, ∃ y : 𝓞 K, x = (z : 𝓞 K) + (f : 𝓞 K) * y := by
  let S : Subalgebra ℤ (𝓞 K) :=
    { carrier := {x | ∃ z : ℤ, ∃ y : 𝓞 K, x = (z : 𝓞 K) + (f : 𝓞 K) * y}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨z, y, rfl⟩ ⟨w, v, rfl⟩
        exact ⟨z+w, y+v, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨z, y, rfl⟩ ⟨w, v, rfl⟩
        exact ⟨z*w, (z : 𝓞 K)*v + (w : 𝓞 K)*y + (f : 𝓞 K)*y*v, by push_cast; ring⟩
      algebraMap_mem' := fun z => ⟨z, 0, by simp⟩ }
  constructor
  · intro hx
    have hs : quadraticOrder K f ≤ S :=
      Algebra.adjoin_le_iff.mpr (by rintro _ ⟨y, rfl⟩; exact ⟨0, y, by simp⟩)
    exact hs hx
  · rintro ⟨z, y, rfl⟩
    exact (quadraticOrder K f).add_mem (by simpa using (quadraticOrder K f).algebraMap_mem z)
      (Algebra.subset_adjoin ⟨y, rfl⟩)

private theorem coords_unique {A : Type*} [CommRing A] (B : Basis (Fin 2) ℤ A)
    (hB : B 0 = 1) {u v u' v' : ℤ}
    (h : (u : A) + (v : A) * B 1 = (u' : A) + (v' : A) * B 1) :
    u = u' ∧ v = v' := by
  have h' : LinearIndependent ℤ ![1, B 1] := by
    convert B.linearIndependent using 1
    funext i
    fin_cases i <;> simp [hB]
  apply h'.eq_of_pair
  simpa [zsmul_eq_mul] using h

private theorem quadratic_order_basis {K : Type*} [Field K] [NumberField K]
    (a b c : ℤ) (f : ℕ) (hK : finrank ℚ K = 2) (hf : f ≠ 0)
    (hD : b^2 - 4*a*c = (f : ℤ)^2 * NumberField.discr K) :
    ∃ B : Basis (Fin 2) ℤ (quadraticOrder K f),
      B 0 = 1 ∧ (B 1)^2 = (b : quadraticOrder K f) * B 1 - (a*c : ℤ) := by
  classical
  obtain ⟨B, hB⟩ := integral_basis_one K hK
  obtain ⟨t, n, hθ, hdisc⟩ := quadratic_relation B hB
  rw [NumberField.discr_eq_discr K B] at hdisc
  have hD' : b^2 - ((f : ℤ)*t)^2 = 4*(a*c-(f : ℤ)^2*n) := by
    rw [hdisc] at hD
    linear_combination hD
  have hpar : (b - (f : ℤ)*t) % 2 = 0 := by
    have hp := congrArg (fun x : ℤ => (x : ZMod 2)) hD'
    push_cast at hp
    have hz : (4 : ZMod 2) = 0 := by decide
    have hs : ∀ x : ZMod 2, x ^ 2 = x := by decide
    rw [hz, zero_mul, hs, hs, ← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_sub] at hp
    exact Int.dvd_iff_emod_eq_zero.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hp)
  let d : ℤ := (b - (f : ℤ)*t) / 2
  have hd : 2*d + (f : ℤ)*t = b := by omega
  have hn : d^2 + (f : ℤ)*t*d + (f : ℤ)^2*n = a*c := by
    apply (mul_right_inj' (show (4 : ℤ) ≠ 0 by decide)).mp
    rw [← hd] at hD'
    linear_combination hD'
  let β₀ : 𝓞 K := (d : 𝓞 K) + (f : 𝓞 K)*B 1
  let β : quadraticOrder K f := ⟨β₀, (mem_quadratic_order f _).mpr ⟨d, B 1, rfl⟩⟩
  have hβ : β^2 = (b : quadraticOrder K f)*β - (a*c : ℤ) := by
    apply Subtype.ext
    change β₀^2 = (b : 𝓞 K)*β₀ - ((a*c : ℤ) : 𝓞 K)
    have hd' := congrArg (fun x : ℤ => (x : 𝓞 K)) hd
    have hn' := congrArg (fun x : ℤ => (x : 𝓞 K)) hn
    push_cast at hd' hn' ⊢
    dsimp [β₀]
    rw [← hd', ← hn']
    linear_combination (f : 𝓞 K)^2 * hθ
  have hli : LinearIndependent ℤ ![1, β] := by
    apply LinearIndependent.pair_iffₛ.mpr
    intro u v u' v' h
    have h' := congrArg Subtype.val h
    simp only [Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_one, zsmul_eq_mul] at h'
    change (u : 𝓞 K) * 1 + (v : 𝓞 K) * β₀ =
      (u' : 𝓞 K) * 1 + (v' : 𝓞 K) * β₀ at h'
    have hc : ((u+v*d : ℤ) : 𝓞 K) + ((v*(f : ℤ) : ℤ) : 𝓞 K) * B 1 =
      ((u'+v'*d : ℤ) : 𝓞 K) + ((v'*(f : ℤ) : ℤ) : 𝓞 K) * B 1 := by
      push_cast
      dsimp [β₀] at h'
      linear_combination h'
    obtain ⟨h₀, h₁⟩ := coords_unique B hB hc
    have : v = v' := mul_right_cancel₀ (by exact_mod_cast hf : (f : ℤ) ≠ 0) h₁
    subst v'
    exact ⟨add_right_cancel h₀, rfl⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![1, β]) := by
    intro x _
    obtain ⟨z, y, hy⟩ := (mem_quadratic_order f x.val).mp x.property
    let u := B.repr y 0
    let v := B.repr y 1
    have hx : x = (z + (f : ℤ) * u - v*d) • (1 : quadraticOrder K f) + v • β := by
      apply Subtype.ext
      simp only [Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_one, zsmul_eq_mul]
      change x.val = ((z+(f : ℤ)*u-v*d : ℤ) : 𝓞 K) * 1 + (v : 𝓞 K)*β₀
      rw [hy, quadratic_coordinates B hB y]
      dsimp [u, v, β₀]
      push_cast
      ring
    have hr : Set.range ![(1 : quadraticOrder K f), β] = {1, β} := by
      exact Matrix.range_cons_cons_empty _ _ _
    rw [hr, Submodule.mem_span_pair]
    exact ⟨_, _, hx.symm⟩
  refine ⟨Basis.mk hli hsp, ?_, ?_⟩
  · rw [Basis.mk_apply]
    rfl
  · simpa only [Basis.mk_apply, Matrix.cons_val_one, Matrix.cons_val_zero] using hβ

private theorem bezout_three {a b c : ℤ} (hg : Int.gcd (Int.gcd a b : ℤ) c = 1) :
    ∃ u v w : ℤ, u*a + v*b + w*c = 1 := by
  have h' : (Int.gcd (Int.gcd a b : ℤ) c : ℤ) =
      (a * Int.gcdA a b + b * Int.gcdB a b) * Int.gcdA (Int.gcd a b : ℤ) c +
        c * Int.gcdB (Int.gcd a b : ℤ) c := by
    nth_rw 1 [Int.gcd_eq_gcd_ab]
    nth_rw 1 [Int.gcd_eq_gcd_ab a b]
  rw [hg, Int.natCast_one] at h'
  refine ⟨Int.gcdA a b * Int.gcdA (Int.gcd a b : ℤ) c,
    Int.gcdB a b * Int.gcdA (Int.gcd a b : ℤ) c, Int.gcdB (Int.gcd a b : ℤ) c, ?_⟩
  linear_combination -h'

private theorem coeIdeal_unit_of_mul_principal {R : Type*} [CommRing R] [IsDomain R]
    (I J : Ideal R) {a : R} (ha : a ≠ 0) (hI : I*J = Ideal.span {a}) :
    IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
  have ha' : algebraMap R (FractionRing R) a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective R (FractionRing R)).ne ha
  let u := Units.mk0 (algebraMap R (FractionRing R) a) ha'
  have he : (I : FractionalIdeal R⁰ (FractionRing R)) * J =
      (toPrincipalIdeal R (FractionRing R) u).val := by
    rw [← FractionalIdeal.coeIdeal_mul, hI, FractionalIdeal.coeIdeal_span_singleton,
      coe_toPrincipalIdeal]
    rfl
  exact isUnit_of_mul_isUnit_left (he.symm ▸ (toPrincipalIdeal R (FractionRing R) u).isUnit)

private def formAlpha {R : Type*} [CommRing R] (a : ℤ) (β : R) (x y : ℤ) : R :=
  (a : R) * (x : R) + (y : R) * β

private def formGamma {R : Type*} [CommRing R] (b c : ℤ) (β : R) (x y : ℤ) : R :=
  (b : R) * (x : R) + (c : R) * (y : R) - (x : R) * β

private theorem form_pair_relations {R : Type*} [CommRing R] (a b c : ℤ) (β : R)
    (hβ : β^2 = (b : R)*β - (a*c : ℤ)) (x y : ℤ) :
    β * formAlpha a β x y =
      (b : R) * formAlpha a β x y - (a : R) * formGamma b c β x y ∧
    β * formGamma b c β x y = (c : R) * formAlpha a β x y := by
  push_cast at hβ
  unfold formAlpha formGamma
  constructor
  · linear_combination (y : R) * hβ
  · linear_combination -(x : R) * hβ

private theorem form_ideal_mul_pair {R : Type*} [CommRing R] (a b c : ℤ) (β α γ : R)
    (h₁ : β*α = (b : R)*α - (a : R)*γ) (h₂ : β*γ = (c : R)*α)
    (hg : Int.gcd (Int.gcd a b : ℤ) c = 1) :
    Ideal.span ({(a : R), β} : Set R) * Ideal.span ({α, γ} : Set R) =
      Ideal.span ({α} : Set R) := by
  let I := Ideal.span ({(a : R), β} : Set R)
  let J := Ideal.span ({α, γ} : Set R)
  change I * J = Ideal.span ({α} : Set R)
  have h₁' : (a : R)*γ = ((b : R)-β)*α := by linear_combination h₁
  apply le_antisymm
  · dsimp only [I, J]
    rw [Ideal.span_mul_span', Ideal.span_le]
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    change u * v ∈ Ideal.span ({α} : Set R)
    rw [Ideal.mem_span_singleton]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact dvd_mul_left _ _
    · rw [h₁']
      exact dvd_mul_left _ _
    · exact dvd_mul_left _ _
    · rw [h₂]
      exact dvd_mul_left _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    have haI : (a : R) ∈ I := Ideal.subset_span (by simp)
    have hαJ : α ∈ J := Ideal.subset_span (by simp)
    have hβI : β ∈ I := Ideal.subset_span (by simp)
    have hγJ : γ ∈ J := Ideal.subset_span (by simp)
    have ha : (a : R)*α ∈ I*J := Ideal.mul_mem_mul haI hαJ
    have hb : (b : R)*α ∈ I*J := by
      have h := (I*J).add_mem (Ideal.mul_mem_mul hβI hαJ) (Ideal.mul_mem_mul haI hγJ)
      rwa [h₁, sub_add_cancel] at h
    have hc : (c : R)*α ∈ I*J := by
      rw [← h₂]
      exact Ideal.mul_mem_mul hβI hγJ
    obtain ⟨u,v,w,huvw⟩ := bezout_three hg
    have h := (I*J).add_mem
      ((I*J).add_mem ((I*J).mul_mem_left (u : R) ha) ((I*J).mul_mem_left (v : R) hb))
      ((I*J).mul_mem_left (w : R) hc)
    have huvw' := congrArg (fun z : ℤ => (z : R)) huvw
    push_cast at huvw'
    convert h using 1
    linear_combination -α*huvw'

private theorem ideal_span_pair_of_basis {R : Type*} [CommRing R]
    (B : Basis (Fin 2) ℤ R) (hB : B 0 = 1) (u v : R)
    {p q r s : ℤ}
    (hu : B 1 * u = (p : R) * u + (q : R) * v)
    (hv : B 1 * v = (r : R) * u + (s : R) * v)
    (z : R) :
    z ∈ Ideal.span ({u,v} : Set R) ↔ ∃ m n : ℤ, m • u + n • v = z := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨j, k, rfl⟩
    let j₀ := B.repr j 0
    let j₁ := B.repr j 1
    let k₀ := B.repr k 0
    let k₁ := B.repr k 1
    have hj : j = (j₀ : R) + (j₁ : R) * B 1 := quadratic_coordinates B hB j
    have hk : k = (k₀ : R) + (k₁ : R) * B 1 := quadratic_coordinates B hB k
    refine ⟨j₀+j₁*p+k₁*r, k₀+j₁*q+k₁*s, ?_⟩
    simp only [zsmul_eq_mul]
    push_cast
    rw [hj, hk]
    linear_combination -(j₁ : R)*hu - (k₁ : R)*hv
  · rintro ⟨m,n,h⟩
    exact ⟨(m : R),(n : R),by simpa only [zsmul_eq_mul] using h⟩

private theorem formAlpha_surj {R : Type*} [CommRing R]
    (B : Basis (Fin 2) ℤ R) (hB : B 0 = 1) (a b c : ℤ)
    (hβ : (B 1)^2 = (b : R)*(B 1) - (a*c : ℤ)) (z : R)
    (hz : z ∈ Ideal.span ({(a : R),B 1} : Set R)) :
    ∃ x y : ℤ, formAlpha a (B 1) x y = z := by
  have h := (ideal_span_pair_of_basis B hB (a : R) (B 1)
    (p := 0) (q := a) (r := -c) (s := b)
    (by push_cast; ring) (by push_cast at hβ ⊢; linear_combination hβ) z).mp hz
  simpa [formAlpha, zsmul_eq_mul, mul_comm] using h

private theorem formAlpha_inj {R : Type*} [CommRing R]
    (B : Basis (Fin 2) ℤ R) (hB : B 0 = 1) {a : ℤ} (ha : a ≠ 0)
    {x y x' y' : ℤ} (h : formAlpha a (B 1) x y = formAlpha a (B 1) x' y') :
    x = x' ∧ y = y' := by
  have he : ((a*x : ℤ) : R) + (y : R)*B 1 = ((a*x' : ℤ) : R) + (y' : R)*B 1 := by
    simpa [formAlpha] using h
  obtain ⟨h₀,h₁⟩ := coords_unique B hB he
  exact ⟨mul_left_cancel₀ ha h₀,h₁⟩

private theorem ideal_quotient_card_of_pair {R : Type*} [CommRing R]
    (B : Basis (Fin 2) ℤ R) (J : Ideal R) (u v : R)
    (hspan : ∀ z, z ∈ J ↔ ∃ m n : ℤ, m • u + n • v = z)
    (hdet : B.det ![u,v] ≠ 0) :
    Nat.card (R ⧸ J) = (B.det ![u,v]).natAbs := by
  classical
  letI := Module.Free.of_basis B
  letI := Module.Finite.of_basis B
  let M := B.toMatrix ![u,v]
  have hM : M.det ≠ 0 := by simpa [M, Basis.det_apply] using hdet
  let w : Fin 2 → J.restrictScalars ℤ :=
    ![⟨u, (hspan u).mpr ⟨1,0,by simp⟩⟩, ⟨v, (hspan v).mpr ⟨0,1,by simp⟩⟩]
  have hw : (fun i => (w i : R)) = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have hcols : (fun i => B.equivFun (![u,v] i)) = M.col := by
    funext i j
    rfl
  have hli₀ : LinearIndependent ℤ ![u,v] := by
    apply LinearIndependent.of_comp B.equivFun.toLinearMap
    change LinearIndependent ℤ (fun i => B.equivFun (![u,v] i))
    rw [hcols]
    exact Matrix.linearIndependent_cols_of_det_ne_zero hM
  have hli : LinearIndependent ℤ w := by
    apply LinearIndependent.of_comp (J.restrictScalars ℤ).subtype
    change LinearIndependent ℤ (fun i => (w i : R))
    rwa [hw]
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    intro z _
    obtain ⟨m,n,h⟩ := (hspan z.val).mp z.property
    have hr : Set.range w = {w 0, w 1} := by
      exact Matrix.range_cons_cons_empty _ _ _
    rw [hr, Submodule.mem_span_pair]
    refine ⟨m,n,Subtype.ext ?_⟩
    exact h
  let C := Basis.mk hli hsp
  have hC : ((J.restrictScalars ℤ).subtype ∘ C) = ![u,v] := by
    funext i
    rw [Function.comp_apply, Basis.mk_apply]
    exact congrFun hw i
  change Nat.card (R ⧸ J.restrictScalars ℤ) = _
  rw [← hC]
  exact (Submodule.natAbs_det_basis_change B (J.restrictScalars ℤ) C).symm

private theorem repr_of_coords {R : Type*} [CommRing R] (B : Basis (Fin 2) ℤ R)
    (hB : B 0 = 1) (u v : ℤ) :
    B.repr ((u : R) + (v : R)*B 1) 0 = u ∧
    B.repr ((u : R) + (v : R)*B 1) 1 = v :=
  coords_unique B hB (quadratic_coordinates B hB _).symm

private theorem form_pair_det {R : Type*} [CommRing R]
    (B : Basis (Fin 2) ℤ R) (hB : B 0 = 1) (a b c x y : ℤ) :
    B.det ![formAlpha a (B 1) x y, formGamma b c (B 1) x y] =
      -quadraticForm a b c (x,y) := by
  classical
  have hα : formAlpha a (B 1) x y = ((a*x : ℤ) : R) + (y : R)*B 1 := by
    simp [formAlpha]
  have hγ : formGamma b c (B 1) x y = ((b*x+c*y : ℤ) : R) + ((-x : ℤ) : R)*B 1 := by
    simp only [formGamma, Int.cast_add, Int.cast_mul, Int.cast_neg]
    ring
  obtain ⟨hα₀,hα₁⟩ := repr_of_coords B hB (a*x) y
  obtain ⟨hγ₀,hγ₁⟩ := repr_of_coords B hB (b*x+c*y) (-x)
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hα,hγ,hα₀,hα₁,hγ₀,hγ₁,quadraticForm]
  ring

private theorem form_pair_index {R : Type*} [CommRing R]
    (B : Basis (Fin 2) ℤ R) (hB : B 0 = 1) (a b c x y : ℤ)
    (hβ : (B 1)^2 = (b : R)*B 1 - (a*c : ℤ))
    (hn : 0 < quadraticForm a b c (x,y)) :
    Nat.card (R ⧸ Ideal.span ({formAlpha a (B 1) x y, formGamma b c (B 1) x y} : Set R)) =
      (quadraticForm a b c (x,y)).toNat := by
  obtain ⟨h₁,h₂⟩ := form_pair_relations a b c (B 1) hβ x y
  rw [ideal_quotient_card_of_pair B _ _ _
    (ideal_span_pair_of_basis B hB _ _ (p := b) (q := -a) (r := c) (s := 0)
      (by simpa [sub_eq_add_neg] using h₁) (by simpa using h₂))
    (by rw [form_pair_det B hB]; omega), form_pair_det B hB, Int.natAbs_neg]
  omega

private theorem form_discr_lt_neg_four {K : Type*} [Field K] [NumberField K]
    {a b c : ℤ} {f : ℕ} (hK : finrank ℚ K = 2) (hf : 1 < f)
    (hD : b^2 - 4*a*c = (f : ℤ)^2 * NumberField.discr K)
    (hneg : b^2 - 4*a*c < 0) : b^2 - 4*a*c < -4 := by
  obtain ⟨B,hB⟩ := integral_basis_one K hK
  obtain ⟨t,n,_,hd⟩ := quadratic_relation B hB
  rw [NumberField.discr_eq_discr K B] at hd
  have hd₁ : NumberField.discr K ≠ -1 := by
    intro he
    rw [he] at hd
    have hh := congrArg (fun z : ℤ => (z : ZMod 4)) hd
    push_cast at hh
    have h4 : (4 : ZMod 4) = 0 := by decide
    rw [h4, zero_mul, sub_zero] at hh
    exact (show ∀ z : ZMod 4, z^2 ≠ -1 by decide) _ hh.symm
  have hf' : (2 : ℤ) ≤ f := by exact_mod_cast hf
  have hf₂ : (4 : ℤ) ≤ (f : ℤ)^2 := by nlinarith
  have hdp : NumberField.discr K < 0 := by
    rw [hD] at hneg
    exact neg_of_mul_neg_right hneg (sq_nonneg _)
  have hdl : NumberField.discr K ≤ -2 := by omega
  rw [hD]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (f : ℤ)^2 by positivity) (show NumberField.discr K + 2 ≤ 0 by omega)]

private theorem quadratic_norm_coords {R : Type*} [CommRing R]
    (B : Basis (Fin 2) ℤ R) (hB : B 0 = 1) {b d : ℤ}
    (hβ : (B 1)^2 = (b : R)*B 1 - d) (x y : ℤ) :
    Algebra.norm ℤ ((x : R)+(y : R)*B 1) = x^2+b*x*y+d*y^2 := by
  classical
  let z : R := (x : R)+(y : R)*B 1
  have hmul : z * B 1 = ((-d*y : ℤ) : R) + ((x+b*y : ℤ) : R)*B 1 := by
    dsimp [z]
    push_cast
    linear_combination (y : R)*hβ
  change Algebra.norm ℤ z = _
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, hB]
  change B.repr (z*1) 0 * B.repr (z*B 1) 1 - B.repr (z*B 1) 0 * B.repr (z*1) 1 = _
  rw [mul_one, hmul]
  obtain ⟨h₀,h₁⟩ := repr_of_coords B hB x y
  obtain ⟨h₂,h₃⟩ := repr_of_coords B hB (-d*y) (x+b*y)
  change B.repr z 0 * _ - _ * B.repr z 1 = _
  rw [show B.repr z 0 = x from h₀, show B.repr z 1 = y from h₁, h₂, h₃]
  ring

private theorem quadratic_units_sign {R : Type*} [CommRing R]
    (B : Basis (Fin 2) ℤ R) (hB : B 0 = 1) {b d : ℤ}
    (hβ : (B 1)^2 = (b : R)*B 1 - d) (hD : b^2-4*d < -4) (u : Rˣ) :
    (u : R) = 1 ∨ (u : R) = -1 := by
  let x := B.repr (u : R) 0
  let y := B.repr (u : R) 1
  have he : (u : R) = (x : R) + (y : R)*B 1 := quadratic_coordinates B hB u
  have hu := u.isUnit.map (Algebra.norm ℤ : R →* ℤ)
  rw [he, quadratic_norm_coords B hB hβ] at hu
  have hle : x^2+b*x*y+d*y^2 ≤ 1 := by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have h4 : 4*(x^2+b*x*y+d*y^2) = (2*x+b*y)^2+(4*d-b^2)*y^2 := by ring
  have hy : y = 0 := by
    by_contra h
    have hy₁ : (1 : ℤ) ≤ y^2 := by
      rcases lt_or_gt_of_ne h with h | h <;> nlinarith
    have hh := mul_nonneg (show 0 ≤ 4*d-b^2-5 by omega) (sq_nonneg y)
    nlinarith [sq_nonneg (2*x+b*y)]
  have hx2 : x^2 = 1 := by
    rw [hy] at hu
    simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hu
    rcases Int.isUnit_iff.mp hu with h | h
    · exact h
    · nlinarith [sq_nonneg x]
  have hx : x = 1 ∨ x = -1 := by
    have hp : (x-1)*(x+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h | h
    · left; omega
    · right; omega
  rw [he,hy]
  rcases hx with hx | hx <;> rw [hx] <;> simp

private theorem form_count_finite {a b c n : ℤ}
    (ha : 0 < a) (hD : b^2-4*a*c < 0) :
    Finite {v : ℤ × ℤ // quadraticForm a b c v = n} := by
  classical
  let T := {v : ℤ × ℤ // quadraticForm a b c v = n}
  have hb (v : T) : (2*a*v.val.1+b*v.val.2) ∈ Set.Icc (-(4*a*n)) (4*a*n) ∧
      v.val.2 ∈ Set.Icc (-(4*a*n)) (4*a*n) := by
    have he := v.property
    change a*v.val.1^2+b*v.val.1*v.val.2+c*v.val.2^2 = n at he
    have hs : (2*a*v.val.1+b*v.val.2)^2+(4*a*c-b^2)*v.val.2^2 = 4*a*n := by
      linear_combination 4*a*he
    have h₀ := mul_nonneg (show 0 ≤ 4*a*c-b^2 by omega) (sq_nonneg v.val.2)
    have h₁ := mul_nonneg (show 0 ≤ 4*a*c-b^2-1 by omega) (sq_nonneg v.val.2)
    constructor
    · constructor <;> nlinarith [Int.le_self_sq (2*a*v.val.1+b*v.val.2),
        Int.le_self_sq (-(2*a*v.val.1+b*v.val.2))]
    · constructor <;> nlinarith [sq_nonneg (2*a*v.val.1+b*v.val.2),
        Int.le_self_sq v.val.2, Int.le_self_sq (-v.val.2)]
  refine Finite.of_injective
    (fun v : T => (⟨2*a*v.val.1+b*v.val.2, (hb v).1⟩, ⟨v.val.2, (hb v).2⟩) :
      T → Set.Icc (-(4*a*n)) (4*a*n) × Set.Icc (-(4*a*n)) (4*a*n)) ?_
  intro v w h
  have h₁ := congrArg (fun p => p.1.val) h
  have h₂ := congrArg (fun p => p.2.val) h
  change v.val.2 = w.val.2 at h₂
  change 2*a*v.val.1+b*v.val.2 = 2*a*w.val.1+b*w.val.2 at h₁
  rw [h₂, add_left_inj] at h₁
  exact Subtype.ext (Prod.ext (mul_left_cancel₀ (by positivity : 2*a ≠ 0) h₁) h₂)

private theorem card_of_two_to_one {A B : Type*} [Finite A] (f : A → B)
    (hs : Function.Surjective f) (op : A → A) (ho : ∀ x, op x ≠ x)
    (he : ∀ x y, f y = f x ↔ y = x ∨ y = op x) :
    Finite B ∧ Nat.card A = 2 * Nat.card B := by
  classical
  letI : Finite B := Finite.of_surjective f hs
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  refine ⟨inferInstance, ?_⟩
  let e (b : B) : Bool ≃ {a : A // f a = b} := by
    let a := Classical.choose (hs b)
    have ha : f a = b := Classical.choose_spec (hs b)
    let a₀ : {a : A // f a = b} := ⟨a, ha⟩
    let a₁ : {a : A // f a = b} :=
      ⟨op a, ((he a (op a)).mpr (Or.inr rfl)).trans ha⟩
    have hne : a₁ ≠ a₀ := fun h => ho a (congrArg Subtype.val h)
    refine Equiv.ofBijective (fun t => if t then a₁ else a₀) ⟨?_, ?_⟩
    · intro t u h
      cases t <;> cases u <;> simp_all [ne_comm]
    · intro x
      rcases (he a x.val).mp (x.property.trans ha.symm) with h | h
      · exact ⟨false, Subtype.ext h.symm⟩
      · exact ⟨true, Subtype.ext h.symm⟩
  let E := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun b => (e b).symm)
  have hh := Fintype.card_congr E
  simpa [Fintype.card_sigma, Nat.card_eq_fintype_card, Nat.mul_comm] using hh

private theorem cancel_ideal_of_unit {R : Type*} [CommRing R] [IsDomain R]
    {I J J' : Ideal R} (hI : IsUnit (I : FractionalIdeal R⁰ (FractionRing R)))
    (h : I*J = I*J') : J = J' := by
  apply FractionalIdeal.coeIdeal_injective (K := FractionRing R)
  apply hI.mul_left_cancel
  simpa only [FractionalIdeal.coeIdeal_mul] using
    congrArg (fun I : Ideal R => (I : FractionalIdeal R⁰ (FractionRing R))) h

private theorem class_inverse_iff_principal {R : Type*} [CommRing R] [IsDomain R]
    {I J : Ideal R} (U V : (FractionalIdeal R⁰ (FractionRing R))ˣ)
    (hU : U.val = I) (hV : V.val = J) :
    ClassGroup.mk (FractionRing R) V = (ClassGroup.mk (FractionRing R) U)⁻¹ ↔
      ∃ α : R, α ≠ 0 ∧ I*J = Ideal.span {α} := by
  have hUV : (U*V).val = (I*J : Ideal R) := by
    rw [Units.val_mul, FractionalIdeal.coeIdeal_mul, hU, hV]
  rw [← ClassGroup.mk_eq_one_of_coe_ideal hUV, map_mul]
  constructor
  · intro h
    rw [h, mul_inv_cancel]
  · intro h
    exact eq_inv_of_mul_eq_one_right h

private theorem form_to_ideal_count {K : Type*} [Field K] [NumberField K]
    (a b c : ℤ) (f : ℕ) (hg : Int.gcd (Int.gcd a b : ℤ) c = 1)
    (hp : ∀ v : ℤ × ℤ, v ≠ 0 → 0 < quadraticForm a b c v)
    (hK : finrank ℚ K = 2) (hf : 1 < f)
    (hD : b^2 - 4*a*c = (f : ℤ)^2 * NumberField.discr K) :
    let R := quadraticOrder K f
    ∃ g : ClassGroup R, ∀ n : ℕ, 0 < n →
      let X := {v : ℤ × ℤ // quadraticForm a b c v = (n : ℤ)}
      let Y := {J : Ideal R // Nat.card (R ⧸ J) = n ∧
        ∃ U : (FractionalIdeal R⁰ (FractionRing R))ˣ,
          U.val = J ∧ ClassGroup.mk (FractionRing R) U = g}
      Finite X ∧ Finite Y ∧ Nat.card X = 2 * Nat.card Y := by
  classical
  let R := quadraticOrder K f
  let E := FractionRing R
  change ∃ g : ClassGroup R, _
  obtain ⟨B,hB,hβ⟩ := quadratic_order_basis a b c f hK (by omega) hD
  let β : R := B 1
  have ha := form_leading_pos hp
  have hd := form_discr_neg hp
  have hd4 := form_discr_lt_neg_four hK hf hD hd
  let I : Ideal R := Ideal.span ({(a : R), β} : Set R)
  have hIa : (a : R) ≠ 0 := by exact_mod_cast ha.ne'
  have hIprod : I * Ideal.span ({(a : R), (b : R)-β} : Set R) = Ideal.span {(a : R)} := by
    apply form_ideal_mul_pair a b c β (a : R) ((b : R)-β) _ _ hg
    · ring
    · push_cast at hβ
      linear_combination -hβ
  have hI : IsUnit (I : FractionalIdeal R⁰ E) :=
    coeIdeal_unit_of_mul_principal _ _ hIa hIprod
  let U := hI.unit
  let g := (ClassGroup.mk E U)⁻¹
  refine ⟨g, ?_⟩
  intro n hn
  let X := {v : ℤ × ℤ // quadraticForm a b c v = (n : ℤ)}
  let Y := {J : Ideal R // Nat.card (R ⧸ J) = n ∧
    ∃ V : (FractionalIdeal R⁰ E)ˣ, V.val = J ∧ ClassGroup.mk E V = g}
  change Finite X ∧ Finite Y ∧ Nat.card X = 2 * Nat.card Y
  letI : Finite X := form_count_finite ha hd
  refine ⟨inferInstance, ?_⟩
  let α (v : ℤ × ℤ) : R := formAlpha a β v.1 v.2
  let γ (v : ℤ × ℤ) : R := formGamma b c β v.1 v.2
  let J (v : ℤ × ℤ) : Ideal R := Ideal.span {α v, γ v}
  have hIJ (v : ℤ × ℤ) : I*J v = Ideal.span {α v} := by
    obtain ⟨h₁,h₂⟩ := form_pair_relations a b c β hβ v.1 v.2
    exact form_ideal_mul_pair a b c β (α v) (γ v) h₁ h₂ hg
  have hJcard (v : ℤ × ℤ) (hv : v ≠ 0) :
      Nat.card (R ⧸ J v) = (quadraticForm a b c v).toNat :=
    form_pair_index B hB a b c v.1 v.2 hβ (hp v hv)
  have hnonzero (v : X) : v.val ≠ 0 := by
    intro h
    have he := v.property
    rw [h, show quadraticForm a b c 0 = 0 by simp [quadraticForm]] at he
    omega
  have hα₀ : α 0 = 0 := by simp [α, formAlpha]
  have hαinj : Function.Injective α := by
    intro v w h
    obtain ⟨h₁,h₂⟩ := formAlpha_inj B hB ha.ne' h
    exact Prod.ext h₁ h₂
  let map (v : X) : Y := by
    have ha' : α v.val ≠ 0 := by
      rw [← hα₀]
      exact hαinj.ne (hnonzero v)
    have hj := coeIdeal_unit_of_mul_principal (J v.val) I ha' (by rw [mul_comm, hIJ])
    refine ⟨J v.val, ?_, hj.unit, hj.unit_spec, ?_⟩
    · rw [hJcard v.val (hnonzero v), v.property, Int.toNat_natCast]
    · exact (class_inverse_iff_principal U hj.unit hI.unit_spec hj.unit_spec).mpr
        ⟨α v.val, ha', hIJ v.val⟩
  have hs : Function.Surjective map := by
    intro z
    obtain ⟨V,hV,hclass⟩ := z.property.2
    obtain ⟨d,hd₀,hIJ'⟩ :=
      (class_inverse_iff_principal U V hI.unit_spec hV).mp hclass
    have hdI : d ∈ I := by
      apply Ideal.mul_le_left (J := z.val)
      rw [hIJ']
      exact Ideal.subset_span (by simp)
    obtain ⟨x,y,hxy⟩ := formAlpha_surj B hB a b c hβ d hdI
    let v : ℤ × ℤ := (x,y)
    have hvd : α v = d := hxy
    have hv : v ≠ 0 := by
      intro he
      rw [he,hα₀] at hvd
      exact hd₀ hvd.symm
    have hJ' : J v = z.val := by
      apply cancel_ideal_of_unit hI
      rw [hIJ, hvd, hIJ']
    have hcard := hJcard v hv
    rw [hJ', z.property.1] at hcard
    have hval : quadraticForm a b c v = (n : ℤ) := by
      have hpos := hp v hv
      omega
    exact ⟨⟨v,hval⟩, Subtype.ext hJ'⟩
  let op (v : X) : X := ⟨-v.val, by
    have h : quadraticForm a b c (-v.val) = quadraticForm a b c v.val := by
      simp only [quadraticForm, Prod.fst_neg, Prod.snd_neg]
      ring
    exact h.trans v.property⟩
  have hop (v : X) : op v ≠ v := by
    intro h
    have h₁ := congrArg (fun z : X => z.val.1) h
    have h₂ := congrArg (fun z : X => z.val.2) h
    change -v.val.1 = v.val.1 at h₁
    change -v.val.2 = v.val.2 at h₂
    apply hnonzero v
    apply Prod.ext
    · change v.val.1 = 0
      omega
    · change v.val.2 = 0
      omega
  have hαneg (v : ℤ × ℤ) : α (-v) = -α v := by
    simp [α, formAlpha] <;> ring
  have hfiber (v w : X) : map w = map v ↔ w = v ∨ w = op v := by
    constructor
    · intro he
      have hj : J w.val = J v.val := congrArg Subtype.val he
      have hp' : Ideal.span ({α v.val} : Set R) = Ideal.span {α w.val} := by
        rw [← hIJ, ← hIJ, hj]
      obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hp'
      have hd4' : b^2-4*(a*c) < -4 := by linarith only [hd4, show 4*(a*c) = 4*a*c by ring]
      rcases quadratic_units_sign B hB hβ hd4' u with h | h
      · left
        rw [h,mul_one] at hu
        exact Subtype.ext (hαinj hu.symm)
      · right
        rw [h,mul_neg_one, ← hαneg] at hu
        exact Subtype.ext (hαinj hu.symm)
    · rintro (rfl | rfl)
      · rfl
      · apply Subtype.ext
        change J (-v.val) = J v.val
        apply cancel_ideal_of_unit hI
        rw [hIJ, hIJ, hαneg]
        apply Ideal.span_singleton_eq_span_singleton.mpr
        exact ⟨-1, by simp⟩
  exact card_of_two_to_one map hs op hop hfiber

private def conductorMultiple {K : Type*} [Field K] (f : ℕ) (x : 𝓞 K) :
    quadraticOrder K f :=
  ⟨(f : 𝓞 K)*x, Algebra.subset_adjoin ⟨x,rfl⟩⟩

private theorem int_coprime_identity {n f : ℕ} (h : n.Coprime f) :
    ∃ a b : ℤ, a*(n : ℤ)+b*(f : ℤ)=1 := h.isCoprime

private theorem conductor_in_map {K : Type*} [Field K] (f : ℕ)
    (J : Ideal (quadraticOrder K f)) {x : 𝓞 K}
    (hx : x ∈ J.map (quadraticOrder K f).val.toRingHom) :
    ∀ t : 𝓞 K, conductorMultiple f (t*x) ∈ J := by
  rw [Ideal.map] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    intro t
    convert J.mul_mem_left (conductorMultiple f t) hy using 1
    apply Subtype.ext
    change (f : 𝓞 K) * (t * y.val) = ((f : 𝓞 K) * t) * y.val
    ring
  | zero =>
    intro t
    convert J.zero_mem using 1
    apply Subtype.ext
    change (f : 𝓞 K) * (t * 0) = 0
    ring
  | add x y _ _ hx hy =>
    intro t
    convert J.add_mem (hx t) (hy t) using 1
    apply Subtype.ext
    change (f : 𝓞 K) * (t * (x+y)) = (f : 𝓞 K) * (t*x) + (f : 𝓞 K) * (t*y)
    ring
  | smul s x _ hx =>
    intro t
    convert hx (t*s) using 1
    apply Subtype.ext
    change (f : 𝓞 K) * (t * (s*x)) = (f : 𝓞 K) * ((t*s)*x)
    ring

private theorem order_comap_map_of_coprime {K : Type*} [Field K] {f n : ℕ}
    (J : Ideal (quadraticOrder K f)) (hn : (n : quadraticOrder K f) ∈ J) (h : n.Coprime f) :
    (J.map (quadraticOrder K f).val.toRingHom).comap (quadraticOrder K f).val.toRingHom = J := by
  apply le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  obtain ⟨a,b,hab⟩ := int_coprime_identity h
  have hf : conductorMultiple f x.val = (f : quadraticOrder K f) * x := by
    apply Subtype.ext
    rfl
  have hm := conductor_in_map f J hx 1
  rw [one_mul] at hm
  change conductorMultiple f x.val ∈ J at hm
  rw [hf] at hm
  have he : ((a : quadraticOrder K f)*(n : quadraticOrder K f) +
      (b : quadraticOrder K f)*(f : quadraticOrder K f)) = 1 := by
    simpa using congrArg (fun z : ℤ => (z : quadraticOrder K f)) hab
  have h₁ := J.mul_mem_left ((a : quadraticOrder K f)*x) hn
  have h₂ := J.mul_mem_left (b : quadraticOrder K f) hm
  convert J.add_mem h₁ h₂ using 1
  linear_combination -x*he

private theorem order_map_comap_of_coprime {K : Type*} [Field K] {f n : ℕ}
    (I : Ideal (𝓞 K)) (hn : (n : 𝓞 K) ∈ I) (h : n.Coprime f) :
    (I.comap (quadraticOrder K f).val.toRingHom).map (quadraticOrder K f).val.toRingHom = I := by
  apply le_antisymm Ideal.map_comap_le ?_
  intro x hx
  let φ := (quadraticOrder K f).val.toRingHom
  let J := (I.comap φ).map φ
  change x ∈ J
  obtain ⟨a,b,hab⟩ := int_coprime_identity h
  have he : (a : 𝓞 K)*(n : 𝓞 K) + (b : 𝓞 K)*(f : 𝓞 K) = 1 := by
    simpa using congrArg (fun z : ℤ => (z : 𝓞 K)) hab
  have h₁ : (n : 𝓞 K) ∈ J := by
    have hn' : (n : quadraticOrder K f) ∈ I.comap φ := by exact hn
    exact Ideal.mem_map_of_mem φ hn'
  have h₂ : (f : 𝓞 K)*x ∈ J := by
    have hf : conductorMultiple f x ∈ I.comap φ := I.mul_mem_left _ hx
    exact Ideal.mem_map_of_mem φ hf
  convert J.add_mem (J.mul_mem_left ((a : 𝓞 K)*x) h₁)
    (J.mul_mem_left (b : 𝓞 K) h₂) using 1
  linear_combination -x*he

private noncomputable def order_quotient_equiv_of_coprime {K : Type*} [Field K] {f n : ℕ}
    (I : Ideal (𝓞 K)) (hn : (n : 𝓞 K) ∈ I) (h : n.Coprime f) :
    (quadraticOrder K f ⧸ I.comap (quadraticOrder K f).val.toRingHom) ≃+* (𝓞 K ⧸ I) := by
  let φ := (quadraticOrder K f).val.toRingHom
  refine RingEquiv.ofBijective (Ideal.quotientMap I φ le_rfl)
    ⟨Ideal.quotientMap_injective, ?_⟩
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  let y : quadraticOrder K f := conductorMultiple f x
  obtain ⟨a,b,hab⟩ := int_coprime_identity h
  refine ⟨Ideal.Quotient.mk (I.comap φ) ((b : quadraticOrder K f)*y), ?_⟩
  rw [Ideal.quotientMap_mk]
  change Ideal.Quotient.mk I ((b : 𝓞 K)*((f : 𝓞 K)*x)) = Ideal.Quotient.mk I x
  apply Ideal.Quotient.eq.mpr
  have he : (a : 𝓞 K)*(n : 𝓞 K) + (b : 𝓞 K)*(f : 𝓞 K) = 1 := by
    simpa using congrArg (fun z : ℤ => (z : 𝓞 K)) hab
  convert I.mul_mem_left (-(a : 𝓞 K)*x) hn using 1
  linear_combination x*he

private theorem cast_card_mem_ideal {R : Type*} [CommRing R] (I : Ideal R)
    (h : Nat.card (R ⧸ I) ≠ 0) : (Nat.card (R ⧸ I) : R) ∈ I := by
  letI : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_natCast, ← nsmul_one]
  exact card_nsmul_eq_zero'

private theorem quotient_card_dvd_of_le {R : Type*} [CommRing R]
    {I J : Ideal R} (h : I ≤ J) : Nat.card (R ⧸ J) ∣ Nat.card (R ⧸ I) := by
  let φ := Ideal.quotientMap J (RingHom.id R) (show I ≤ J.comap (RingHom.id R) from h)
  exact AddSubgroup.card_dvd_of_surjective φ.toAddMonoidHom
    (Ideal.quotientMap_surjective (H := h) Function.surjective_id)

private theorem span_nat_coprime {R : Type*} [CommRing R] {m n : ℕ} (h : m.Coprime n) :
    IsCoprime (Ideal.span ({(m : R)} : Set R)) (Ideal.span ({(n : R)} : Set R)) := by
  have h' := h.isCoprime.map (Int.castRingHom R)
  exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (by simpa using h')

private theorem coprime_product_data {R : Type*} [CommRing R]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    {I J : Ideal R} (hI : Nat.card (R ⧸ I) = m) (hJ : Nat.card (R ⧸ J) = n) :
    Nat.card (R ⧸ (I*J)) = m*n ∧
      (I*J) ⊔ Ideal.span {(m : R)} = I ∧
      (I*J) ⊔ Ideal.span {(n : R)} = J := by
  let M : Ideal R := Ideal.span {(m : R)}
  let N : Ideal R := Ideal.span {(n : R)}
  have hM : M ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr
    (hI ▸ cast_card_mem_ideal I (by rw [hI]; omega))
  have hN : N ≤ J := (Ideal.span_singleton_le_iff_mem _).mpr
    (hJ ▸ cast_card_mem_ideal J (by rw [hJ]; omega))
  have hMN := Ideal.isCoprime_iff_sup_eq.mp (span_nat_coprime (R := R) h)
  change M ⊔ N = ⊤ at hMN
  have h𝓘 : M ⊔ J = ⊤ := top_unique (hMN ▸ sup_le_sup_left hN M)
  have h𝓙 : N ⊔ I = ⊤ := top_unique (by rw [← hMN, sup_comm M]; exact sup_le_sup_left hM N)
  have hIJ : I ⊔ J = ⊤ := top_unique (hMN ▸ sup_le_sup hM hN)
  have hC : Nat.card (R ⧸ (I*J)) = m*n := by
    rw [show Nat.card (R ⧸ I*J) = Nat.card (R ⧸ I)*Nat.card (R ⧸ J) from
      cardQuot_mul_of_coprime (Ideal.isCoprime_iff_sup_eq.mpr hIJ), hI,hJ]
  refine ⟨hC, ?_, ?_⟩
  · change (I*J) ⊔ M = I
    rw [Ideal.mul_sup_eq_of_coprime_right (by simpa [sup_comm] using h𝓘), sup_eq_left.mpr hM]
  · change (I*J) ⊔ N = J
    rw [mul_comm I, Ideal.mul_sup_eq_of_coprime_right (by simpa [sup_comm] using h𝓙),
      sup_eq_left.mpr hN]

private theorem split_coprime_ideal {R : Type*} [CommRing R]
    (hcard : ∀ m : ℕ, 0 < m → Nat.card (R ⧸ Ideal.span ({(m : R)} : Set R)) = m^2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (K : Ideal R) (hK : Nat.card (R ⧸ K) = m*n) :
    let I := K ⊔ Ideal.span ({(m : R)} : Set R)
    let J := K ⊔ Ideal.span ({(n : R)} : Set R)
    I*J = K ∧ Nat.card (R ⧸ I) = m ∧ Nat.card (R ⧸ J) = n := by
  let M : Ideal R := Ideal.span {(m : R)}
  let N : Ideal R := Ideal.span {(n : R)}
  let I := K ⊔ M
  let J := K ⊔ N
  change I*J = K ∧ _
  have hMN := Ideal.isCoprime_iff_sup_eq.mp (span_nat_coprime (R := R) hc)
  change M ⊔ N = ⊤ at hMN
  have hIJ : I ⊔ J = ⊤ := top_unique (hMN ▸ sup_le_sup le_sup_right le_sup_right)
  have hprod : I*J = K := by
    apply le_antisymm ?_ ?_
    · dsimp [I, J]
      rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      have h : M*N ≤ K := by
        dsimp [M, N]
        rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, Ideal.span_singleton_le_iff_mem,
          ← hK]
        exact cast_card_mem_ideal K (by rw [hK]; positivity)
      exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right h)
    · rw [Ideal.mul_eq_inf_of_coprime hIJ]
      exact le_inf le_sup_left le_sup_left
  let x := Nat.card (R ⧸ I)
  let y := Nat.card (R ⧸ J)
  have he : x*y = m*n := by
    change Nat.card (R ⧸ I)*Nat.card (R ⧸ J) = _
    rw [← show Nat.card (R ⧸ I*J) = Nat.card (R ⧸ I)*Nat.card (R ⧸ J) from
      cardQuot_mul_of_coprime (Ideal.isCoprime_iff_sup_eq.mpr hIJ), hprod, hK]
  have hx : x ∣ m^2 := hcard m hm ▸ quotient_card_dvd_of_le (show M ≤ I from le_sup_right)
  have hy : y ∣ n^2 := hcard n hn ▸ quotient_card_dvd_of_le (show N ≤ J from le_sup_right)
  have hx' : x ∣ m := ((hc.pow_left 2).of_dvd_left hx).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right x y)
  have hy' : y ∣ n := ((hc.symm.pow_left 2).of_dvd_left hy).dvd_of_dvd_mul_right
    (by rw [mul_comm n m, ← he]; exact dvd_mul_left y x)
  have hxl := Nat.le_of_dvd hm hx'
  have hyl := Nat.le_of_dvd hn hy'
  have hxe : x = m := by
    by_contra hne
    have hh : x*n < m*n := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hxl hne) hn
    exact (not_lt_of_ge (Nat.mul_le_mul_left x hyl)) (he ▸ hh)
  have hye : y = n := by
    rw [hxe] at he
    exact mul_left_cancel₀ hm.ne' he
  exact ⟨hprod, hxe, hye⟩

private theorem ideal_card_nat_span {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (B : Basis (Fin 2) ℤ R) (m : ℕ) (hm : 0 < m) :
    Nat.card (R ⧸ Ideal.span ({(m : R)} : Set R)) = m^2 := by
  classical
  letI := Module.Free.of_basis B
  letI := Module.Finite.of_basis B
  let J := Ideal.span ({(m : R)} : Set R)
  have hmR : (m : R) ≠ 0 := by exact_mod_cast hm.ne'
  let C : Basis (Fin 2) ℤ (J.restrictScalars ℤ) := Ideal.basisSpanSingleton B hmR
  have he : ((fun x : J.restrictScalars ℤ => (x : R)) ∘ C) =
      fun i => (m : R)*B i := by
    funext i
    exact Ideal.basisSpanSingleton_apply B hmR i
  change Nat.card (R ⧸ J.restrictScalars ℤ) = _
  rw [← Submodule.natAbs_det_basis_change B _ C, he, Basis.det_apply]
  have ht : B.toMatrix (fun i => (m : R)*B i) = Algebra.leftMulMatrix B (m : R) := by
    ext i j
    simp only [Basis.toMatrix_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  rw [ht, ← Algebra.norm_eq_matrix_det, show (m : R) = algebraMap ℤ R (m : ℤ) by simp,
    Algebra.norm_algebraMap, finrank_eq_card_basis B]
  simp

private theorem artinParameter_good {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    {f : ℕ} (χ : ArtinCharacter K L)
    (Art : ClassGroup (quadraticOrder K f) ≃* (L ≃ₐ[K] L))
    (p : HeightOneSpectrum (𝓞 K))
    (U : (FractionalIdeal (quadraticOrder K f)⁰ (FractionRing (quadraticOrder K f)))ˣ)
    (h : ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
      P.toAddSubgroup.inertia (L ≃ₐ[K] L) = ⊥ ∧
      IsArithFrobAt (𝓞 K) (Art (ClassGroup.mk (FractionRing (quadraticOrder K f)) U)) P) :
    artinParameter χ p = χ (Art (ClassGroup.mk (FractionRing (quadraticOrder K f)) U)) := by
  classical
  let P := Classical.indefiniteDescription
    (fun P : Ideal (𝓞 L) => P.IsMaximal ∧ P.LiesOver p.asIdeal)
    (Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p.asIdeal)
  letI : P.val.IsMaximal := P.property.1
  obtain ⟨hI,hF⟩ := h P.val P.property.1.isPrime P.property.2
  have hcond : ∀ σ ∈ P.val.toAddSubgroup.inertia (L ≃ₐ[K] L), χ σ = 1 := by
    intro σ hσ
    rw [hI, Subgroup.mem_bot] at hσ
    simp [hσ]
  let σ := arithFrobAt (𝓞 K) (L ≃ₐ[K] L) P.val
  have hσ : IsArithFrobAt (𝓞 K) σ P.val := IsArithFrobAt.arithFrobAt (𝓞 K) _ _
  have hσ' := hσ.mul_inv_mem_inertia hF
  change σ * _⁻¹ ∈ P.val.toAddSubgroup.inertia (L ≃ₐ[K] L) at hσ'
  rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at hσ'
  unfold artinParameter
  change (if ∀ τ ∈ P.val.toAddSubgroup.inertia (L ≃ₐ[K] L), χ τ = 1
    then (χ σ : ℂ) else 0) = _
  rw [if_pos hcond, hσ']

private theorem dedekind_LSeries_summable (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℂ)) s := by
  let t := (1+s.re)/2
  have ht : 1 < t := by dsimp [t]; linarith
  have hts : t < s.re := by dsimp [t]; linarith
  have hlim := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hpos := NumberField.dedekindZeta_residue_ne_zero K
  have hnot : ∀ᶠ (r : ℝ) in 𝓝[>] (1 : ℝ),
      (↑r-1)*NumberField.dedekindZeta K r ≠ (0 : ℂ) := by
    apply hlim.eventually_ne
    exact_mod_cast hpos
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), r < t :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ht)
  obtain ⟨r,hr,hne⟩ := (hlt.and hnot).exists
  have hsum : LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℂ))
      (r : ℂ) := by
    by_contra h
    rw [NumberField.dedekindZeta, LSeries.eq_zero_of_not_LSeriesSummable _ _ h, mul_zero] at hne
    exact hne rfl
  exact hsum.of_re_le_re (by simpa using (hr.trans hts).le)

open scoped nonZeroDivisors
open Module

private abbrev integralInvertibleIdeals (R : Type*) [CommRing R] [IsDomain R] :
    Submonoid (Ideal R) where
  carrier := {I | IsUnit (I : FractionalIdeal R⁰ (FractionRing R))}
  one_mem' := by
    change IsUnit ((1 : Ideal R) : FractionalIdeal R⁰ (FractionRing R))
    rw [Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]
    exact isUnit_one
  mul_mem' := by
    intro a b ha hb
    change IsUnit ((a*b : Ideal R) : FractionalIdeal R⁰ (FractionRing R))
    rw [FractionalIdeal.coeIdeal_mul]
    exact ha.mul hb

private noncomputable def integralIdealUnits {R : Type*} [CommRing R] [IsDomain R] :
    integralInvertibleIdeals R →* (FractionalIdeal R⁰ (FractionRing R))ˣ where
  toFun I := I.property.unit
  map_one' := by
    apply Units.ext
    change ((IsUnit.unit _ : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
      FractionalIdeal R⁰ (FractionRing R)) = 1
    rw [IsUnit.unit_spec]
    change ((1 : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) = 1
    rw [Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]
  map_mul' I J := by
    apply Units.ext
    change ((IsUnit.unit _ : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
      FractionalIdeal R⁰ (FractionRing R)) =
        (↑I.property.unit : FractionalIdeal R⁰ (FractionRing R)) * ↑J.property.unit
    rw [IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec]
    exact FractionalIdeal.coeIdeal_mul I.val J.val

private noncomputable def integralIdealClass {R : Type*} [CommRing R] [IsDomain R] :
    integralInvertibleIdeals R →* ClassGroup R :=
  (ClassGroup.mk (FractionRing R)).comp integralIdealUnits

private theorem integralIdeal_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    (I : integralInvertibleIdeals R) : I.val ≠ ⊥ := by
  intro h
  have hi := I.property
  change IsUnit (I.val : FractionalIdeal R⁰ (FractionRing R)) at hi
  rw [h, FractionalIdeal.coeIdeal_bot] at hi
  exact not_isUnit_zero hi

private theorem integralIdeal_count_finite {R : Type*} [CommRing R] [IsDomain R]
    [Ring.HasFiniteQuotients R] (n : ℕ) :
    Finite {I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = n} := by
  let S : Set (Ideal R) := {I | Nat.card (R ⧸ I) ≤ n}
  have hs : S.Finite := Ring.HasFiniteQuotients.finite_cardQuot_le n
  letI : Finite S := hs
  exact Finite.of_injective (fun I : {I : integralInvertibleIdeals R //
      Nat.card (R ⧸ I.val) = n} => (⟨I.val.val,I.property.le⟩ : S))
    (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val) he)))


open OMA.S_mo_447533
open scoped nonZeroDivisors

private theorem shifted_abs_int_summable {t : ℝ} (ht : 1 < t) :
    Summable fun z : ℤ => (1 + |(z : ℝ)|) ^ (-t) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-t)) := by
    have hn : Summable (fun n : ℕ => (n : ℝ) ^ (-t)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hn
  apply Summable.of_nat_of_neg
  · simpa [abs_of_nonneg, add_comm] using h
  · simpa [abs_of_nonneg, add_comm] using h

private theorem epstein_norm_summable {a b c : ℤ}
    (hp : ∀ v : ℤ × ℤ, v ≠ 0 → 0 < quadraticForm a b c v)
    (ha : 0 < a) (hd : b^2-4*a*c < 0) {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : {v : ℤ × ℤ // v ≠ 0} =>
      ‖1 / ((quadraticForm a b c v : ℂ) ^ s)‖ := by
  let t := s.re
  let w (z : ℤ) : ℝ := (1 + |(z : ℝ)|) ^ (-t)
  have hw : Summable w := shifted_abs_int_summable hs
  have hw₀ (z : ℤ) : 0 ≤ w z := Real.rpow_nonneg (by positivity) _
  have hprod : Summable (fun v : ℤ × ℤ => w v.1 * w v.2) := by
    refine (summable_prod_of_nonneg (fun v => mul_nonneg (hw₀ v.1) (hw₀ v.2))).mpr
      ⟨fun x => hw.mul_left (w x), ?_⟩
    simpa only [tsum_mul_left] using hw.mul_right (∑' z, w z)
  let T := {v : ℤ × ℤ // v ≠ 0}
  let changeVars (v : T) : ℤ × ℤ := (2*a*v.val.1+b*v.val.2,v.val.2)
  have hf : Function.Injective changeVars := by
    intro v v' h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change v.val.2 = v'.val.2 at h₂
    change 2*a*v.val.1+b*v.val.2 = 2*a*v'.val.1+b*v'.val.2 at h₁
    rw [h₂, add_left_inj] at h₁
    exact Subtype.ext (Prod.ext (mul_left_cancel₀ (by positivity : 2*a ≠ 0) h₁) h₂)
  let C : ℝ := 16*(a : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ((hprod.comp_injective hf).mul_left (C^t)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro v
  let X : ℤ := (changeVars v).1
  let Y : ℤ := (changeVars v).2
  let Q := quadraticForm a b c v.val
  have hQ := hp v.val v.property
  have hQ₁ : 1 ≤ Q := by omega
  have hXi : |X| ≤ X^2 := by
    exact abs_le.mpr ⟨by nlinarith only [Int.le_self_sq (-X)], Int.le_self_sq X⟩
  have hYi : |Y| ≤ Y^2 := by
    exact abs_le.mpr ⟨by nlinarith only [Int.le_self_sq (-Y)], Int.le_self_sq Y⟩
  have hX : |(X : ℝ)| ≤ (X : ℝ)^2 := by exact_mod_cast hXi
  have hY : |(Y : ℝ)| ≤ (Y : ℝ)^2 := by exact_mod_cast hYi
  have he : X^2 + (4*a*c-b^2)*Y^2 = 4*a*Q := by
    dsimp [X,Y,changeVars,Q,quadraticForm]
    ring
  have hle : X^2 + Y^2 ≤ 4*a*Q := by
    nlinarith only [he, mul_nonneg (show 0 ≤ 4*a*c-b^2-1 by omega) (sq_nonneg Y)]
  have hle' : (X : ℝ)^2+(Y : ℝ)^2 ≤ 4*(a : ℝ)*(Q : ℝ) := by exact_mod_cast hle
  have hbase : (1+|(X : ℝ)|)*(1+|(Y : ℝ)|) ≤ C*(Q : ℝ) := by
    dsimp [C]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
    have hq' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ₁
    nlinarith only [hle', hX, hY, sq_nonneg (|(X : ℝ)|-|(Y : ℝ)|),
      sq_abs (X : ℝ), sq_abs (Y : ℝ), mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hq'),
      ha', hq']
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  change ‖1 / ((Q : ℂ)^s)‖ ≤ C^t * (w X * w Y)
  rw [one_div, norm_inv, ← Complex.ofReal_intCast, Complex.norm_cpow_eq_rpow_re_of_pos hQr,
    ← Real.rpow_neg hQr.le]
  calc
    (Q : ℝ)^(-t) = C^t * (C*(Q : ℝ))^(-t) := by
      rw [Real.mul_rpow hC.le hQr.le, ← mul_assoc, ← Real.rpow_add hC]
      simp
    _ ≤ C^t * ((1+|(X : ℝ)|)*(1+|(Y : ℝ)|))^(-t) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by dsimp [t]; linarith))
        (Real.rpow_nonneg hC.le _)
    _ = C^t * (w X * w Y) := by
      exact congrArg (C^t * ·) (Real.mul_rpow (by positivity : 0 ≤ 1+|(X : ℝ)|)
        (by positivity : 0 ≤ 1+|(Y : ℝ)|))

private noncomputable def classCount {R : Type*} [CommRing R] [IsDomain R]
    (g : ClassGroup R) (n : ℕ) : ℂ :=
  (Nat.card {J : Ideal R // Nat.card (R ⧸ J) = n ∧
    ∃ U : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      U.val = J ∧ ClassGroup.mk (FractionRing R) U = g} : ℂ)

private theorem epstein_eq_class_series {R : Type*} [CommRing R] [IsDomain R]
    (g : ClassGroup R) {a b c : ℤ}
    (hp : ∀ v : ℤ × ℤ, v ≠ 0 → 0 < quadraticForm a b c v)
    (ha : 0 < a) (hd : b^2-4*a*c < 0)
    (hcount : ∀ n : ℕ, 0 < n →
      Finite {v : ℤ × ℤ // quadraticForm a b c v = (n : ℤ)} ∧
      (Nat.card {v : ℤ × ℤ // quadraticForm a b c v = (n : ℤ)} : ℂ) =
        2 * classCount g n)
    {s : ℂ} (hs : 1 < s.re) :
    epsteinZeta a b c s = 2 * LSeries (classCount g) s := by
  classical
  let T := {v : ℤ × ℤ // v ≠ 0}
  let q (v : T) := (quadraticForm a b c v.val).toNat
  have hq (v : T) : (q v : ℤ) = quadraticForm a b c v.val :=
    Int.toNat_of_nonneg (hp v.val v.property).le
  have hqpos (v : T) : 0 < q v := by
    exact_mod_cast (hq v).symm ▸ hp v.val v.property
  let w (v : T) : ℂ := 1 / ((quadraticForm a b c v.val : ℂ) ^ s)
  have hsum : Summable w := (epstein_norm_summable hp ha hd hs).of_norm
  unfold epsteinZeta LSeries
  rw [← tsum_mul_left]
  change (∑' v, w v) = _
  rw [← (hsum.hasSum.tsum_fiberwise q).tsum_eq]
  apply tsum_congr
  intro n
  change (∑' v : {v : T // q v = n}, w v.val) =
    2 * LSeries.term (classCount g) s n
  by_cases hn : n = 0
  · subst n
    letI : IsEmpty {v : T // q v = 0} :=
      ⟨fun v => (hqpos v.val).ne' v.property⟩
    simp
  have hn' := Nat.pos_of_ne_zero hn
  have hneq (v : ℤ × ℤ) (h : quadraticForm a b c v = (n : ℤ)) : v ≠ 0 := by
    rintro rfl
    have hcast : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    exact hcast (by simpa [quadraticForm] using h.symm)
  let e : {v : T // q v = n} ≃ {v : ℤ × ℤ // quadraticForm a b c v = (n : ℤ)} :=
    { toFun := fun v => ⟨v.val.val, (hq v.val).symm.trans (by rw [v.property])⟩
      invFun := fun v => ⟨⟨v.val,hneq v.val v.property⟩, by
        dsimp [q]
        rw [v.property, Int.toNat_natCast]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨hfin,hc⟩ := hcount n hn'
  letI := Fintype.ofFinite {v : ℤ × ℤ // quadraticForm a b c v = (n : ℤ)}
  have hc' (v : {v : T // q v = n}) : w v.val = 1 / ((n : ℂ) ^ s) := by
    dsimp [w]
    congr 2
    exact_mod_cast (e v).property
  rw [tsum_congr hc', e.tsum_eq (fun _ => 1 / ((n : ℂ) ^ s)), tsum_fintype,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    hc, LSeries.term_of_ne_zero hn]
  ring


private theorem complex_char_norm_one {G : Type*} [Group G] [Finite G]
    (χ : G →* ℂˣ) (g : G) : ‖(χ g : ℂ)‖ = 1 := by
  have h : (χ g : ℂ)^Nat.card G = 1 := by
    have e := congrArg (fun x : G => (χ x : ℂ)) (pow_card_eq_one' (x := g))
    simpa only [map_pow, Units.val_pow_eq_pow_val, map_one, Units.val_one] using e
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hp := congrArg norm h
  rw [norm_pow, norm_one] at hp
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp (by simpa only [one_pow] using hp)

private theorem complex_char_sum {G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] (g : G) :
    (∑ χ : G →* ℂˣ, (χ g : ℂ)) = if g = 1 then (Nat.card G : ℂ) else 0 := by
  classical
  split_ifs with hg
  · subst g
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact congrArg Nat.cast (Fintype.card_eq_nat_card.trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ))
  · obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
    have hχ' : (χ g : ℂ) ≠ 1 := by
      intro h
      apply hχ
      exact Units.ext h
    refine eq_zero_of_mul_eq_self_left hχ' ?_
    simp only [Finset.mul_sum, ← Units.val_mul, ← MonoidHom.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' => rfl

private theorem complex_char_indicator {G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] (g c : G) :
    (∑ χ : G →* ℂˣ, ((χ g : ℂ)⁻¹ / (Nat.card G : ℂ)) * (χ c : ℂ)) =
      if c = g then (1 : ℂ) else 0 := by
  classical
  calc
    _ = (∑ χ : G →* ℂˣ, (χ (g⁻¹*c) : ℂ)) / (Nat.card G : ℂ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro χ _
      rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      ring
    _ = _ := by
      rw [complex_char_sum]
      have hn : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
      by_cases h : c = g
      · subst c
        simp [hn]
      · have h' : g⁻¹ * c ≠ 1 := fun he => h (inv_mul_eq_one.mp he).symm
        simp [h,h']
private theorem finite_type_summable {ι G : Type*} [Finite ι] [AddCommMonoid G]
    [TopologicalSpace G] (u : ι → G) : Summable u :=
  summable_of_hasFiniteSupport (Set.toFinite _)

private theorem dedekind_ideal_rpow_summable (K : Type*) [Field K] [NumberField K]
    {t : ℝ} (ht : 1 < t) :
    Summable fun I : (Ideal (𝓞 K))⁰ => ((I.val.absNorm : ℕ) : ℝ) ^ (-t) := by
  classical
  let q : (Ideal (𝓞 K))⁰ → ℕ := fun I => I.val.absNorm
  rw [← (Equiv.sigmaFiberEquiv q).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)).mpr ⟨?_, ?_⟩
  · intro n
    have hfin := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n
    letI : Finite {I : Ideal (𝓞 K) // I.absNorm = n} := hfin
    letI : Finite {I // q I = n} := Finite.of_injective
      (fun I : {I // q I = n} => (⟨I.val.val, I.property⟩ : {J : Ideal (𝓞 K) // J.absNorm = n}))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : {J : Ideal (𝓞 K) // J.absNorm = n} => z.val) h)))
    exact finite_type_summable _
  · have hs := (dedekind_LSeries_summable K (s := (t : ℂ)) (by simpa using ht)).norm
    refine hs.congr ?_
    intro n
    by_cases hn : n = 0
    · subst n
      letI : IsEmpty {I // q I = 0} :=
        ⟨fun I => Ideal.absNorm_ne_zero_of_nonZeroDivisors I.val I.property⟩
      simp
    let e : {I // q I = n} ≃ {I : Ideal (𝓞 K) // I.absNorm = n} :=
      { toFun := fun I => ⟨I.val.val,I.property⟩
        invFun := fun I => ⟨⟨I.val, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
          (I.property.trans_ne hn)⟩,I.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    letI : Finite {I : Ideal (𝓞 K) // I.absNorm = n} := Ideal.finite_setOfPred_absNorm_eq n
    letI := Fintype.ofFinite {I : Ideal (𝓞 K) // I.absNorm = n}
    calc
      _ = (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ) * (n : ℝ) ^ (-t) := by
        rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
          Complex.ofReal_re, div_eq_mul_inv, Real.rpow_neg (by positivity)]
      _ = _ := by
        change _ = ∑' I : {I // q I = n}, (q I.val : ℝ)^(-t)
        rw [tsum_congr (fun I : {I // q I = n} => by rw [I.property]),
          e.tsum_eq (fun _ => (n : ℝ)^(-t)), tsum_fintype, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

private theorem order_ideal_rpow_summable {K : Type*} [Field K] [NumberField K] {f : ℕ}
    (B : Basis (Fin 2) ℤ (𝓞 K)) (hf : 0 < f) {t : ℝ} (ht : 1 < t) :
    Summable fun I : integralInvertibleIdeals (quadraticOrder K f) =>
      (Nat.card (quadraticOrder K f ⧸ I.val) : ℝ) ^ (-t) := by
  classical
  let R := quadraticOrder K f
  let φ := R.val.toRingHom
  let A := integralInvertibleIdeals R
  let M : Ideal (𝓞 K) := Ideal.span {(f : 𝓞 K)}
  have hM : M.absNorm = f^2 := ideal_card_nat_span B f hf
  let extn (I : A) : (Ideal (𝓞 K))⁰ :=
    ⟨I.val.map φ, mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun h => integralIdeal_ne_bot I
        (by
        apply bot_unique
        have hh := (Ideal.map_eq_bot_iff_le_ker φ).mp h
        intro x hx
        exact Ideal.mem_bot.mpr (Subtype.val_injective (hh hx))))⟩
  let H (I : A) := I.val.toAddSubgroup.map φ.toAddMonoidHom
  have hMle : M.toAddSubgroup ≤ φ.toAddMonoidHom.range := by
    intro x hx
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨conductorMultiple f y, by change (f : 𝓞 K)*y = x; simpa [mul_comm] using hy.symm⟩
  have hR : φ.toAddMonoidHom.range.index ≤ f^2 := by
    have h := AddSubgroup.index_dvd_of_le hMle
    change _ ∣ M.absNorm at h
    rw [hM] at h
    exact Nat.le_of_dvd (by positivity) h
  have hle (I : A) : H I ≤ (extn I).val.toAddSubgroup := by
    rintro _ ⟨x,hx,rfl⟩
    exact Ideal.mem_map_of_mem φ hx
  have hge (I : A) : (M*(extn I).val).toAddSubgroup ≤ H I := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := (Ideal.mem_span_singleton_mul.mp hx)
    refine ⟨conductorMultiple f y, ?_, ?_⟩
    · simpa using conductor_in_map f I.val hy 1
    · exact hxy
  let C := (f : ℝ) ^ (2*t)
  have hbound (I : A) :
      (Nat.card (R ⧸ I.val) : ℝ)^(-t) ≤ C * ((extn I).val.absNorm : ℝ)^(-t) := by
    have hindex := (AddSubgroup.index_dvd_of_le (hle I))
    have he := I.val.toAddSubgroup.index_map_of_injective
      (f := φ.toAddMonoidHom) (show Function.Injective φ.toAddMonoidHom from Subtype.val_injective)
    have hpos : 0 < Nat.card (R ⧸ I.val) := by
      letI : Module.Finite ℤ R := Module.Finite.of_injective R.val.toLinearMap Subtype.val_injective
      letI := Ring.HasFiniteQuotients.finiteQuotient (integralIdeal_ne_bot I)
      exact Nat.card_pos
    have hrpos : 0 < φ.toAddMonoidHom.range.index :=
      Nat.pos_of_ne_zero (fun h => by
        have hd := AddSubgroup.index_dvd_of_le hMle
        change _ ∣ M.absNorm at hd
        rw [h, hM, zero_dvd_iff] at hd
        exact (by positivity : 0 < f^2).ne' hd)
    have hnorm : (extn I).val.absNorm ≤ Nat.card (R ⧸ I.val)*f^2 := by
      change (extn I).val.absNorm ∣ (H I).index at hindex
      rw [he] at hindex
      exact (Nat.le_of_dvd (Nat.mul_pos hpos hrpos) hindex).trans (Nat.mul_le_mul_left _ hR)
    have hn : 0 < ((extn I).val.absNorm : ℝ) := by
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors (extn I)
    have hp : 0 < (f : ℝ)^2 := by positivity
    have hle' : ((extn I).val.absNorm : ℝ) / (f : ℝ)^2 ≤ (Nat.card (R ⧸ I.val) : ℝ) :=
      (div_le_iff₀ hp).mpr (by exact_mod_cast hnorm)
    calc
      _ ≤ (((extn I).val.absNorm : ℝ) / (f : ℝ)^2)^(-t) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle' (by linarith)
      _ = _ := by
        rw [Real.div_rpow hn.le hp.le, ← Real.rpow_natCast_mul (by positivity : 0 ≤ (f : ℝ)),
          div_eq_mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ (f : ℝ)), mul_comm]
        norm_num [C]
  have hcard (J : (Ideal (𝓞 K))⁰) :
      ∃ _ : Finite {I // extn I = J}, Nat.card {I // extn I = J} ≤ 2^(f^2) := by
    let D := J.val.toAddSubgroup
    let E := (M*J.val).toAddSubgroup
    have hED : E ≤ D := Ideal.mul_le_right
    let P := E.addSubgroupOf D
    have hind := AddSubgroup.relIndex_mul_index hED
    change P.index * J.val.absNorm = (M*J.val).absNorm at hind
    rw [map_mul, hM] at hind
    have hp : P.index = f^2 := mul_right_cancel₀ (Ideal.absNorm_ne_zero_of_nonZeroDivisors J) hind
    letI : Finite (D ⧸ P) := Nat.finite_of_card_ne_zero (show P.index ≠ 0 from fun h => (Nat.ne_of_gt (by positivity : 0 < f^2)) (hp.symm.trans h))
    let q := QuotientAddGroup.mk' P
    let lift (I : {I // extn I = J}) : Set (D ⧸ P) :=
      (fun x : D => q x) '' ((H I.val).addSubgroupOf D : Set D)
    have suble (I : {I // extn I = J}) : P ≤ (H I.val).addSubgroupOf D := by
      have hh := hge I.val
      rw [I.property] at hh
      exact fun _ hx => hh hx
    have back (I : {I // extn I = J}) (x : D) :
        q x ∈ lift I → x ∈ (H I.val).addSubgroupOf D := by
      rintro ⟨y,hy,hxy⟩
      have hmem : x-y ∈ P := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change q (x-y) = 0
        change q y = q x at hxy
        rw [map_sub, hxy, sub_self]
      have h := ((H I.val).addSubgroupOf D).add_mem (suble I hmem) hy
      simpa using h
    have hi : Function.Injective lift := by
      intro I I' he
      have heq : H I.val = H I'.val := by
        ext x
        constructor
        · intro hx
          have hm := hle I.val hx
          rw [I.property] at hm
          exact back I' ⟨x,hm⟩ (he ▸ ⟨⟨x,hm⟩,hx,rfl⟩)
        · intro hx
          have hm := hle I'.val hx
          rw [I'.property] at hm
          exact back I ⟨x,hm⟩ (he.symm ▸ ⟨⟨x,hm⟩,hx,rfl⟩)
      apply Subtype.ext
      apply Subtype.ext
      ext x
      change x ∈ I.val.val ↔ x ∈ I'.val.val
      have hf' (J : A) : φ x ∈ H J ↔ x ∈ J.val := by
        constructor
        · rintro ⟨y,hy,he'⟩
          exact (Subtype.val_injective he') ▸ hy
        · exact fun hx => ⟨x,hx,rfl⟩
      rw [← hf' I.val, ← hf' I'.val, heq]
    letI := Finite.of_injective lift hi
    refine ⟨inferInstance, (Nat.card_le_card_of_injective lift hi).trans ?_⟩
    letI := Fintype.ofFinite (D ⧸ P)
    rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card]
    rw [← show P.index = Nat.card (D ⧸ P) from rfl, hp]
  rw [← (Equiv.sigmaFiberEquiv extn).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)).mpr ⟨?_, ?_⟩
  · intro J
    letI := (hcard J).choose
    exact finite_type_summable _
  · refine (((dedekind_ideal_rpow_summable K ht).mul_left C).mul_left
      ((2^(f^2) : ℕ) : ℝ)).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) ?_
    intro J
    letI := (hcard J).choose
    letI := Fintype.ofFinite {I // extn I = J}
    calc
      _ ≤ ∑' _ : {I // extn I = J}, C * (J.val.absNorm : ℝ)^(-t) := by
        apply Summable.tsum_le_tsum _ (finite_type_summable _) (finite_type_summable _)
        intro I
        change (Nat.card (R ⧸ I.val.val) : ℝ)^(-t) ≤ _
        simpa only [I.property] using hbound I.val
      _ ≤ _ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card]
        gcongr
        exact_mod_cast (hcard J).choose_spec
private noncomputable def orderCoeff {R : Type*} [CommRing R] [IsDomain R]
    (ψ : ClassGroup R →* ℂˣ) (n : ℕ) : ℂ :=
  ∑' I : {I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = n},
    (ψ (integralIdealClass I.val) : ℂ)

private theorem orderCoeff_zero {R : Type*} [CommRing R] [IsDomain R]
    [Ring.HasFiniteQuotients R] (ψ : ClassGroup R →* ℂˣ) :
    orderCoeff ψ 0 = 0 := by
  haveI : IsEmpty {I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = 0} :=
    ⟨fun I => (Ring.HasFiniteQuotients.cardQuot_pos _ (integralIdeal_ne_bot I.val)).ne' I.property⟩
  simp [orderCoeff]

private theorem order_norm_one {R : Type*} [CommRing R] [IsDomain R] :
    Nat.card (R ⧸ (1 : integralInvertibleIdeals R).val) = 1 := by
  change (1 : Ideal R).cardQuot = 1
  rw [Ideal.one_eq_top, Submodule.cardQuot_top]

private theorem orderCoeff_one {R : Type*} [CommRing R] [IsDomain R]
    (ψ : ClassGroup R →* ℂˣ) : orderCoeff ψ 1 = 1 := by
  let I : {I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = 1} :=
    ⟨1,order_norm_one⟩
  letI : Unique {I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = 1} :=
    ⟨⟨I⟩, fun J => Subtype.ext (Subtype.ext (by
      change J.val.val = (1 : Ideal R)
      rw [Ideal.one_eq_top]
      exact Submodule.cardQuot_eq_one_iff.mp J.property))⟩
  rw [orderCoeff, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  change (ψ (integralIdealClass 1) : ℂ) = 1
  rw [map_one, map_one, Units.val_one]

private noncomputable def orderCoprimeEquiv {R : Type*} [CommRing R] [IsDomain R]
    (hcard : ∀ m : ℕ, 0 < m → Nat.card (R ⧸ Ideal.span ({(m : R)} : Set R)) = m^2)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    ({I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = m} ×
      {J : integralInvertibleIdeals R // Nat.card (R ⧸ J.val) = n}) ≃
    {I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = m*n} := by
  let split (K : {I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = m*n}) :=
    split_coprime_ideal hcard hm hn h K.val.val K.property
  have invs (K : {I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = m*n}) :
      IsUnit ((K.val.val ⊔ Ideal.span {(m : R)} : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) ∧
      IsUnit ((K.val.val ⊔ Ideal.span {(n : R)} : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) := by
    have hk := K.val.property
    change IsUnit (K.val.val : FractionalIdeal R⁰ (FractionRing R)) at hk
    rw [← (split K).1, FractionalIdeal.coeIdeal_mul] at hk
    exact ⟨isUnit_of_mul_isUnit_left hk, isUnit_of_mul_isUnit_right hk⟩
  refine
    { toFun := fun IJ => ⟨IJ.1.val * IJ.2.val, (coprime_product_data hm hn h IJ.1.property IJ.2.property).1⟩
      invFun := fun K =>
        (⟨⟨_,(invs K).1⟩,(split K).2.1⟩, ⟨⟨_,(invs K).2⟩,(split K).2.2⟩)
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨I,J⟩
    have hh := coprime_product_data hm hn h I.property J.property
    exact Prod.ext (Subtype.ext (Subtype.ext hh.2.1)) (Subtype.ext (Subtype.ext hh.2.2))
  · exact fun K => Subtype.ext (Subtype.ext (split K).1)

private theorem orderCoeff_mul {R : Type*} [CommRing R] [IsDomain R]
    [Ring.HasFiniteQuotients R] (ψ : ClassGroup R →* ℂˣ)
    (hcard : ∀ m : ℕ, 0 < m → Nat.card (R ⧸ Ideal.span ({(m : R)} : Set R)) = m^2)
    {m n : ℕ} (h : m.Coprime n) :
    orderCoeff ψ (m*n) = orderCoeff ψ m * orderCoeff ψ n := by
  by_cases hm : 0 < m
  swap
  · obtain rfl : m = 0 := by omega
    simp [orderCoeff_zero]
  by_cases hn : 0 < n
  swap
  · obtain rfl : n = 0 := by omega
    simp [orderCoeff_zero]
  let e := orderCoprimeEquiv hcard hm hn h
  letI := integralIdeal_count_finite (R := R) m
  letI := integralIdeal_count_finite (R := R) n
  unfold orderCoeff
  rw [← e.tsum_eq]
  symm
  rw [tsum_mul_tsum_of_summable_norm (finite_type_summable _) (finite_type_summable _)]
  apply tsum_congr
  intro IJ
  symm
  change (ψ (integralIdealClass (IJ.1.val * IJ.2.val)) : ℂ) = _
  rw [map_mul, map_mul, Units.val_mul]

private theorem prime_cpow_power {p : ℕ} (hp : 0 < p) (s : ℂ) (n : ℕ) :
    ((↑(p^n : ℕ) : ℂ) ^ (-s)) = ((p : ℂ) ^ (-s))^n := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
private noncomputable def spectrumPrime {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  ⟨(Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal).choose,
    (Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal).choose_spec.choose_spec.2.2.1⟩

private noncomputable def spectrumDegree {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal).choose_spec.choose

private theorem spectrum_data {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) :
    0 < spectrumDegree P ∧ ((spectrumPrime P).val : 𝓞 K) ∈ P.asIdeal ∧
    P.asIdeal.absNorm = (spectrumPrime P).val ^ spectrumDegree P := by
  exact ⟨(Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal).choose_spec.choose_spec.1,
    (Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal).choose_spec.choose_spec.2.1,
    (Ideal.exists_prime_and_absNorm_eq_pow P.asIdeal).choose_spec.choose_spec.2.2.2⟩

private theorem spectrum_prime_dvd_iff {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (spectrumPrime P).val ∣ n ↔ (n : 𝓞 K) ∈ P.asIdeal := by
  constructor
  · rintro ⟨m,rfl⟩
    rw [Nat.cast_mul]
    exact P.asIdeal.mul_mem_right _ (spectrum_data P).2.1
  · intro hn
    by_contra hh
    have hc := (spectrumPrime P).property.coprime_iff_not_dvd.mpr hh
    have he := Ideal.isCoprime_iff_sup_eq.mp (span_nat_coprime (R := 𝓞 K) hc)
    exact P.isPrime.ne_top (top_unique (he ▸ sup_le
      (Ideal.span_singleton_le_iff_mem _ |>.mpr (spectrum_data P).2.1)
      (Ideal.span_singleton_le_iff_mem _ |>.mpr hn)))

private theorem spectrum_finite_fiber {K : Type*} [Field K] [NumberField K] (p : Nat.Primes) :
    Finite {P : HeightOneSpectrum (𝓞 K) // spectrumPrime P = p} := by
  let T := {I : Ideal (𝓞 K) | (p.val : 𝓞 K) ∈ I}
  letI : Finite T := Ring.HasFiniteQuotients.finite_setOfPred_mem _
    (by exact_mod_cast p.property.ne_zero)
  exact Finite.of_injective
    (fun P : {P : HeightOneSpectrum (𝓞 K) // spectrumPrime P = p} =>
      (⟨P.val.asIdeal, by
        change (p.val : 𝓞 K) ∈ P.val.asIdeal
        simpa only [P.property] using (spectrum_data P.val).2.1⟩ : T))
    (fun _ _ h => Subtype.ext (HeightOneSpectrum.ext (congrArg (fun I : T => I.val) h)))

private theorem spectrum_norm_gt_one {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) : 1 < P.asIdeal.absNorm := by
  rw [(spectrum_data P).2.2]
  exact one_lt_pow₀ (spectrumPrime P).property.one_lt (spectrum_data P).1.ne'

private theorem artinParameter_norm_le_one {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : ArtinCharacter K L) (P : HeightOneSpectrum (𝓞 K)) :
    ‖artinParameter χ P‖ ≤ 1 := by
  unfold artinParameter
  dsimp only
  split
  · rw [complex_char_norm_one]
  · simp

private theorem artin_term_norm_lt_one {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : ArtinCharacter K L) (P : HeightOneSpectrum (𝓞 K))
    {s : ℂ} (hs : 1 < s.re) :
    ‖artinParameter χ P * (P.asIdeal.absNorm : ℂ)^(-s)‖ < 1 := by
  have hp : (1 : ℝ) < P.asIdeal.absNorm := by exact_mod_cast spectrum_norm_gt_one P
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Complex.neg_re]
  apply (mul_le_of_le_one_left (by positivity) (artinParameter_norm_le_one χ P)).trans_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)

set_option maxHeartbeats 2000000 in
private theorem artin_multipliable {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : ArtinCharacter K L) {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun P : HeightOneSpectrum (𝓞 K) =>
      (1-artinParameter χ P * (P.asIdeal.absNorm : ℂ)^(-s))⁻¹ := by
  let z (P : HeightOneSpectrum (𝓞 K)) := artinParameter χ P * (P.asIdeal.absNorm : ℂ)^(-s)
  have hsum : Summable fun P => ‖z P‖ := by
    let i (P : HeightOneSpectrum (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
      ⟨P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr P.ne_bot⟩
    refine ((dedekind_ideal_rpow_summable K hs).comp_injective
      (show Function.Injective i from fun _ _ h => HeightOneSpectrum.ext (congrArg Subtype.val h))).of_nonneg_of_le
      (fun _ => norm_nonneg _) ?_
    intro P
    change ‖z P‖ ≤ (P.asIdeal.absNorm : ℝ)^(-s.re)
    rw [show ‖z P‖ = ‖artinParameter χ P‖ * ‖(P.asIdeal.absNorm : ℂ)^(-s)‖ from norm_mul _ _,
      ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by
        exact_mod_cast (spectrum_norm_gt_one P).pos), Complex.neg_re]
    exact mul_le_of_le_one_left (by positivity) (artinParameter_norm_le_one χ P)
  apply Multipliable.inv₀
  · simpa only [sub_eq_add_neg] using
      (multipliable_one_add_of_summable (f := fun P => -z P) (by simpa only [norm_neg] using hsum))
  · simp only [sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable
    · intro P
      rw [← sub_eq_add_neg, sub_ne_zero]
      intro h
      have hh := artin_term_norm_lt_one χ P hs
      change ‖z P‖ < 1 at hh
      change 1 = z P at h
      rw [← h, norm_one] at hh
      exact (lt_irrefl _ hh)
    · simpa only [norm_neg] using hsum

universe u

private theorem finite_tsum_prod_aux {ι : Type u} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) :
    (Summable fun e : ι → ℕ => ‖∏ i, (z i)^(e i)‖) ∧
    (∑' e : ι → ℕ, ∏ i, (z i)^(e i)) = ∏ i, (1-z i)⁻¹ := by
  classical
  revert z hz
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ (z : ι → ℂ),
    (∀ i, ‖z i‖ < 1) → (Summable fun e : ι → ℕ => ‖∏ i, (z i)^(e i)‖) ∧
    (∑' e : ι → ℕ, ∏ i, (z i)^(e i)) = ∏ i, (1-z i)⁻¹) ?_ ?_ ?_ ι
  · intro α β _ e ih z hz
    letI : Fintype α := Fintype.ofEquiv β e.symm
    let E : (α → ℕ) ≃ (β → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
    have hi (v : α → ℕ) : (∏ i : β, (z i)^(E v i)) = ∏ i : α, (z (e i))^(v i) :=
      (Fintype.prod_equiv e _ _ fun i => by simp [E]).symm
    obtain ⟨h₁,h₂⟩ := ih (fun i => z (e i)) (fun i => hz (e i))
    constructor
    · rw [← E.summable_iff]
      exact h₁.congr fun v => congrArg norm (hi v).symm
    · rw [← E.tsum_eq, tsum_congr hi, h₂]
      exact Fintype.prod_equiv e _ _ fun _ => rfl
  · intro z hz
    have unique_fun {A : Type u} [IsEmpty A] (_ : A → ℂ) : Unique (A → ℕ) :=
      ⟨⟨fun _ => 0⟩, fun _ => funext isEmptyElim⟩
    letI := unique_fun z
    refine ⟨finite_type_summable _, ?_⟩
    rw [tsum_eq_single default]
    · simp
    · intro e he
      exact (he (Subsingleton.elim _ _)).elim
  · intro α _ ih z hz
    let E : (ℕ × (α → ℕ)) ≃ (Option α → ℕ) := (Equiv.piOptionEquivProd (β := fun _ : Option α => ℕ)).symm
    have hi (v : ℕ × (α → ℕ)) :
        (∏ i : Option α, (z i)^(E v i)) = z none ^ v.1 * ∏ i : α, (z (some i))^(v.2 i) := by
      rw [Fintype.prod_option]
      rfl
    obtain ⟨h₁,h₂⟩ := ih (fun i => z (some i)) (fun i => hz (some i))
    have hg := summable_norm_geometric_of_norm_lt_one (hz none)
    constructor
    · rw [← E.summable_iff]
      exact (summable_mul_of_summable_norm hg h₁).norm.congr fun v => congrArg norm (hi v).symm
    · rw [← E.tsum_eq, tsum_congr hi, Fintype.prod_option,
        ← tsum_mul_tsum_of_summable_norm hg h₁, tsum_geometric_of_norm_lt_one (hz none), h₂]
private theorem orderCoeff_rpow_summable {K : Type*} [Field K] [NumberField K] {f : ℕ}
    [Finite (ClassGroup (quadraticOrder K f))]
    (B : Basis (Fin 2) ℤ (𝓞 K)) (hf : 0 < f) {t : ℝ} (ht : 1 < t)
    (ψ : ClassGroup (quadraticOrder K f) →* ℂˣ) :
    Summable fun n : ℕ => ‖orderCoeff ψ n‖ * (n : ℝ)^(-t) := by
  classical
  let R := quadraticOrder K f
  let q (I : integralInvertibleIdeals R) := Nat.card (R ⧸ I.val)
  have hsum₀ := (Equiv.sigmaFiberEquiv q).summable_iff.mpr (order_ideal_rpow_summable B hf ht)
  have hsum := ((summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)).mp hsum₀).2
  apply hsum.of_nonneg_of_le (fun _ => by positivity)
  intro n
  change ‖(∑' I : {I // q I = n}, (ψ (integralIdealClass I.val) : ℂ))‖ * _ ≤
    ∑' I : {I // q I = n}, (q I.val : ℝ)^(-t)
  have he : (∑' I : {I // q I = n}, (q I.val : ℝ)^(-t)) =
      ∑' _ : {I // q I = n}, (n : ℝ)^(-t) := tsum_congr (fun I => by rw [I.property])
  rw [he]
  letI : Module.Finite ℤ R := Module.Finite.of_injective R.val.toLinearMap Subtype.val_injective
  letI : Finite {I // q I = n} := integralIdeal_count_finite n
  have h := norm_tsum_le_tsum_norm (f := fun I : {I // q I = n} =>
    (ψ (integralIdealClass I.val) : ℂ)) (finite_type_summable _)
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n : ℝ)^(-t))
  simpa only [complex_char_norm_one, ← tsum_mul_right, one_mul] using h'

private theorem orderCoeff_cpow_summable {K : Type*} [Field K] [NumberField K] {f : ℕ}
    [Finite (ClassGroup (quadraticOrder K f))]
    (B : Basis (Fin 2) ℤ (𝓞 K)) (hf : 0 < f)
    (ψ : ClassGroup (quadraticOrder K f) →* ℂˣ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => ‖orderCoeff ψ n * (n : ℂ)^(-s)‖ := by
  let R := quadraticOrder K f
  letI : Module.Finite ℤ R := Module.Finite.of_injective R.val.toLinearMap Subtype.val_injective
  apply (orderCoeff_rpow_summable B hf hs ψ).congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [orderCoeff_zero]
  · rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re]

private theorem orderCoeff_term {R : Type*} [CommRing R] [IsDomain R]
    [Ring.HasFiniteQuotients R] (ψ : ClassGroup R →* ℂˣ) (s : ℂ) (n : ℕ) :
    LSeries.term (orderCoeff ψ) s n = orderCoeff ψ n * (n : ℂ)^(-s) := by
  by_cases hn : n = 0
  · subst n
    simp [orderCoeff_zero]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

private theorem orderCoeff_hasProd {K : Type*} [Field K] [NumberField K] {f : ℕ}
    [Finite (ClassGroup (quadraticOrder K f))]
    (B : Basis (Fin 2) ℤ (𝓞 K)) (BR : Basis (Fin 2) ℤ (quadraticOrder K f)) (hf : 0 < f)
    (ψ : ClassGroup (quadraticOrder K f) →* ℂˣ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' n : ℕ, orderCoeff ψ (p.val^n)*((p.val : ℂ)^(-s))^n)
      (LSeries (orderCoeff ψ) s) := by
  let R := quadraticOrder K f
  letI : Module.Finite ℤ R := Module.Finite.of_injective R.val.toLinearMap Subtype.val_injective
  let g (n : ℕ) := orderCoeff ψ n * (n : ℂ)^(-s)
  have hg₁ : g 1 = 1 := by simp [g,orderCoeff_one]
  have hg₀ : g 0 = 0 := by simp [g,orderCoeff_zero]
  have hg {m n : ℕ} (h : m.Coprime n) : g (m*n) = g m*g n := by
    dsimp [g]
    rw [orderCoeff_mul ψ (ideal_card_nat_span BR) h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have h := EulerProduct.eulerProduct_hasProd hg₁ (fun {_ _} => hg)
    (orderCoeff_cpow_summable B hf ψ hs) hg₀
  rw [show LSeries (orderCoeff ψ) s = ∑' n, g n from tsum_congr (orderCoeff_term ψ s)]
  apply h.congr_fun
  intro p
  exact tsum_congr fun n => by dsimp [g]; rw [prime_cpow_power p.property.pos]

private theorem orderCoeff_power_summable {K : Type*} [Field K] [NumberField K] {f : ℕ}
    [Finite (ClassGroup (quadraticOrder K f))]
    (B : Basis (Fin 2) ℤ (𝓞 K)) (hf : 0 < f)
    (ψ : ClassGroup (quadraticOrder K f) →* ℂˣ) (p : Nat.Primes) {z : ℂ}
    (hz : ‖z‖ < (1 : ℝ) / p.val) :
    Summable fun n => ‖orderCoeff ψ (p.val^n) * z^n‖ := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hcont : ContinuousWithinAt (fun t : ℝ => (p.val : ℝ)^(-t)) (Set.Ioi 1) 1 :=
    (Real.continuousAt_const_rpow (ne_of_gt (by positivity : 0 < (p.val : ℝ)))).comp
      continuous_neg.continuousAt |>.continuousWithinAt
  have H : ∀ᶠ t in 𝓝[>] (1 : ℝ), ‖z‖ < (p.val : ℝ)^(-t) :=
    hcont.eventually (lt_mem_nhds (by simpa [Real.rpow_neg, one_div] using hz))
  have H' : ∀ᶠ t in 𝓝[>] (1 : ℝ), t ∈ Set.Ioi 1 := self_mem_nhdsWithin
  obtain ⟨t, htz, ht⟩ := (H.and H').exists
  refine ((orderCoeff_rpow_summable B hf ht ψ).comp_injective
    (Nat.pow_right_injective p.property.one_lt)).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  rw [norm_mul, norm_pow]
  change _ ≤ ‖orderCoeff ψ (p.val^n)‖ * ((↑(p.val^n) : ℝ)^(-t))
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity : 0 ≤ (p.val : ℝ)), mul_comm (n : ℝ),
    Real.rpow_mul (by positivity : 0 ≤ (p.val : ℝ)), Real.rpow_natCast]
  gcongr
open UniqueFactorizationMonoid in
private theorem spectrum_factorization_at {K : Type*} [Field K] [NumberField K]
    [DecidableEq (HeightOneSpectrum (𝓞 K))] (P Q : HeightOneSpectrum (𝓞 K)) :
    factorization Q.asIdeal P.asIdeal = if P = Q then 1 else 0 := by
  classical
  rw [factorization_eq_count, normalizedFactors_irreducible Q.irreducible, normalize_eq]
  by_cases h : P = Q
  · subst Q
    simp
  · have hh : P.asIdeal ≠ Q.asIdeal := fun h' => h (HeightOneSpectrum.ext h')
    have hh' : Q.asIdeal ≠ P.asIdeal := Ne.symm hh
    simp [h, hh, hh']

private abbrev SpectrumFiber (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  {P : HeightOneSpectrum (𝓞 K) // spectrumPrime P = p}

private noncomputable def spectrumFiberFintype (K : Type*) [Field K] [NumberField K]
    (p : Nat.Primes) : Fintype (SpectrumFiber K p) :=
  @Fintype.ofFinite _ (spectrum_finite_fiber p)

open UniqueFactorizationMonoid in
private theorem spectrum_prod_injective {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} [Fintype (SpectrumFiber K p)] :
    Function.Injective (fun e : SpectrumFiber K p → ℕ => ∏ P, P.val.asIdeal ^ e P) := by
  classical
  intro e e' h
  change (∏ P, P.val.asIdeal ^ e P) = (∏ P, P.val.asIdeal ^ e' P) at h
  have aux (e : SpectrumFiber K p → ℕ) (P : SpectrumFiber K p) :
      factorization (∏ Q, Q.val.asIdeal ^ e Q) P.val.asIdeal = e P := by
    have hfin (S : Finset (SpectrumFiber K p)) :
        factorization (∏ Q ∈ S, Q.val.asIdeal ^ e Q) P.val.asIdeal =
          ∑ Q ∈ S, factorization (Q.val.asIdeal ^ e Q) P.val.asIdeal := by
      induction S using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, factorization_one, Finsupp.zero_apply, Finset.sum_empty]
      | insert Q S hQ ih =>
        rw [Finset.prod_insert hQ, Finset.sum_insert hQ,
          factorization_mul (pow_ne_zero _ Q.val.ne_bot)
            (Finset.prod_ne_zero_iff.mpr fun V _ => pow_ne_zero _ V.val.ne_bot),
          Finsupp.add_apply, ih]
    rw [hfin]
    simp only [factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      spectrum_factorization_at]
    have hh (Q : SpectrumFiber K p) : Q.val = P.val ↔ Q = P := Subtype.ext_iff.symm
    simp only [eq_comm (a := P.val), hh, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  funext P
  rw [← aux e P, ← aux e' P, h]

private theorem spectrum_prod_surj {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} [Fintype (SpectrumFiber K p)] (I : Ideal (𝓞 K)) {n : ℕ}
    (hI : I ≠ ⊥) (h : I.absNorm = p.val^n) :
    ∃ e : SpectrumFiber K p → ℕ, (∏ P, P.val.asIdeal ^ e P) = I := by
  classical
  have hout (P : HeightOneSpectrum (𝓞 K)) (hp : spectrumPrime P ≠ p) :
      multiplicity P.asIdeal I = 0 := by
    apply multiplicity_eq_zero.mpr
    intro hd
    have hdiv : P.asIdeal.absNorm ∣ I.absNorm := map_dvd Ideal.absNorm hd
    rw [(spectrum_data P).2.2, h] at hdiv
    have h₁ : (spectrumPrime P).val ∣ (spectrumPrime P).val ^ spectrumDegree P :=
      dvd_pow_self _ (spectrum_data P).1.ne'
    have h₂ := (spectrumPrime P).property.dvd_of_dvd_pow (h₁.trans hdiv)
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (spectrumPrime P).property p.property).mp h₂))
  refine ⟨fun P => multiplicity P.val.asIdeal I, ?_⟩
  conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
  let emb : SpectrumFiber K p ↪ HeightOneSpectrum (𝓞 K) := ⟨Subtype.val, Subtype.val_injective⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := Finset.univ.map emb)]
  · rw [Finset.prod_map]
    rfl
  · intro P hP
    have hpp : spectrumPrime P = p := by
      by_contra hn
      exact hP (by simp [hout P hn])
    exact Finset.mem_map.mpr ⟨⟨P,hpp⟩, Finset.mem_univ _, rfl⟩

private theorem order_comap_mul_of_coprime {K : Type*} [Field K] [NumberField K]
    {f m n : ℕ} (I J : Ideal (𝓞 K)) (hm : (m : 𝓞 K) ∈ I) (hn : (n : 𝓞 K) ∈ J)
    (hmf : m.Coprime f) (hnf : n.Coprime f) :
    (I*J).comap (quadraticOrder K f).val.toRingHom =
      I.comap (quadraticOrder K f).val.toRingHom * J.comap (quadraticOrder K f).val.toRingHom := by
  let φ := (quadraticOrder K f).val.toRingHom
  have hmem : ((m*n : ℕ) : quadraticOrder K f) ∈ I.comap φ * J.comap φ := by
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_mul (show (m : quadraticOrder K f) ∈ I.comap φ from hm)
      (show (n : quadraticOrder K f) ∈ J.comap φ from hn)
  rw [← order_comap_map_of_coprime _ hmem (hmf.mul_left hnf), Ideal.map_mul,
    order_map_comap_of_coprime I hm hmf, order_map_comap_of_coprime J hn hnf]

private theorem order_comap_prod_of_coprime {K : Type*} [Field K] [NumberField K]
    {f : ℕ} {ι : Type*} (I : ι → Ideal (𝓞 K)) (S : Finset ι)
    (h : ∀ i ∈ S, (I i).absNorm.Coprime f) :
    (∏ i ∈ S, I i).comap (quadraticOrder K f).val.toRingHom =
      ∏ i ∈ S, (I i).comap (quadraticOrder K f).val.toRingHom := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, order_comap_mul_of_coprime _ _
      (Ideal.absNorm_mem _) (Ideal.absNorm_mem _) (h i (Finset.mem_insert_self _ _))]
    · rw [ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
    · rw [map_prod]
      exact Nat.coprime_prod_left_iff.mpr (fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem order_comap_pow_of_coprime {K : Type*} [Field K] [NumberField K]
    {f : ℕ} (I : Ideal (𝓞 K)) (h : I.absNorm.Coprime f) (n : ℕ) :
    Ideal.comap (quadraticOrder K f).val.toRingHom (I ^ n) =
      (I.comap (quadraticOrder K f).val.toRingHom)^n := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, pow_succ, order_comap_mul_of_coprime _ _
      (Ideal.absNorm_mem _) (Ideal.absNorm_mem _) (by rw [map_pow]; exact h.pow_left _) h, ih]

set_option maxHeartbeats 4000000 in
private theorem order_good_local {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    {f : ℕ} (Art : ClassGroup (quadraticOrder K f) ≃* (L ≃ₐ[K] L))
    (hArt : ∀ P : HeightOneSpectrum (𝓞 K), (f : 𝓞 K) ∉ P.asIdeal →
      ∃ U : (FractionalIdeal (quadraticOrder K f)⁰ (FractionRing (quadraticOrder K f)))ˣ,
        U.val = (P.asIdeal.under (quadraticOrder K f) :
          FractionalIdeal (quadraticOrder K f)⁰ (FractionRing (quadraticOrder K f))) ∧
        ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver P.asIdeal →
          Q.toAddSubgroup.inertia (L ≃ₐ[K] L) = ⊥ ∧
          IsArithFrobAt (𝓞 K) (Art (ClassGroup.mk (FractionRing (quadraticOrder K f)) U)) Q)
    {p : Nat.Primes} (hp : ¬ p.val ∣ f) (χ : ArtinCharacter K L)
    {s : ℂ} (hs : 1 < s.re) :
    letI := spectrumFiberFintype K p
    (∑' n : ℕ, orderCoeff (χ.comp Art.toMonoidHom) (p.val^n) * ((p.val : ℂ)^(-s))^n) =
      ∏ P : SpectrumFiber K p, (1-artinParameter χ P.val * (P.val.asIdeal.absNorm : ℂ)^(-s))⁻¹ := by
  classical
  let R := quadraticOrder K f
  let φ := R.val.toRingHom
  let T := SpectrumFiber K p
  letI : Fintype T := spectrumFiberFintype K p
  let ψ := χ.comp Art.toMonoidHom
  letI : Module.Finite ℤ R := Module.Finite.of_injective R.val.toLinearMap Subtype.val_injective
  have hcop : p.val.Coprime f := p.property.coprime_iff_not_dvd.mpr hp
  have hgood (P : T) : (f : 𝓞 K) ∉ P.val.asIdeal := by
    rw [← spectrum_prime_dvd_iff, P.property]
    exact hp
  let J (P : T) : integralInvertibleIdeals R :=
    ⟨P.val.asIdeal.comap φ, by
      obtain ⟨U,he,_⟩ := hArt P.val (hgood P)
      change IsUnit ((P.val.asIdeal.under R : Ideal R) : FractionalIdeal R⁰ (FractionRing R))
      rw [← he]
      exact U.isUnit⟩
  have hJ (P : T) : (ψ (integralIdealClass (J P)) : ℂ) = artinParameter χ P.val := by
    obtain ⟨U,he,hfrob⟩ := hArt P.val (hgood P)
    have heq : integralIdealUnits (J P) = U :=
      Units.ext ((IsUnit.unit_spec (J P).property).trans he.symm)
    rw [artinParameter_good χ Art P.val U hfrob]
    change (χ (Art (ClassGroup.mk (FractionRing R) (integralIdealUnits (J P)))) : ℂ) = _
    rw [heq]
  have hPN (P : T) : P.val.asIdeal.absNorm = p.val^spectrumDegree P.val := by
    simpa only [P.property] using (spectrum_data P.val).2.2
  let I (e : T → ℕ) : Ideal (𝓞 K) := ∏ P, P.val.asIdeal ^ e P
  let U (e : T → ℕ) : integralInvertibleIdeals R := ∏ P, J P ^ e P
  let d (e : T → ℕ) := ∑ P, spectrumDegree P.val * e P
  have hI (e : T → ℕ) : (I e).absNorm = p.val ^ d e := by
    simp only [I, d, map_prod, map_pow, hPN, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  have hU (e : T → ℕ) : (U e).val = (I e).comap φ := by
    change (∏ P, J P ^ e P).val = (∏ P, P.val.asIdeal ^ e P).comap φ
    rw [order_comap_prod_of_coprime (fun P : T => P.val.asIdeal ^ e P) _ (by
      intro P _
      rw [map_pow, hPN]
      exact (hcop.pow_left _).pow_left _)]
    change (Submonoid.subtype _ (∏ P, J P ^ e P)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [map_pow, order_comap_pow_of_coprime _ (by rw [hPN]; exact hcop.pow_left _)]
    rfl
  have hmap (e : T → ℕ) : (U e).val.map φ = I e := by
    rw [hU]
    exact order_map_comap_of_coprime _ (Ideal.absNorm_mem _) (by rw [hI]; exact hcop.pow_left _)
  have hnorm (e : T → ℕ) : Nat.card (R ⧸ (U e).val) = p.val^d e := by
    rw [hU]
    exact (Nat.card_congr (order_quotient_equiv_of_coprime (I e)
      (Ideal.absNorm_mem _) (by rw [hI]; exact hcop.pow_left _)).toEquiv).trans (hI e)
  let Y (n : ℕ) := {V : integralInvertibleIdeals R // Nat.card (R ⧸ V.val) = p.val^n}
  let E : (T → ℕ) → Σ n, Y n := fun e => ⟨d e, ⟨U e, hnorm e⟩⟩
  have hinj : Function.Injective E := by
    intro e e' hh
    have heq := congrArg (fun v : Σ n, Y n => v.2.val.val.map φ) hh
    change (U e).val.map φ = (U e').val.map φ at heq
    exact spectrum_prod_injective ((hmap e).symm.trans (heq.trans (hmap e')))
  have hsurj : Function.Surjective E := by
    rintro ⟨n,V,hV⟩
    have hpn : (↑(p.val^n : ℕ) : R) ∈ V.val := by
      rw [← hV]
      exact cast_card_mem_ideal V.val (hV.trans_ne (pow_ne_zero _ p.property.ne_zero))
    let W := V.val.map φ
    have hpn' : (↑(p.val^n : ℕ) : 𝓞 K) ∈ W := by
      rw [← map_natCast φ]
      exact Ideal.mem_map_of_mem φ hpn
    have hW : W.comap φ = V.val := order_comap_map_of_coprime _ hpn (hcop.pow_left _)
    have hWn : W.absNorm = p.val^n := by
      have hq := Nat.card_congr (order_quotient_equiv_of_coprime W
        hpn' (hcop.pow_left n)).toEquiv
      change Nat.card (R ⧸ W.comap φ) = W.absNorm at hq
      rw [hW,hV] at hq
      exact hq.symm
    have hnz : W ≠ ⊥ := by
      intro he
      rw [he, Ideal.absNorm_bot] at hWn
      exact (pow_ne_zero n p.property.ne_zero) hWn.symm
    obtain ⟨e,he⟩ := spectrum_prod_surj W hnz hWn
    change I e = W at he
    have hd : d e = n :=
      Nat.pow_right_injective p.property.one_lt ((hI e).symm.trans ((congrArg Ideal.absNorm he).trans hWn))
    refine ⟨e, ?_⟩
    have huv : U e = V := Subtype.ext ((hU e).trans (by rw [he,hW]))
    have hsub (k : ℕ) (v : Y k) : v.val = V → HEq v (⟨V,hV⟩ : Y n) := by
      intro hv
      have hk : k = n := Nat.pow_right_injective p.property.one_lt (v.property.symm.trans (by rw [hv,hV]))
      subst k
      exact heq_of_eq (Subtype.ext hv)
    exact Sigma.ext hd (hsub _ _ huv)
  let Q := Equiv.ofBijective E ⟨hinj,hsurj⟩
  let z (P : T) := artinParameter χ P.val * (P.val.asIdeal.absNorm : ℂ)^(-s)
  let w (v : Σ n, Y n) := (ψ (integralIdealClass v.2.val) : ℂ) * ((p.val : ℂ)^(-s))^v.1
  have hw (e : T → ℕ) : w (Q e) = ∏ P, (z P) ^ e P := by
    change (ψ (integralIdealClass (U e)) : ℂ) * ((p.val : ℂ)^(-s))^(d e) = _
    have ha : (ψ (integralIdealClass (U e)) : ℂ) = ∏ P, artinParameter χ P.val ^ e P := by
      let w : integralInvertibleIdeals R →* ℂ :=
        (Units.coeHom ℂ).comp (ψ.comp integralIdealClass)
      change w (U e) = _
      rw [show U e = ∏ P, J P ^ e P from rfl, map_prod]
      exact Finset.prod_congr rfl fun P _ => by rw [map_pow]; exact congrArg (fun x : ℂ => x ^ e P) (hJ P)
    rw [ha]
    simp only [d, z, hPN, prime_cpow_power p.property.pos, mul_pow, ← pow_mul,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  obtain ⟨hzsum,hzprod⟩ := finite_tsum_prod_aux z (fun P => artin_term_norm_lt_one χ P.val hs)
  have hws : Summable w := by
    rw [← Q.summable_iff]
    exact (hzsum.congr (fun e => congrArg norm (hw e).symm)).of_norm
  calc
    _ = ∑' n, ∑' v : Y n, w ⟨n,v⟩ := by
      apply tsum_congr
      intro n
      change ((∑' v : Y n, (ψ (integralIdealClass v.val) : ℂ)) *
        ((p.val : ℂ)^(-s))^n) = ∑' v : Y n, (ψ (integralIdealClass v.val) : ℂ) * ((p.val : ℂ)^(-s))^n
      exact tsum_mul_right.symm
    _ = ∑' v, w v := hws.tsum_sigma.symm
    _ = ∑' e : T → ℕ, ∏ P, (z P)^e P := (Q.tsum_eq w).symm.trans (tsum_congr hw)
    _ = _ := hzprod
private noncomputable def localDenom {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : ArtinCharacter K L) (p : Nat.Primes) : Polynomial ℂ :=
  letI := spectrumFiberFintype K p
  ∏ P : SpectrumFiber K p, (1 - Polynomial.C (artinParameter χ P.val) *
    Polynomial.X ^ spectrumDegree P.val)

private theorem localDenom_coeff_zero {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : ArtinCharacter K L) (p : Nat.Primes) : (localDenom χ p).coeff 0 = 1 := by
  letI := spectrumFiberFintype K p
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold localDenom
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_one fun P _ => by simp [(spectrum_data P.val).1.ne']

private theorem localDenom_eval {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : ArtinCharacter K L) (p : Nat.Primes) (s : ℂ) :
    letI := spectrumFiberFintype K p
    (localDenom χ p).eval ((p.val : ℂ)^(-s)) =
      ∏ P : SpectrumFiber K p, (1 - artinParameter χ P.val * (P.val.asIdeal.absNorm : ℂ)^(-s)) := by
  letI := spectrumFiberFintype K p
  unfold localDenom
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl (fun P _ => ?_)
  have hp := (spectrum_data P.val).2.2
  rw [P.property] at hp
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, hp, prime_cpow_power p.property.pos]

private noncomputable def localConvolution (a : ℕ → ℂ) (P : Polynomial ℂ) (n : ℕ) : ℂ :=
  ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal n, a xy.1 * P.coeff xy.2

private theorem localConvolution_zero (a : ℕ → ℂ) (P : Polynomial ℂ) :
    localConvolution a P 0 = a 0 * P.coeff 0 := by
  simp [localConvolution]

private theorem localConvolution_mul_pow (a : ℕ → ℂ) (P : Polynomial ℂ) (z : ℂ) (n : ℕ) :
    localConvolution a P n * z^n =
      ∑ xy ∈ Finset.HasAntidiagonal.antidiagonal n, (a xy.1 * z^xy.1) * (P.coeff xy.2 * z^xy.2) := by
  rw [localConvolution, Finset.sum_mul]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, pow_add]
  ring

private theorem poly_coeff_summable (P : Polynomial ℂ) (z : ℂ) :
    Summable fun n => ‖P.coeff n * z^n‖ := by
  refine summable_of_hasFiniteSupport (P.support.finite_toSet.subset ?_)
  intro n hn
  exact Polynomial.mem_support_iff.mpr (fun h => hn (by simp [h]))

private theorem poly_coeff_tsum (P : Polynomial ℂ) (z : ℂ) :
    (∑' n, P.coeff n * z^n) = P.eval z := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum, tsum_eq_sum (s := P.support)]
  intro n hn
  rw [Polynomial.notMem_support_iff.mp hn, zero_mul]

private theorem localConvolution_summable (a : ℕ → ℂ) (P : Polynomial ℂ) (z : ℂ)
    (h : Summable fun n => ‖a n * z^n‖) :
    Summable fun n => ‖localConvolution a P n * z^n‖ :=
  (summable_norm_sum_mul_antidiagonal_of_summable_norm h (poly_coeff_summable P z)).congr
    (fun n => congrArg norm (localConvolution_mul_pow a P z n).symm)

private theorem localConvolution_tsum (a : ℕ → ℂ) (P : Polynomial ℂ) (z : ℂ)
    (h : Summable fun n => ‖a n * z^n‖) :
    (∑' n, localConvolution a P n * z^n) = (∑' n, a n * z^n) * P.eval z := by
  rw [tsum_congr (localConvolution_mul_pow a P z),
    ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h (poly_coeff_summable P z),
    poly_coeff_tsum]

private noncomputable def corrCoeff {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] {f : ℕ}
    (χ : ArtinCharacter K L) (ψ : ClassGroup (quadraticOrder K f) →* ℂˣ)
    (p n : ℕ) : ℂ :=
  if hp : p.Prime then localConvolution (fun m => orderCoeff ψ (p^m)) (localDenom χ ⟨p,hp⟩) n
  else 0

private noncomputable def corrFactor {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] {f : ℕ}
    (χ : ArtinCharacter K L) (ψ : ClassGroup (quadraticOrder K f) →* ℂˣ) (s : ℂ) : ℂ :=
  ∏ p ∈ f.primeFactors, ∑' n, corrCoeff χ ψ p n * ((p : ℂ)^(-s))^n

private theorem corrFactor_finite {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] {f : ℕ}
    [Finite (ClassGroup (quadraticOrder K f))]
    (B : Basis (Fin 2) ℤ (𝓞 K)) (hf : 0 < f)
    (χ : ArtinCharacter K L) (ψ : ClassGroup (quadraticOrder K f) →* ℂˣ) (C : ℂ) :
    IsFiniteEulerProduct (fun s => C * corrFactor χ ψ s) := by
  refine ⟨C,f.primeFactors,corrCoeff χ ψ,?_,?_,fun _ _ => rfl⟩
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    refine ⟨hp',?_⟩
    simp [corrCoeff, hp', localConvolution_zero, orderCoeff_one]
    exact localDenom_coeff_zero χ ⟨p,hp'⟩
  · intro p hp z hz
    have hp' := Nat.prime_of_mem_primeFactors hp
    simp only [corrCoeff, dif_pos hp']
    exact localConvolution_summable _ _ _ (orderCoeff_power_summable B hf ψ ⟨p,hp'⟩ hz)

private theorem prime_cpow_norm_lt {p : Nat.Primes} {s : ℂ} (hs : 1 < s.re) :
    ‖(p.val : ℂ)^(-s)‖ < (1 : ℝ) / p.val := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    Complex.neg_re, show (1 : ℝ) / p.val = (p.val : ℝ) ^ (- (1 : ℝ)) by
      rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]]
  exact Real.rpow_lt_rpow_of_exponent_lt hp (by linarith)

private theorem artin_grouped_hasProd {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : ArtinCharacter K L) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ((localDenom χ p).eval ((p.val : ℂ)^(-s)))⁻¹)
      (artinL χ s) := by
  let F (P : HeightOneSpectrum (𝓞 K)) := (1 - artinParameter χ P * (P.asIdeal.absNorm : ℂ)^(-s))⁻¹
  let e := Equiv.sigmaFiberEquiv (spectrumPrime (K := K))
  have h : HasProd (fun v : Σ p, SpectrumFiber K p => F (e v)) (artinL χ s) :=
    e.hasProd_iff.mpr (artin_multipliable χ hs).hasProd
  apply h.sigma (g := fun p => ((localDenom χ p).eval ((p.val : ℂ)^(-s)))⁻¹)
  intro p
  letI := spectrumFiberFintype K p
  rw [localDenom_eval, ← Finset.prod_inv_distrib]
  exact hasProd_fintype _

private theorem localDenom_eval_ne_zero {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : ArtinCharacter K L) (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    (localDenom χ p).eval ((p.val : ℂ)^(-s)) ≠ 0 := by
  rw [localDenom_eval]
  refine Finset.prod_ne_zero_iff.mpr (fun P _ => sub_ne_zero.mpr ?_)
  intro he
  have h := artin_term_norm_lt_one χ P.val hs
  rw [← he, norm_one] at h
  exact (lt_irrefl _ h)

set_option maxHeartbeats 2000000 in
private theorem orderCoeff_eq_corr_mul_artin {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] {f : ℕ}
    [Finite (ClassGroup (quadraticOrder K f))]
    (B : Basis (Fin 2) ℤ (𝓞 K)) (BR : Basis (Fin 2) ℤ (quadraticOrder K f)) (hf : 0 < f)
    (χ : ArtinCharacter K L) (ψ : ClassGroup (quadraticOrder K f) →* ℂˣ)
    {s : ℂ} (hs : 1 < s.re)
    (hgood : ∀ p : Nat.Primes, ¬ p.val ∣ f →
      (∑' n, orderCoeff ψ (p.val^n) * ((p.val : ℂ)^(-s))^n) =
        ((localDenom χ p).eval ((p.val : ℂ)^(-s)))⁻¹) :
    LSeries (orderCoeff ψ) s = corrFactor χ ψ s * artinL χ s := by
  classical
  let Bp : Finset Nat.Primes := f.primeFactors.subtype Nat.Prime
  let Z (p : ℕ) := (p : ℂ)^(-s)
  let C (p : ℕ) := ∑' n, corrCoeff χ ψ p n * (Z p)^n
  let D (p : Nat.Primes) := (localDenom χ p).eval (Z p.val)
  let δ (p : Nat.Primes) := if p ∈ Bp then C p.val else 1
  have hB (p : Nat.Primes) : p ∈ Bp ↔ p.val ∣ f := by
    change p ∈ f.primeFactors.subtype Nat.Prime ↔ p.val ∣ f
    exact Finset.mem_subtype.trans (Nat.mem_primeFactors_of_ne_zero hf.ne' |>.trans (and_iff_right p.property))
  have hC : HasProd δ (corrFactor χ ψ s) := by
    have he : (∏ p ∈ Bp, δ p) = corrFactor χ ψ s := by
      calc
        _ = ∏ p ∈ Bp, C p.val := Finset.prod_congr rfl (fun p hp => if_pos hp)
        _ = _ := Finset.prod_subtype_of_mem C (fun n hn => Nat.prime_of_mem_primeFactors hn)
    rw [← he]
    exact hasProd_prod_of_ne_finset_one (fun p hp => if_neg hp)
  have hm := hC.mul (artin_grouped_hasProd χ hs)
  apply (orderCoeff_hasProd B BR hf ψ hs).unique
  refine hm.congr_fun fun p => ?_
  by_cases hp : p ∈ Bp
  · change _ = δ p * (D p)⁻¹
    rw [show δ p = C p.val from if_pos hp]
    unfold C corrCoeff
    simp only [dif_pos p.property]
    rw [localConvolution_tsum _ _ _ (orderCoeff_power_summable B hf ψ p (prime_cpow_norm_lt hs)),
      show (localDenom χ (⟨p.val,p.property⟩ : Nat.Primes)).eval (Z p.val) = D p from rfl,
      mul_assoc, mul_inv_cancel₀ (localDenom_eval_ne_zero χ p hs), mul_one]
  · change _ = δ p * (D p)⁻¹
    rw [show δ p = 1 from if_neg hp, one_mul]
    exact hgood p (fun h => hp ((hB p).mpr h))
private theorem orderCoeff_class_char {R G : Type*} [CommRing R] [IsDomain R]
    [Ring.HasFiniteQuotients R] [CommGroup G] [Finite G] [DecidableEq G]
    [Fintype (G →* ℂˣ)] (Art : ClassGroup R ≃* G) (g : ClassGroup R) (n : ℕ) :
    classCount g n = ∑ χ : G →* ℂˣ,
      ((χ (Art g) : ℂ)⁻¹ / (Nat.card G : ℂ)) * orderCoeff (χ.comp Art.toMonoidHom) n := by
  classical
  let T := {I : integralInvertibleIdeals R // Nat.card (R ⧸ I.val) = n}
  letI : Finite T := integralIdeal_count_finite n
  letI := Fintype.ofFinite T
  let Y := {I : T // integralIdealClass I.val = g}
  let Z := {J : Ideal R // Nat.card (R ⧸ J) = n ∧
    ∃ U : (FractionalIdeal R⁰ (FractionRing R))ˣ,
      U.val = J ∧ ClassGroup.mk (FractionRing R) U = g}
  have heq (I : integralInvertibleIdeals R) (U : (FractionalIdeal R⁰ (FractionRing R))ˣ)
      (h : U.val = I.val) : integralIdealUnits I = U := by
    apply Units.ext
    exact (IsUnit.unit_spec I.property).trans h.symm
  let e : Y ≃ Z :=
    { toFun := fun I => ⟨I.val.val.val, I.val.property, integralIdealUnits I.val.val,
        IsUnit.unit_spec I.val.val.property,I.property⟩
      invFun := fun J =>
        let I : integralInvertibleIdeals R :=
          ⟨J.val, J.property.2.elim fun U hu => by
            change IsUnit (J.val : FractionalIdeal R⁰ (FractionRing R))
            rw [← hu.1]
            exact U.isUnit⟩
        ⟨⟨I,J.property.1⟩, J.property.2.elim fun U hu => by
          change ClassGroup.mk (FractionRing R) (integralIdealUnits I) = g
          rw [heq I U hu.1]
          exact hu.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (Nat.card Z : ℂ) = _
  rw [← Nat.card_congr e]
  simp only [orderCoeff, tsum_fintype, Finset.mul_sum, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [Finset.sum_comm]
  simp only [complex_char_indicator]
  rw [Nat.card_eq_fintype_card]
  calc
    _ = ((Finset.univ.filter (fun I : T => integralIdealClass I.val = g)).card : ℂ) := by
      congr 1
      exact Fintype.card_subtype _
    _ = _ := by
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      simp [Art.injective.eq_iff]

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_447533.main := by
  classical
  intro K L _ _ _ _ _ _ a b c f hg hp hK hf hD hArt
  obtain ⟨g, hcount⟩ := form_to_ideal_count (K := K) a b c f hg hp hK hf hD
  obtain ⟨Art, hArt⟩ := hArt
  obtain ⟨B,_⟩ := integral_basis_one K hK
  obtain ⟨BR,_⟩ := quadratic_order_basis a b c f hK (by omega) hD
  let R := quadraticOrder K f
  let G := L ≃ₐ[K] L
  letI : Module.Finite ℤ R := Module.Finite.of_injective R.val.toLinearMap Subtype.val_injective
  letI : Finite (ClassGroup R) := Finite.of_injective Art Art.injective
  letI : CommGroup G := { (inferInstance : Group G) with
    mul_comm := fun x y => by
      obtain ⟨a,rfl⟩ := Art.surjective x
      obtain ⟨b,rfl⟩ := Art.surjective y
      rw [← map_mul, ← map_mul, mul_comm a b] }
  letI : Finite (ArtinCharacter K L) := Nat.finite_of_card_ne_zero (by
    change Nat.card (G →* ℂˣ) ≠ 0
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
    exact Nat.card_pos.ne')
  letI : Fintype (ArtinCharacter K L) := Fintype.ofFinite _
  let ψ (χ : ArtinCharacter K L) : ClassGroup R →* ℂˣ := χ.comp Art.toMonoidHom
  let w (χ : ArtinCharacter K L) := (χ (Art g) : ℂ)⁻¹ / (Nat.card G : ℂ)
  refine ⟨Finset.univ, fun χ s => (2*w χ) * corrFactor χ (ψ χ) s, ?_, ?_⟩
  · exact fun χ _ => corrFactor_finite B (by omega) χ (ψ χ) _
  intro s hs
  have hep := epstein_eq_class_series g hp (form_leading_pos hp) (form_discr_neg hp) ?_ hs
  · rw [hep]
    have hcoeff : classCount g = ∑ χ : ArtinCharacter K L, w χ • orderCoeff (ψ χ) := by
      funext n
      rw [Finset.sum_apply]
      exact orderCoeff_class_char Art g n
    have hsumm (χ : ArtinCharacter K L) : LSeriesSummable (w χ • orderCoeff (ψ χ)) s := by
      apply LSeriesSummable.smul
      apply (orderCoeff_cpow_summable B (by omega) (ψ χ) hs).of_norm.congr
      exact fun n => (orderCoeff_term (ψ χ) s n).symm
    rw [hcoeff, LSeries_sum (fun χ _ => hsumm χ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [LSeries_smul, orderCoeff_eq_corr_mul_artin B BR (by omega) χ (ψ χ) hs]
    · ring
    · intro p hp'
      rw [localDenom_eval, ← Finset.prod_inv_distrib]
      exact order_good_local Art hArt hp' χ hs
  · intro n hn
    obtain ⟨hfinite, _, h⟩ := hcount n hn
    refine ⟨hfinite, ?_⟩
    change (_ : ℂ) = 2 * (↑(Nat.card {J : Ideal R // _}) : ℂ)
    exact_mod_cast h
