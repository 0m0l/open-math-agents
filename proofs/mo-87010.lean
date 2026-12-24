import OMAStatements.S_mo_87010

/-!
# Improving a correction made along the exceptional divisor
Source: https://mathoverflow.net/questions/87010
Credit: @asieke
-/

namespace BlowTest

open OMA.S_mo_87010

noncomputable section

variable {K P E B : Type*} [Field K] [CommRing P] [CommRing E] [CommRing B]
  [Algebra K P] [Algebra K E] [Algebra K B]

def ann (a : E) (n : ℕ) : Ideal E where
  carrier := {x | a^n * x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact (mul_add _ _ _).trans (by rw [show a^n*x = 0 from hx, show a^n*y = 0 from hy, add_zero])
  smul_mem' := by
    intro r x h
    change a^n * (r*x) = 0
    rw [mul_left_comm, show a^n*x = 0 from h, mul_zero]

theorem bound [IsNoetherianRing E] (a : E) :
    ∃ m : ℕ, ∀ x : E, ∀ n : ℕ, a^m ∣ x → a^n * x = 0 → x = 0 := by
  have mono : Monotone (ann a) := by
    rintro k l h x hx
    change a^l*x = 0
    rw [← pow_mul_pow_sub a h, mul_comm (a^k), mul_assoc, show a^k*x = 0 from hx, mul_zero]
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian E E) ⟨ann a, mono⟩
  refine ⟨m, fun x n hx hn => ?_⟩
  obtain ⟨y, rfl⟩ := hx
  have h : ann a m = ann a (n+m) := hm _ (by omega)
  change y ∈ ann a m
  rw [h]
  change a^(n+m)*y = 0
  rw [pow_add, mul_assoc]
  exact hn

theorem deepen (q : E →ₐ[K] B) (a : E)
    (sq : ∀ x y : E, q x = 0 → q y = 0 → x*y = 0) (s : E →ₐ[K] E)
    (hs : ∀ x, q (s x) = q x) (hd : ∀ x, q x = 0 → ∃ y, q y = 0 ∧ s x = a*y)
    (k : ℕ) : ∃ S : E →ₐ[K] E, (∀ x, q (S x) = q x) ∧
      ∀ x, q x = 0 → ∃ y, q y = 0 ∧ S x = a^k*y := by
  induction k with
  | zero =>
    exact ⟨AlgHom.id K E, fun _ => rfl, fun x hx => ⟨x, hx, by simp⟩⟩
  | succ k ih =>
    obtain ⟨g,hg,hdg⟩ := ih
    refine ⟨g.comp s, fun x => (hg _).trans (hs x), fun x hx => ?_⟩
    obtain ⟨y, hy, he⟩ := hd x hx
    obtain ⟨z, hz, h⟩ := hdg y hy
    have h' := sq (g a - a) (g y) (by simp [hg]) (by rw [hg, hy])
    rw [sub_mul, sub_eq_zero] at h'
    refine ⟨z, hz, ?_⟩
    rw [AlgHom.comp_apply, he, map_mul, h', h, pow_succ', mul_assoc]

theorem divide (q : E →ₐ[K] B) (a : E) (m : ℕ)
    (sq : ∀ x y : E, q x = 0 → q y = 0 → x*y = 0)
    (cancel : ∀ x : E, ∀ n : ℕ, a^m ∣ x → a^n * x = 0 → x = 0)
    (u v : P →ₐ[K] E) (D : P → E)
    (hD : ∀ x, q (D x) = 0) (deep : ∀ x, a^m ∣ D x)
    (eq : ∀ x, a * D x = u x - v x) (he : ∀ x, q (u x) = q (v x)) :
    ∃ g : P →ₐ[K] E, ∀ x, g x = u x - D x := by
  have ext (x y : E) (hx : a^m ∣ x) (hy : a^m ∣ y) (h : a*x = a*y) : x = y := by
    exact sub_eq_zero.mp (cancel (x-y) 1 (dvd_sub hx hy) (by rw [pow_one, mul_sub, h, sub_self]))
  have dz (x : P) (h : u x = v x) : D x = 0 :=
    ext _ 0 (deep _) (dvd_zero _) (by rw [eq, h, sub_self, mul_zero])
  have da (x y : P) : D (x+y) = D x + D y := by
    refine ext _ _ (deep _) (dvd_add (deep x) (deep y)) ?_
    rw [mul_add, eq, eq, eq, map_add, map_add]
    ring
  have dm (x y : P) : D (x*y) = D x * u y + v x * D y := by
    refine ext _ _ (deep _) (dvd_add (dvd_mul_of_dvd_left (deep x) _)
      (dvd_mul_of_dvd_right (deep y) _)) ?_
    rw [mul_add, ← mul_assoc a (D x), mul_left_comm a (v x), eq, eq, eq, map_mul, map_mul]
    ring
  refine ⟨{
    toFun := fun x => u x - D x
    map_one' := by rw [dz 1 (by simp), map_one, sub_zero]
    map_zero' := by rw [dz 0 (by simp), map_zero, sub_zero]
    map_add' := by intro x y; rw [da, map_add]; ring
    map_mul' := by
      intro x y
      rw [dm, map_mul]
      have h := sq (u x - v x - D x) (D y) (by simp only [map_sub, he, sub_self, hD]) (hD y)
      linear_combination h
    commutes' := by intro r; rw [dz _ (by simp), sub_zero, AlgHom.commutes]
  }, fun _ => rfl⟩

/-- Divide the error only after it has entered a high power of a.
On this submodule multiplication by a is injective. -/
theorem improve [IsNoetherianRing E] (q : E →ₐ[K] B) (a : E)
    (sq : ∀ x y : E, q x = 0 → q y = 0 → x*y = 0)
    (s : E →ₐ[K] E) (hs : ∀ x, q (s x) = q x)
    (hd : ∀ x, q x = 0 → ∃ y, q y = 0 ∧ s x = a*y)
    (φ ψ : P →ₐ[K] E) (agree : ∀ x, q (φ x) = q (ψ x))
    (torsion : ∀ x, q (φ x) = 0 → ∃ n : ℕ, a^n * (φ x - ψ x - a * φ x) = 0) :
    ∃ g : P →ₐ[K] E, (∀ x, q (g x) = q (φ x)) ∧ ∀ x, q (φ x) = 0 → g x = 0 := by
  obtain ⟨m, cancel⟩ := bound a
  obtain ⟨S, hS, ht⟩ := deepen q a sq s hs hd (m+1)
  let u := S.comp φ
  let v := S.comp ψ
  have hu (x : P) : q (u x) = q (φ x) := hS _
  have he (x : P) : q (u x) = q (v x) := by simp only [u,v,AlgHom.comp_apply,hS,agree]
  have hdiff (x : P) : ∃ d : E, q d = 0 ∧ a^m ∣ d ∧ a*d = u x - v x := by
    obtain ⟨y, hy, hy'⟩ := ht (φ x - ψ x) (by rw [map_sub, agree, sub_self])
    refine ⟨a^m * y, by simp [hy], dvd_mul_right _ _, ?_⟩
    rw [map_sub, pow_succ', mul_assoc] at hy'
    exact hy'.symm
  choose D hD deep eq using hdiff
  obtain ⟨g, hg⟩ := divide q a m sq cancel u v D hD deep eq he
  refine ⟨g, fun x => by rw [hg, map_sub, hD, sub_zero, hu], ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := torsion x hx
  have hux : q (u x) = 0 := (hu x).trans hx
  have hvx : q (v x) = 0 := (he x).symm.trans hux
  have hscale (b z : E) (hz : q z = 0) : S b * z = b * z := by
    exact sub_eq_zero.mp (by rw [← sub_mul]; exact sq _ _ (by simp [hS]) hz)
  have h : S (a^n) * (u x - v x - S a * u x) = 0 := by
    have h' := congrArg S hn
    simp only [map_mul, map_sub, map_zero] at h'
    exact h'
  rw [hscale _ _ hux, hscale _ _ (by simp [hux, hvx])] at h
  obtain ⟨y, _, hy⟩ := ht (φ x) hx
  have hdeep : a^m ∣ u x := ⟨a*y, by rw [← mul_assoc, ← pow_succ]; exact hy⟩
  rw [hg]
  apply cancel _ (n+1) (dvd_sub hdeep (deep _))
  rw [pow_succ, mul_assoc, mul_sub a, eq]
  linear_combination -h

theorem criterionAux [Algebra.FormallySmooth K P] (f : P →ₐ[K] B) (hf : Function.Surjective f)
    (I : Ideal P) (hI : I = RingHom.ker f.toRingHom)
    (r : P ⧸ I^2 →ₐ[K] B) (hr : ∀ x, r (Ideal.Quotient.mk (I^2) x) = f x) :
    Algebra.FormallySmooth K B ↔ ∃ g, r.comp g = AlgHom.id K B := by
  subst I
  have e : r = f.kerSquareLift := by
    apply AlgHom.ext
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hr z).trans (f.kerSquareLift_mk z).symm
  rw [e]
  exact Algebra.FormallySmooth.iff_split_surjection f hf

theorem chart (K : Type*) [Field K] [Algebra K P]
    [Algebra.FormallySmooth K P] [IsNoetherianRing P] (J : Ideal P)
    [Algebra.FinitePresentation K (P ⧸ J)] (f : P) (θ : P →ₐ[K] P)
    (he : ∀ x, x - θ x ∈ J)
    (ht : ∀ x ∈ J, ∃ n : ℕ, f^n * (x - θ x - f*x) ∈ J^2) :
    Algebra.Smooth K (P ⧸ J) ↔ Test K J f := by
  let π := Ideal.Quotient.mkₐ K J
  let φ := Ideal.Quotient.mkₐ K (J^2)
  let q : P ⧸ J^2 →ₐ[K] P ⧸ J := Ideal.Quotient.factorₐ K (Ideal.pow_le_self (by decide))
  have qφ (x : P) : q (φ x) = π x := rfl
  have mem (x : P) : π x = 0 ↔ x ∈ J := Ideal.Quotient.eq_zero_iff_mem
  have sq : ∀ x y, q x = 0 → q y = 0 → x*y = 0 := by
    intro x y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (J^2) x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (J^2) y
    intro hx hy
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_two]
    exact Ideal.mul_mem_mul ((mem x).mp hx) ((mem y).mp hy)
  have crit := criterionAux π (Ideal.Quotient.mkₐ_surjective K J) J
    (by ext z; exact (mem z).symm) q qφ
  constructor
  · intro h
    obtain ⟨g, hg⟩ := crit.mp h.formallySmooth
    exact ⟨g.comp q, fun x => AlgHom.congr_fun hg (q x), fun x hx =>
      ⟨0, map_zero _, by rw [AlgHom.comp_apply, hx, map_zero, mul_zero]⟩⟩
  · rintro ⟨s, hs, hd⟩
    have agree (x : P) : q (φ x) = q ((φ.comp θ) x) := by
      change π x = π (θ x)
      rw [← sub_eq_zero, ← map_sub, mem]
      exact he x
    have tor (x : P) (hx : q (φ x) = 0) : ∃ n : ℕ,
        (φ f)^n * (φ x - (φ.comp θ) x - φ f * φ x) = 0 := by
      obtain ⟨n,hn⟩ := ht x ((mem x).mp hx)
      refine ⟨n, ?_⟩
      rw [AlgHom.comp_apply, ← map_mul, ← map_sub, ← map_sub, ← map_pow, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
    obtain ⟨g,hg,hz⟩ := improve q (φ f) sq s hs hd φ (φ.comp θ) agree tor
    let G := Ideal.Quotient.liftₐ J g (fun x hx => hz x ((mem x).mpr hx))
    refine Algebra.Smooth.mk (crit.mpr ⟨G, ?_⟩) (by infer_instance)
    apply AlgHom.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hg y

open MvPolynomial

variable {A : Type*} [CommRing A] {n : ℕ} (a : Fin n → A) (i : Fin n)

def move : MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin n) A :=
  aeval fun j => X j - (C (a i) * X j - C (a j))

theorem fixed (b : A) : move a i (C b) = C b := aeval_C _ _

theorem shift (j : Fin n) :
    move a i (X j) = X j - (C (a i) * X j - C (a j)) := aeval_X _ _

theorem original (x : MvPolynomial (Fin n) A) : x - move a i x ∈ ratios a i := by
  induction x using MvPolynomial.induction_on with
  | C b => simp
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact (ratios a i).add_mem hx hy
  | mul_X x j hx =>
    have hj : C (a i)*X j - C (a j) ∈ ratios a i :=
      Ideal.subset_span (Set.mem_range_self j)
    rw [map_mul, shift]
    have h : x * X j - move a i x * (X j - (C (a i) * X j - C (a j))) =
        X j * (x - move a i x) + move a i x * (C (a i)*X j - C (a j)) := by ring
    rw [h]
    exact (ratios a i).add_mem ((ratios a i).mul_mem_left _ hx)
      ((ratios a i).mul_mem_left _ hj)

theorem residual (x : MvPolynomial (Fin n) A) (hx : x ∈ ratios a i) :
    x - move a i x - C (a i)*x ∈ (ratios a i)^2 := by
  change x ∈ Ideal.span (Set.range fun j => C (a i) * X j - C (a j)) at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    rw [map_sub, map_mul, fixed, shift, fixed]
    convert (ratios a i ^ 2).zero_mem using 1
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add, add_sub_add_comm, add_sub_add_comm]
    exact (ratios a i ^ 2).add_mem hx hy
  | smul r x hx ih =>
    change x ∈ ratios a i at hx
    rw [smul_eq_mul, map_mul]
    have e : r*x - move a i r * move a i x - C (a i) * (r*x) =
        r*(x - move a i x - C (a i)*x) + (r - move a i r) * move a i x := by ring
    rw [e]
    apply (ratios a i ^ 2).add_mem ((ratios a i ^ 2).mul_mem_left _ ih)
    have hm : move a i x ∈ ratios a i := by
      simpa using (ratios a i).sub_mem hx (original a i x)
    rw [pow_two]
    exact Ideal.mul_mem_mul (original a i r) hm

theorem includeRatios : ratios a i ≤ relations a i := by
  intro x hx
  exact ⟨0, by simpa using hx⟩

theorem saturated (x : MvPolynomial (Fin n) A) (hx : x ∈ relations a i) :
    ∃ m : ℕ, C (a i)^m * (x - move a i x - C (a i)*x) ∈ (relations a i)^2 := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, ?_⟩
  have h := residual a i _ hm
  rw [map_mul, map_pow, fixed] at h
  rw [mul_sub, mul_sub, mul_left_comm _ (C (a i)) x]
  exact (Ideal.pow_right_mono (includeRatios a i) 2) h

theorem atGenerator (K : Type*) [Field K] [Algebra K A] [Algebra.Smooth K A] :
    Algebra.Smooth K (MvPolynomial (Fin n) A ⧸ relations a i) ↔
    Test K (relations a i) (C (a i)) := by
  let _ : Algebra.FormallySmooth K (MvPolynomial (Fin n) A) :=
    Algebra.FormallySmooth.comp K A _
  let _ : Algebra.FiniteType K (MvPolynomial (Fin n) A) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A) inferInstance
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let _ : Algebra.FinitePresentation K (MvPolynomial (Fin n) A ⧸ relations a i) :=
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  exact chart K _ _ ((move a i).restrictScalars K)
    (fun x => includeRatios a i (original a i x)) (saturated a i)

end
end BlowTest

theorem OMA.solution : type_of% @OMA.S_mo_87010.main := by
  intro K _ A _ _ _ n a
  exact forall_congr' fun i => BlowTest.atGenerator a i K
