import OMAStatements.S_mo_50236

/-!
The algebra has square-zero generators x and y of degrees zero and two.
The example module has basis vectors a_n and b_n of degrees -n and 1-n.
For positive n, d(a_n) = b_n. The two generators take a_n to b_(n+1)
and b_(n-1), respectively, with the latter action zero on a_0.

Starting at a_0, repeated applications of x and choices of primitives
reach arbitrarily low degrees. Applying y and choosing primitives on
the way back yields the nonzero cohomology class of b_0. The functors
below preserve the set of reachable classes under derived isomorphism.
-/

open OMA.S_mo_50236
open CategoryTheory

namespace OMA.P_mo_50236

noncomputable section

abbrev V (I : Type) := I →₀ ℚ

def e {I : Type} [DecidableEq I] (i : I) : V I := Finsupp.single i 1

def coord {I : Type} (i : I) : V I →ₗ[ℚ] ℚ := Finsupp.lapply i

def piece {I : Type} (degree : I → ℤ) (n : ℤ) : Submodule ℚ (V I) :=
  Finsupp.supported ℚ ℚ {i | degree i = n}

lemma mem_piece {I : Type} {degree : I → ℤ} {n : ℤ} {v : V I} :
    v ∈ piece degree n ↔ ∀ i, degree i ≠ n → v i = 0 :=
  Finsupp.mem_supported' ℚ v

lemma basis_mem {I : Type} [DecidableEq I] (degree : I → ℤ) (i : I) :
    e i ∈ piece degree (degree i) :=
  Finsupp.single_mem_supported ℚ 1 rfl

lemma pieces_internal {I : Type} [DecidableEq I] (degree : I → ℤ) :
    DirectSum.IsInternal (piece degree) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro v h₁ h₂
    ext i
    by_cases hi : degree i = n
    · have hle : (⨆ (j : ℤ) (_ : j ≠ n), piece degree j) ≤ LinearMap.ker (coord i) := by
        refine iSup_le fun j => iSup_le fun hj v hv => ?_
        exact mem_piece.mp hv i (fun hij => hj (hij.symm.trans hi))
      exact hle h₂
    · exact mem_piece.mp h₁ i hi
  · apply top_unique
    rw [← Finsupp.span_single_eq_top (R := ℚ)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, r, rfl⟩
    exact Submodule.mem_iSup_of_mem (degree i) (Finsupp.single_mem_supported ℚ r rfl)

lemma piece_eq_bot {I : Type} (degree : I → ℤ) (n : ℤ) (h : ∀ i, degree i ≠ n) :
    piece degree n = ⊥ := by
  apply bot_unique
  intro v hv
  rw [Submodule.mem_bot]
  ext i
  exact mem_piece.mp hv i (h i)

def onBasis {I J : Type} [DecidableEq I] (f : I → V J) : V I →ₗ[ℚ] V J :=
  (Finsupp.basisSingleOne : Module.Basis I ℚ (V I)).constr ℚ f

lemma onBasis_e {I J : Type} [DecidableEq I] (f : I → V J) (i : I) :
    onBasis f (e i) = f i :=
  Module.Basis.constr_basis (Finsupp.basisSingleOne : Module.Basis I ℚ (V I)) ℚ f i

lemma map_piece_of_basis {I J : Type} [DecidableEq I] (p : I → ℤ) (q : J → ℤ)
    (f : V I →ₗ[ℚ] V J) (k : ℤ) (h : ∀ i, f (e i) ∈ piece q (p i + k))
    {n : ℤ} {v : V I} (hv : v ∈ piece p n) : f v ∈ piece q (n + k) := by
  change v ∈ Finsupp.supported ℚ ℚ {i | p i = n} at hv
  rw [Finsupp.supported_eq_span_single] at hv
  change v ∈ (piece q (n + k)).comap f
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨i, hi, rfl⟩
  change p i = n at hi
  rw [← hi]
  exact h i

abbrev AI := Fin 3

def aDegree (i : AI) : ℤ := if i = 2 then 2 else 0

def ax : V AI := e 1

def ay : V AI := e 2

def timesA : V AI →ₗ[ℚ] V AI →ₗ[ℚ] V AI :=
  (coord 0).smulRight LinearMap.id +
    (coord 1).smulRight ((coord 0).smulRight ax) +
    (coord 2).smulRight ((coord 0).smulRight ay)

lemma timesA_apply (a b : V AI) :
    timesA a b = a 0 • b + (a 1 * b 0) • ax + (a 2 * b 0) • ay := by
  simp [timesA, coord, smul_smul, add_assoc]

lemma timesA_zero (a b : V AI) : timesA a b 0 = a 0 * b 0 := by
  simp [timesA_apply, ax, ay, e, Finsupp.single_apply]

lemma timesA_one (a b : V AI) : timesA a b 1 = a 0 * b 1 + a 1 * b 0 := by
  simp [timesA_apply, ax, ay, e, Finsupp.single_apply]

lemma timesA_two (a b : V AI) : timesA a b 2 = a 0 * b 2 + a 2 * b 0 := by
  simp [timesA_apply, ax, ay, e, Finsupp.single_apply]

lemma timesA_comm (a b : V AI) : timesA a b = timesA b a := by
  ext i
  fin_cases i
  · change timesA a b 0 = timesA b a 0
    rw [timesA_zero, timesA_zero, mul_comm]
  · change timesA a b 1 = timesA b a 1
    simp only [timesA_one]
    ring
  · change timesA a b 2 = timesA b a 2
    simp only [timesA_two]
    ring

lemma timesA_assoc (a b c : V AI) : timesA (timesA a b) c = timesA a (timesA b c) := by
  ext i
  fin_cases i
  · change timesA (timesA a b) c 0 = timesA a (timesA b c) 0
    simp only [timesA_zero, mul_assoc]
  · change timesA (timesA a b) c 1 = timesA a (timesA b c) 1
    simp only [timesA_zero, timesA_one]
    ring
  · change timesA (timesA a b) c 2 = timesA a (timesA b c) 2
    simp only [timesA_zero, timesA_two]
    ring

lemma timesA_unit (b : V AI) : timesA (e 0) b = b := by
  simp [timesA_apply, e, Finsupp.single_apply]

lemma timesA_mem {p q : ℤ} {a b : V AI} (ha : a ∈ piece aDegree p)
    (hb : b ∈ piece aDegree q) : timesA a b ∈ piece aDegree (p + q) := by
  apply mem_piece.mpr
  intro i hi
  have van {j k : AI} (h : aDegree i = aDegree j + aDegree k) : a j * b k = 0 := by
    by_cases hj : aDegree j = p
    · have hk : aDegree k ≠ q := fun hk => hi (by rw [h, hj, hk])
      rw [mem_piece.mp hb k hk, mul_zero]
    · rw [mem_piece.mp ha j hj, zero_mul]
  fin_cases i
  · exact (timesA_zero a b).trans (van (by decide))
  · change timesA a b 1 = 0
    rw [timesA_one, van (j := 0) (k := 1) (by decide),
      van (j := 1) (k := 0) (by decide), add_zero]
  · change timesA a b 2 = 0
    rw [timesA_two, van (j := 0) (k := 2) (by decide),
      van (j := 2) (k := 0) (by decide), add_zero]

abbrev algebra : DGAlgebra ℚ where
  toDGComplex :=
    { carrier := V AI
      addCommGroup := inferInstance
      module := inferInstance
      piece := piece aDegree
      isInternal := pieces_internal aDegree
      d := 0
      d_mem := fun n _ _ => (piece aDegree (n + 1)).zero_mem
      d_d := fun _ => rfl }
  one := e 0
  one_mem := basis_mem aDegree 0
  mul := timesA
  one_mul := timesA_unit
  mul_one := fun a => (timesA_comm a _).trans (timesA_unit a)
  mul_assoc := timesA_assoc
  mul_mem := fun _ _ _ _ => timesA_mem
  mul_comm := by
    intro p q a b ha hb
    by_cases hp : p = 0 ∨ p = 2
    · have hs : (p * q).negOnePow = 1 := by
        rcases hp with hp | hp
        · simp [hp]
        · apply Int.negOnePow_even
          exact ⟨q, by rw [hp]; ring⟩
      change timesA a b = (p * q).negOnePow • timesA b a
      rw [hs, one_smul, timesA_comm]
    · have hz : a = 0 := by
        ext i
        exact mem_piece.mp ha i (by
          unfold aDegree
          split <;> tauto)
      subst a
      simp
  d_mul := by
    intro p a b ha
    change (0 : V AI) = timesA 0 b + p.negOnePow • timesA a 0
    simp

abbrev MI := Bool × ℕ

def mDegree (i : MI) : ℤ := (if i.1 then 1 else 0) - (i.2 : ℤ)

def aa (i : ℕ) : V MI := e (false, i)
def bb (i : ℕ) : V MI := e (true, i)

def fromA (f : ℕ → V MI) : V MI →ₗ[ℚ] V MI :=
  onBasis fun i => if i.1 then 0 else f i.2

def dBasis (i : ℕ) : V MI := if i = 0 then 0 else bb i
def xBasis (i : ℕ) : V MI := bb (i + 1)
def yBasis (i : ℕ) : V MI := if i = 0 then 0 else bb (i - 1)

def D : V MI →ₗ[ℚ] V MI := fromA dBasis
def X : V MI →ₗ[ℚ] V MI := fromA xBasis
def Y : V MI →ₗ[ℚ] V MI := fromA yBasis

lemma fromA_aa (f : ℕ → V MI) (i : ℕ) : fromA f (aa i) = f i := by
  simp [fromA, aa, onBasis_e]

lemma fromA_bb (f : ℕ → V MI) (i : ℕ) : fromA f (bb i) = 0 := by
  simp [fromA, bb, onBasis_e]

lemma fromA_comp (f g : ℕ → V MI) (h : ∀ i, fromA f (g i) = 0) :
    (fromA f).comp (fromA g) = 0 := by
  apply (Finsupp.basisSingleOne : Module.Basis MI ℚ (V MI)).ext
  rintro ⟨b, n⟩
  change fromA f (fromA g (e (b, n))) = 0
  cases b
  · change fromA f (fromA g (aa n)) = 0
    rw [fromA_aa]
    exact h n
  · change fromA f (fromA g (bb n)) = 0
    simp [fromA_bb]

lemma D_D (v : V MI) : D (D v) = 0 := by
  have h : D.comp D = 0 := fromA_comp dBasis dBasis (fun i => by
    simp [dBasis, fromA_bb, apply_ite])
  exact LinearMap.congr_fun h v

lemma D_X (v : V MI) : D (X v) = 0 := by
  have h : D.comp X = 0 := fromA_comp dBasis xBasis (fun i => by
    simp [xBasis, fromA_bb, apply_ite])
  exact LinearMap.congr_fun h v

lemma X_D (v : V MI) : X (D v) = 0 := by
  have h : X.comp D = 0 := fromA_comp xBasis dBasis (fun i => by
    simp [dBasis, fromA_bb, apply_ite])
  exact LinearMap.congr_fun h v

lemma D_Y (v : V MI) : D (Y v) = 0 := by
  have h : D.comp Y = 0 := fromA_comp dBasis yBasis (fun i => by
    simp [yBasis, fromA_bb, apply_ite])
  exact LinearMap.congr_fun h v

lemma Y_D (v : V MI) : Y (D v) = 0 := by
  have h : Y.comp D = 0 := fromA_comp yBasis dBasis (fun i => by
    simp [dBasis, fromA_bb, apply_ite])
  exact LinearMap.congr_fun h v

lemma X_X (v : V MI) : X (X v) = 0 := by
  have h : X.comp X = 0 := fromA_comp xBasis xBasis (fun i => by
    simp [xBasis, fromA_bb, apply_ite])
  exact LinearMap.congr_fun h v

lemma Y_X (v : V MI) : Y (X v) = 0 := by
  have h : Y.comp X = 0 := fromA_comp yBasis xBasis (fun i => by
    simp [xBasis, fromA_bb, apply_ite])
  exact LinearMap.congr_fun h v

lemma X_Y (v : V MI) : X (Y v) = 0 := by
  have h : X.comp Y = 0 := fromA_comp xBasis yBasis (fun i => by
    simp [yBasis, fromA_bb, apply_ite])
  exact LinearMap.congr_fun h v

lemma Y_Y (v : V MI) : Y (Y v) = 0 := by
  have h : Y.comp Y = 0 := fromA_comp yBasis yBasis (fun i => by
    simp [yBasis, fromA_bb, apply_ite])
  exact LinearMap.congr_fun h v

lemma d_grade (n : ℤ) {v : V MI} (hv : v ∈ piece mDegree n) :
    D v ∈ piece mDegree (n + 1) := by
  apply map_piece_of_basis mDegree mDegree D 1 _ hv
  rintro ⟨b, i⟩
  cases b
  · rw [← aa, D, fromA_aa, dBasis]
    split
    · exact Submodule.zero_mem _
    · convert basis_mem mDegree (true, i) using 2 <;> simp [mDegree, bb] <;> omega
  · rw [← bb, D, fromA_bb]
    exact Submodule.zero_mem _

lemma x_grade (n : ℤ) {v : V MI} (hv : v ∈ piece mDegree n) :
    X v ∈ piece mDegree n := by
  rw [← add_zero n]
  apply map_piece_of_basis mDegree mDegree X 0 _ hv
  rintro ⟨b, i⟩
  cases b
  · rw [← aa, X, fromA_aa, xBasis]
    convert basis_mem mDegree (true, i + 1) using 2 <;> simp [mDegree, bb] <;> omega
  · rw [← bb, X, fromA_bb]
    exact Submodule.zero_mem _

lemma y_grade (n : ℤ) {v : V MI} (hv : v ∈ piece mDegree n) :
    Y v ∈ piece mDegree (n + 2) := by
  apply map_piece_of_basis mDegree mDegree Y 2 _ hv
  rintro ⟨b, i⟩
  cases b
  · rw [← aa, Y, fromA_aa, yBasis]
    split
    · exact Submodule.zero_mem _
    · convert basis_mem mDegree (true, i - 1) using 2 <;> simp [mDegree, bb] <;> omega
  · rw [← bb, Y, fromA_bb]
    exact Submodule.zero_mem _

def rho : V AI →ₗ[ℚ] V MI →ₗ[ℚ] V MI :=
  (coord 0).smulRight LinearMap.id +
    (coord 1).smulRight X + (coord 2).smulRight Y

lemma rho_apply (a : V AI) (v : V MI) :
    rho a v = a 0 • v + a 1 • X v + a 2 • Y v := by
  simp [rho, coord]

lemma rho_assoc (a b : V AI) (v : V MI) : rho b (rho a v) = rho (timesA a b) v := by
  simp only [rho_apply, timesA_zero, timesA_one, timesA_two, map_add, map_smul,
    X_X, Y_X, X_Y, Y_Y, smul_zero, add_zero, zero_add, add_smul, smul_add, smul_smul]
  abel

lemma rho_mem (p q : ℤ) {v : V MI} {a : V AI}
    (hv : v ∈ piece mDegree p) (ha : a ∈ piece aDegree q) :
    rho a v ∈ piece mDegree (p + q) := by
  rw [rho_apply]
  apply Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h : q = 0
    · simpa [h] using (piece mDegree p).smul_mem (a 0) hv
    · rw [mem_piece.mp ha 0 (by simpa [aDegree] using Ne.symm h), zero_smul]
      exact Submodule.zero_mem _
  · by_cases h : q = 0
    · simpa [h] using (piece mDegree p).smul_mem (a 1) (x_grade p hv)
    · rw [mem_piece.mp ha 1 (by simpa [aDegree] using Ne.symm h), zero_smul]
      exact Submodule.zero_mem _
  · by_cases h : q = 2
    · simpa [h] using (piece mDegree (p + 2)).smul_mem (a 2) (y_grade p hv)
    · rw [mem_piece.mp ha 2 (by simpa [aDegree] using Ne.symm h), zero_smul]
      exact Submodule.zero_mem _

abbrev exampleModule : RightDGModule algebra where
  toDGComplex :=
    { carrier := V MI
      addCommGroup := inferInstance
      module := inferInstance
      piece := piece mDegree
      isInternal := pieces_internal mDegree
      d := D
      d_mem := fun n _ => d_grade n
      d_d := D_D }
  act := LinearMap.flip rho
  act_one := by
    intro v
    change rho (e 0) v = v
    simp [rho_apply, e, Finsupp.single_apply]
  act_assoc := fun v a b => rho_assoc a b v
  act_mem := fun p q _ _ => rho_mem p q
  d_act := by
    intro p v a hv
    change D (rho a v) = rho a (D v) + p.negOnePow • rho 0 v
    simp only [rho_apply, map_add, map_smul, D_X, X_D, D_Y, Y_D,
      smul_zero, add_zero, Finsupp.zero_apply, zero_smul]

lemma algebra_bounded : algebra.toDGComplex.Bounded := by
  refine ⟨0, 2, fun n hn => piece_eq_bot aDegree n ?_⟩
  intro i
  unfold aDegree
  split <;> omega

lemma example_bounded_above : exampleModule.toDGComplex.BoundedAbove := by
  refine ⟨1, fun n hn => piece_eq_bot mDegree n ?_⟩
  rintro ⟨b, i⟩
  cases b <;> simp [mDegree] <;> omega

def H : V MI →ₗ[ℚ] V MI :=
  onBasis fun i => if i.1 && i.2 != 0 then aa i.2 else 0

lemma h_grade (n : ℤ) {v : V MI} (hv : v ∈ piece mDegree n) :
    H v ∈ piece mDegree (n - 1) := by
  change H v ∈ piece mDegree (n + (-1))
  apply map_piece_of_basis mDegree mDegree H (-1) _ hv
  rintro ⟨b, i⟩
  rw [H, onBasis_e]
  split
  · rename_i hi
    cases b
    · simp at hi
    · convert basis_mem mDegree (false, i) using 2 <;> simp [mDegree, aa] <;> omega
  · exact Submodule.zero_mem _

lemma H_aa (i : ℕ) : H (aa i) = 0 := by
  simp [H, aa, onBasis_e]

lemma H_bb (i : ℕ) : H (bb i) = if i = 0 then 0 else aa i := by
  by_cases hi : i = 0 <;> simp [H, bb, onBasis_e, hi]

lemma aa_a0 (i : ℕ) : aa i (false, 0) = if i = 0 then 1 else 0 := by
  simp [aa, e, Finsupp.single_apply]

lemma bb_b0 (i : ℕ) : bb i (true, 0) = if i = 0 then 1 else 0 := by
  simp [bb, e, Finsupp.single_apply]

lemma aa_b0 (i : ℕ) : aa i (true, 0) = 0 := by
  simp [aa, e, Finsupp.single_apply]

lemma bb_a0 (i : ℕ) : bb i (false, 0) = 0 := by
  simp [bb, e, Finsupp.single_apply]

lemma homotopy_identity (v : V MI) :
    D (H v) + H (D v) + v (false, 0) • aa 0 + v (true, 0) • bb 0 = v := by
  have he :
      D.comp H + H.comp D + (coord (false, 0)).smulRight (aa 0) +
        (coord (true, 0)).smulRight (bb 0) = LinearMap.id := by
    apply (Finsupp.basisSingleOne : Module.Basis MI ℚ (V MI)).ext
    rintro ⟨b, i⟩
    change D (H (e (b, i))) + H (D (e (b, i))) +
      (e (b, i)) (false, 0) • aa 0 + (e (b, i)) (true, 0) • bb 0 = e (b, i)
    cases b
    · change D (H (aa i)) + H (D (aa i)) + aa i (false, 0) • aa 0 +
        aa i (true, 0) • bb 0 = aa i
      rw [H_aa, map_zero]
      have hd : D (aa i) = if i = 0 then 0 else bb i := fromA_aa _ _
      rw [hd]
      by_cases hi : i = 0 <;> simp [hi, H_bb, aa_a0, aa_b0]
    · change D (H (bb i)) + H (D (bb i)) + bb i (false, 0) • aa 0 +
        bb i (true, 0) • bb 0 = bb i
      have hd : D (bb i) = 0 := fromA_bb _ _
      rw [hd, map_zero, H_bb]
      by_cases hi : i = 0 <;> simp [hi, D, dBasis, fromA_aa, bb_a0, bb_b0]
  exact LinearMap.congr_fun he v

lemma example_cohomology_trivial (n : ℤ) (hn : n < 0 ∨ 1 < n) :
    Subsingleton (Cohomology exampleModule.toDGComplex n) := by
  have hall (q : Cohomology exampleModule.toDGComplex n) : q = 0 := by
    obtain ⟨⟨v, hv, hd⟩, rfl⟩ := (coboundaries exampleModule.toDGComplex n).mkQ_surjective q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change v ∈ piece mDegree n at hv
    change D v = 0 at hd
    refine ⟨H v, h_grade n hv, ?_⟩
    change D (H v) = v
    have hh := homotopy_identity v
    rw [hd, map_zero, add_zero, mem_piece.mp hv (false, 0) (by simp [mDegree]; omega),
      mem_piece.mp hv (true, 0) (by simp [mDegree]; omega), zero_smul, add_zero,
      zero_smul, add_zero] at hh
    exact hh
  exact ⟨fun a b => (hall a).trans (hall b).symm⟩

lemma example_bounded_cohomology : exampleModule.toDGComplex.BoundedCohomology :=
  ⟨0, 1, example_cohomology_trivial⟩


end

end OMA.P_mo_50236

namespace OMA.P_mo_50236

noncomputable section

def step (b : Bool) : ℤ := if b then 2 else 0

def generator (b : Bool) : algebra.carrier := if b then ay else ax

lemma generator_mem (b : Bool) : generator b ∈ algebra.piece (step b) := by
  cases b
  · exact basis_mem aDegree 1
  · exact basis_mem aDegree 2

lemma generators_zero (b c : Bool) : algebra.mul (generator b) (generator c) = 0 := by
  change timesA (generator b) (generator c) = 0
  cases b <;> cases c <;>
    simp [generator, timesA_apply, ax, ay, e, Finsupp.single_apply]

def run (M : RightDGModule algebra) (b : Bool) : M.carrier →ₗ[ℚ] M.carrier :=
  M.act.flip (generator b)

lemma run_grade (M : RightDGModule algebra) (b : Bool) {i : ℤ} {v : M.carrier}
    (hv : v ∈ M.piece i) : run M b v ∈ M.piece (i + step b) :=
  M.act_mem i (step b) v (generator b) hv (generator_mem b)

lemma d_run (M : RightDGModule algebra) (b : Bool) {i : ℤ} {v : M.carrier}
    (hv : v ∈ M.piece i) : M.d (run M b v) = run M b (M.d v) := by
  have h := M.d_act i v (generator b) hv
  simpa [run, show algebra.d (generator b) = 0 from rfl] using h

lemma run_run (M : RightDGModule algebra) (b c : Bool) (v : M.carrier) :
    run M c (run M b v) = 0 := by
  change M.act (M.act v (generator b)) (generator c) = 0
  rw [M.act_assoc, generators_zero, map_zero]

def Boundary (M : RightDGModule algebra) (i : ℤ) (v : M.carrier) : Prop :=
  ∃ t ∈ M.piece (i - 1), M.d t = v

lemma boundary_zero (M : RightDGModule algebra) (i : ℤ) : Boundary M i 0 :=
  ⟨0, (M.piece _).zero_mem, map_zero _⟩

lemma boundary_add {M : RightDGModule algebra} {i : ℤ} {v w : M.carrier}
    (hv : Boundary M i v) (hw : Boundary M i w) : Boundary M i (v + w) := by
  obtain ⟨v', hv', rfl⟩ := hv
  obtain ⟨w', hw', rfl⟩ := hw
  exact ⟨v' + w', (M.piece _).add_mem hv' hw', map_add _ _ _⟩

lemma boundary_sub {M : RightDGModule algebra} {i : ℤ} {v w : M.carrier}
    (hv : Boundary M i v) (hw : Boundary M i w) : Boundary M i (v - w) := by
  obtain ⟨v', hv', rfl⟩ := hv
  obtain ⟨w', hw', rfl⟩ := hw
  exact ⟨v' - w', (M.piece _).sub_mem hv' hw', map_sub _ _ _⟩

lemma run_boundary {M : RightDGModule algebra} (b : Bool) {i : ℤ} {v : M.carrier}
    (hv : Boundary M i v) : Boundary M (i + step b) (run M b v) := by
  obtain ⟨t, ht, rfl⟩ := hv
  refine ⟨run M b t, ?_, d_run M b ht⟩
  convert run_grade M b ht using 2 <;> omega

def ExactAt (M : RightDGModule algebra) (i : ℤ) : Prop :=
  ∀ v ∈ M.piece i, M.d v = 0 → Boundary M i v

lemma exact_of_subsingleton (M : RightDGModule algebra) (i : ℤ)
    (h : Subsingleton (Cohomology M.toDGComplex i)) : ExactAt M i := by
  intro v hv hd
  have he : (Submodule.Quotient.mk ⟨v, hv, hd⟩ : Cohomology M.toDGComplex i) = 0 :=
    h.elim _ _
  exact (Submodule.Quotient.mk_eq_zero _).mp he

section Morphisms

variable {M N : RightDGModule algebra} (f : M ⟶ N)

abbrev lin := f.toLinearMap

lemma map_run (b : Bool) (v : M.carrier) :
    lin f (run M b v) = run N b (lin f v) :=
  f.map_act v (generator b)

lemma map_boundary {i : ℤ} {v : M.carrier} (h : Boundary M i v) :
    Boundary N i (lin f v) := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨lin f t, f.map_piece _ _ ht, (f.map_d t).symm⟩

lemma reflect_boundary (hf : quasiIsos algebra f) {i : ℤ} {v : M.carrier} (hv : v ∈ M.piece i)
    (hd : M.d v = 0) (h : Boundary N i (lin f v)) : Boundary M i v := by
  have he : (Submodule.Quotient.mk ⟨lin f v, f.map_piece _ _ hv,
      by rw [← f.map_d, hd, map_zero]⟩ : Cohomology N.toDGComplex i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr h
  let q := cohomologyMap (C := M.toDGComplex) (D := N.toDGComplex)
    (lin f) f.map_piece f.map_d i
  apply (Submodule.Quotient.mk_eq_zero (coboundaries M.toDGComplex i)
    (x := ⟨v, hv, hd⟩)).mp
  apply (hf i).1
  change q _ = q _
  rw [map_zero]
  exact he

lemma lift_cycle (hf : quasiIsos algebra f) {i : ℤ} {w : N.carrier} (hw : w ∈ N.piece i) (hd : N.d w = 0) :
    ∃ v ∈ M.piece i, M.d v = 0 ∧ Boundary N i (w - lin f v) := by
  obtain ⟨q, hq⟩ := (hf i).2 (Submodule.Quotient.mk ⟨w, hw, hd⟩)
  obtain ⟨⟨v, hv, hDv⟩, rfl⟩ := (coboundaries M.toDGComplex i).mkQ_surjective q
  have he : (Submodule.Quotient.mk ⟨lin f v, f.map_piece _ _ hv,
      by rw [← f.map_d, hDv, map_zero]⟩ : Cohomology N.toDGComplex i) =
        Submodule.Quotient.mk ⟨w, hw, hd⟩ := hq
  exact ⟨v, hv, hDv, (Submodule.Quotient.eq _).mp he.symm⟩

end Morphisms

/-- At each letter except the last, apply the operator and choose a primitive.
At the last letter, compare the output with the specified cycle. -/
def Trace (M : RightDGModule algebra) : List Bool → ℤ → M.carrier → ℤ → M.carrier → Prop
  | [], _, _, _, _ => False
  | [b], i, v, j, z => i + step b = j ∧ Boundary M j (run M b v - z)
  | b :: c :: w, i, v, j, z =>
      ∃ t ∈ M.piece (i + step b - 1), M.d t = run M b v ∧
        Trace M (c :: w) (i + step b - 1) t j z

def Ready (M : RightDGModule algebra) (v : M.carrier) : Prop :=
  ∀ b, M.d (run M b v) = 0

lemma ready_cycle {M : RightDGModule algebra} {i : ℤ} {v : M.carrier}
    (hv : v ∈ M.piece i) (hd : M.d v = 0) : Ready M v := by
  intro b
  rw [d_run M b hv, hd, map_zero]

lemma ready_next {M : RightDGModule algebra} {i : ℤ} {v t : M.carrier} {b : Bool}
    (ht : t ∈ M.piece i) (hd : M.d t = run M b v) : Ready M t := by
  intro c
  rw [d_run M c ht, hd, run_run]

lemma trace_forward {M N : RightDGModule algebra} (f : M ⟶ N)
    (w : List Bool) {i j : ℤ} {v z : M.carrier}
    (hw : Trace M w i v j z) : Trace N w i (lin f v) j (lin f z) := by
  induction w generalizing i v with
  | nil => exact hw
  | cons b w ih =>
    cases w with
    | nil =>
      refine ⟨hw.1, ?_⟩
      simpa only [map_sub, map_run] using map_boundary f hw.2
    | cons c w =>
      obtain ⟨t, ht, hd, htr⟩ := hw
      refine ⟨lin f t, f.map_piece _ _ ht, ?_, ih htr⟩
      rw [← f.map_d, hd, map_run]

def Match {M N : RightDGModule algebra} (f : M ⟶ N) (i : ℤ)
    (v : M.carrier) (y : N.carrier) : Prop :=
  ∃ t ∈ N.piece (i - 1), ∃ s : N.carrier,
    (∀ b, run N b s = 0) ∧ y - lin f v = s + N.d t

lemma trace_backward {M N : RightDGModule algebra} (f : M ⟶ N)
    (hf : quasiIsos algebra f) (w : List Bool) {i j : ℤ}
    {v z : M.carrier} {y z' : N.carrier}
    (hv : v ∈ M.piece i) (hr : Ready M v) (hm : Match f i v y)
    (hz : z ∈ M.piece j) (hdz : M.d z = 0) (hzz : Boundary N j (z' - lin f z))
    (hw : Trace N w i y j z') : Trace M w i v j z := by
  induction w generalizing i v y with
  | nil => exact hw
  | cons b w ih =>
    obtain ⟨offset, hoff, s, hs, hms⟩ := hm
    have hdifference : run N b y - lin f (run M b v) = N.d (run N b offset) := by
      rw [map_run, ← map_sub, hms, map_add, hs, zero_add, d_run N b hoff]
    have hoff' : run N b offset ∈ N.piece (i + step b - 1) := by
      convert run_grade N b hoff using 2 <;> omega
    cases w with
    | nil =>
      refine ⟨hw.1, ?_⟩
      apply reflect_boundary f hf
      · exact (M.piece j).sub_mem (hw.1 ▸ run_grade M b hv) hz
      · rw [map_sub, hr, hdz, sub_zero]
      · have hb := boundary_add (boundary_sub hw.2
          (show Boundary N j (run N b y - lin f (run M b v)) from
            ⟨_, hw.1 ▸ hoff', hdifference.symm⟩)) hzz
        rw [map_sub]
        convert hb using 1
        abel
    | cons c w =>
      obtain ⟨y', hy', hdy, htr⟩ := hw
      let a := run N b offset
      let k := i + step b - 1
      have hdiff : N.d (y' - a) = lin f (run M b v) := by
        change N.d (y' - run N b offset) = _
        rw [map_sub, hdy, ← hdifference]
        abel
      obtain ⟨t, ht, hdt⟩ := reflect_boundary f hf (run_grade M b hv) (hr b)
        ⟨y' - a, (N.piece k).sub_mem hy' hoff', hdiff⟩
      have hcycle : N.d (y' - a - lin f t) = 0 := by
        rw [map_sub, hdiff, ← f.map_d, hdt, sub_self]
      obtain ⟨z₀, hz₀, hDz, hrest⟩ := lift_cycle f hf
        ((N.piece k).sub_mem ((N.piece k).sub_mem hy' hoff') (f.map_piece k t ht)) hcycle
      have hnewmem := (M.piece k).add_mem ht hz₀
      have hnewd : M.d (t + z₀) = run M b v := by rw [map_add, hdt, hDz, add_zero]
      refine ⟨t + z₀, hnewmem, hnewd,
        ih hnewmem (ready_next hnewmem hnewd) ?_ htr⟩
      obtain ⟨offset', hoff'', hd'⟩ := hrest
      refine ⟨offset', hoff'', a, fun d => run_run N b d offset, ?_⟩
      rw [hd', map_add]
      abel

abbrev HType (i : ℤ) (M : RightDGModule algebra) := Cohomology M.toDGComplex i

def hMap (i : ℤ) {M N : RightDGModule algebra} (f : M ⟶ N) : HType i M →ₗ[ℚ] HType i N :=
  cohomologyMap (C := M.toDGComplex) (D := N.toDGComplex) (lin f) f.map_piece f.map_d i

def hFunctor (i : ℤ) : RightDGModule algebra ⥤ Type where
  obj := HType i
  map f := ↾(hMap i f)
  map_id M := by
    ext q
    obtain ⟨q, rfl⟩ := (coboundaries M.toDGComplex i).mkQ_surjective q
    rfl
  map_comp {M N P} f g := by
    ext q
    obtain ⟨q, rfl⟩ := (coboundaries M.toDGComplex i).mkQ_surjective q
    rfl

lemma hFunctor_inverts (i : ℤ) : (quasiIsos algebra).IsInvertedBy (hFunctor i) :=
  fun _ _ f hf => (isIso_iff_bijective _).mpr (hf i)

def derivedIso {F : RightDGModule algebra ⥤ Type}
    (hF : (quasiIsos algebra).IsInvertedBy F) {M N : RightDGModule algebra}
    (iso : (toDerived algebra).obj M ≅ (toDerived algebra).obj N) : F.obj M ≅ F.obj N := by
  let G := Localization.Construction.lift F hF
  have h : toDerived algebra ⋙ G = F := Localization.Construction.fac F hF
  exact (eqToIso (Functor.congr_obj h M)).symm ≪≫ G.mapIso iso ≪≫
    eqToIso (Functor.congr_obj h N)

def Reaches (M : RightDGModule algebra) (w : List Bool) (q : HType 1 M) : Prop :=
  ∃ v ∈ M.piece 0, M.d v = 0 ∧
    ∃ z : cocycles M.toDGComplex 1, Submodule.Quotient.mk z = q ∧ Trace M w 0 v 1 z.1

lemma reaches_map {M N : RightDGModule algebra} (f : M ⟶ N) {w : List Bool} {q : HType 1 M}
    (hq : Reaches M w q) : Reaches N w (hMap 1 f q) := by
  obtain ⟨v, hv, hd, z, rfl, h⟩ := hq
  refine ⟨lin f v, f.map_piece _ _ hv, ?_, cocyclesMap
    (C := M.toDGComplex) (D := N.toDGComplex) (lin f) f.map_piece f.map_d 1 z, rfl,
    trace_forward f w h⟩
  rw [← f.map_d, hd, map_zero]

lemma reaches_reflect {M N : RightDGModule algebra} (f : M ⟶ N)
    (hf : quasiIsos algebra f) {w : List Bool} {q : HType 1 M}
    (hq : Reaches N w (hMap 1 f q)) : Reaches M w q := by
  obtain ⟨z, rfl⟩ := (coboundaries M.toDGComplex 1).mkQ_surjective q
  obtain ⟨y, hy, hdy, z', hz', h⟩ := hq
  obtain ⟨v, hv, hdv, t, ht, hdt⟩ := lift_cycle f hf hy hdy
  have hz'₂ : (Submodule.Quotient.mk z' : HType 1 N) =
      Submodule.Quotient.mk (cocyclesMap (C := M.toDGComplex) (D := N.toDGComplex)
        (lin f) f.map_piece f.map_d 1 z) := hz'
  refine ⟨v, hv, hdv, z, rfl, trace_backward f hf w hv (ready_cycle hv hdv)
    ⟨t, ht, 0, fun b => map_zero _, by rw [zero_add, hdt]⟩ z.2.1 z.2.2 ?_ h⟩
  exact (Submodule.Quotient.eq _).mp hz'₂

def traceFunctor (w : List Bool) : RightDGModule algebra ⥤ Type where
  obj M := {q : HType 1 M // Reaches M w q}
  map f := ↾fun q => ⟨hMap 1 f q.1, reaches_map f q.2⟩
  map_id M := by
    ext q
    exact congrArg (fun f => f q.1) ((hFunctor 1).map_id M)
  map_comp f g := by
    ext q
    exact congrArg (fun f => f q.1) ((hFunctor 1).map_comp f g)

lemma traceFunctor_inverts (w : List Bool) :
    (quasiIsos algebra).IsInvertedBy (traceFunctor w) := by
  intro M N f hf
  apply (isIso_iff_bijective _).mpr
  constructor
  · intro p q h
    exact Subtype.ext ((hf 1).1 (congrArg Subtype.val h))
  · intro q
    obtain ⟨p, hp⟩ := (hf 1).2 q.1
    have hr : Reaches N w (hMap 1 f p) := hp.symm ▸ q.2
    exact ⟨⟨p, reaches_reflect f hf hr⟩, Subtype.ext hp⟩

end

end OMA.P_mo_50236

namespace OMA.P_mo_50236

noncomputable section

lemma run_false (v : exampleModule.carrier) : run exampleModule false v = X v := by
  change rho ax v = X v
  rw [rho_apply]
  simp [ax, e, Finsupp.single_apply]

lemma run_true (v : exampleModule.carrier) : run exampleModule true v = Y v := by
  change rho ay v = Y v
  rw [rho_apply]
  simp [ay, e, Finsupp.single_apply]

lemma aa_mem (n : ℕ) : aa n ∈ exampleModule.piece (-(n : ℤ)) := by
  change aa n ∈ piece mDegree (-(n : ℤ))
  simpa [mDegree, aa] using basis_mem mDegree (false, n)

lemma bb_mem (n : ℕ) : bb n ∈ exampleModule.piece (1 - (n : ℤ)) :=
  basis_mem mDegree (true, n)

lemma d_aa (n : ℕ) : exampleModule.d (aa n) = if n = 0 then 0 else bb n :=
  fromA_aa dBasis n

lemma d_bb (n : ℕ) : exampleModule.d (bb n) = 0 := fromA_bb dBasis n

lemma d_eval_zero (v : V MI) : D v (true, 0) = 0 := by
  have he : (coord (true, 0)).comp D = 0 := by
    apply (Finsupp.basisSingleOne : Module.Basis MI ℚ (V MI)).ext
    rintro ⟨b, i⟩
    change D (e (b, i)) (true, 0) = 0
    cases b
    · change D (aa i) (true, 0) = 0
      have he : D (aa i) = if i = 0 then 0 else bb i := fromA_aa dBasis i
      rw [he]
      by_cases hi : i = 0 <;> simp [hi, bb, e, Finsupp.single_apply]
    · change exampleModule.d (bb i) (true, 0) = 0
      rw [d_bb]
      rfl
  exact LinearMap.congr_fun he v

lemma bb_not_boundary : ¬ Boundary exampleModule 1 (bb 0) := by
  rintro ⟨v, hv, hd⟩
  have he : D v (true, 0) = bb 0 (true, 0) := congrArg (fun f : V MI => f (true, 0)) hd
  rw [d_eval_zero] at he
  simpa [bb, e] using he

lemma ascent (n : ℕ) :
    Trace exampleModule (List.replicate (n + 1) true) (-(n + 1 : ℕ) : ℤ) (aa (n + 1)) 1
      (bb 0) := by
  induction n with
  | zero =>
    refine ⟨by decide, ?_⟩
    rw [run_true, Y, fromA_aa, yBasis]
    change Boundary exampleModule 1 (bb 0 - bb 0)
    rw [sub_self]
    exact boundary_zero _ _
  | succ n ih =>
    have hj : (-(n + 1 + 1 : ℕ) : ℤ) + step true - 1 = (-(n + 1 : ℕ) : ℤ) := by
      simp [step]
      omega
    change ∃ t ∈ exampleModule.piece ((-(n + 1 + 1 : ℕ) : ℤ) + step true - 1),
      exampleModule.d t = run exampleModule true (aa (n + 1 + 1)) ∧
      Trace exampleModule (List.replicate (n + 1) true)
        ((-(n + 1 + 1 : ℕ) : ℤ) + step true - 1) t 1 (bb 0)
    rw [hj]
    refine ⟨aa (n + 1), aa_mem _, ?_, ih⟩
    rw [d_aa, run_true, Y, fromA_aa, yBasis]
    simp

lemma descent (l k : ℕ) (w : List Bool) (hw : w ≠ [])
    (h : Trace exampleModule w (-(k + l : ℕ) : ℤ) (aa (k + l)) 1 (bb 0)) :
    Trace exampleModule (List.replicate l false ++ w) (-(k : ℤ)) (aa k) 1 (bb 0) := by
  induction l generalizing k with
  | zero => simpa using h
  | succ l ih =>
    have hj : (-(k : ℤ)) + step false - 1 = (-(k + 1 : ℕ) : ℤ) := by
      simp [step]
      omega
    have hw' : List.replicate l false ++ w ≠ [] := by simp [hw]
    have hh : Trace exampleModule (List.replicate l false ++ w) (-(k + 1 : ℕ) : ℤ)
        (aa (k + 1)) 1 (bb 0) := ih (k + 1) (by
      rw [show k + 1 + l = k + (l + 1) by omega]
      exact h)
    rw [List.replicate_succ, List.cons_append]
    generalize hlist : List.replicate l false ++ w = rest at hh hw' ⊢
    cases rest with
    | nil => exact (hw' rfl).elim
    | cons b tail =>
      refine ⟨aa (k + 1), hj.symm ▸ aa_mem _, ?_, hj.symm ▸ hh⟩
      rw [d_aa, run_false, X, fromA_aa, xBasis]
      simp

def word (n : ℕ) : List Bool := List.replicate (n + 1) false ++ List.replicate (n + 1) true

lemma example_reaches (n : ℕ) :
    Reaches exampleModule (word n) (Submodule.Quotient.mk ⟨bb 0, bb_mem 0, d_bb 0⟩) := by
  refine ⟨aa 0, aa_mem 0, by rw [d_aa]; rfl, ⟨bb 0, bb_mem 0, d_bb 0⟩, rfl, ?_⟩
  exact descent (n + 1) 0 _ (by simp) (by simpa using ascent n)

lemma strip_descent {M : RightDGModule algebra} (n : ℕ) (w : List Bool) (hw : w ≠ [])
    {i j : ℤ} {v z : M.carrier} (h : Trace M (List.replicate n false ++ w) i v j z) :
    ∃ t : M.carrier, (n = 0 ∨ t ∈ M.piece (i - n)) ∧ Trace M w (i - n) t j z := by
  induction n generalizing i v with
  | zero => exact ⟨v, Or.inl rfl, by simpa using h⟩
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append] at h
    have hn : List.replicate n false ++ w ≠ [] := by simp [hw]
    generalize ht : List.replicate n false ++ w = tail at h hn
    cases tail with
    | nil => exact (hn rfl).elim
    | cons b w' =>
      obtain ⟨t, ht', hdt, htr⟩ := h
      have hh : Trace M (List.replicate n false ++ w) (i - 1) t j z := by
        simpa [ht, step] using htr
      obtain ⟨s, hs, htrace⟩ := ih hh
      have he : i - 1 - (n : ℤ) = i - (n + 1 : ℕ) := by omega
      rw [he] at hs htrace
      rcases hs with rfl | hs
      · exact ⟨t, Or.inr (by simpa [step] using ht'), by simpa using hh⟩
      · exact ⟨s, Or.inr hs, htrace⟩

def Quiet (M : RightDGModule algebra) (i : ℤ) (v : M.carrier) : Prop :=
  ∃ t ∈ M.piece (i - 1), ∃ s : M.carrier, (∀ b, run M b s = 0) ∧ v = s + M.d t

lemma quiet_zero (M : RightDGModule algebra) (i : ℤ) : Quiet M i 0 :=
  ⟨0, (M.piece _).zero_mem, 0, fun _ => map_zero _, by simp⟩

lemma quiet_ascent {M : RightDGModule algebra} (hex : ∀ i < 0, ExactAt M i) (n : ℕ)
    {v z : M.carrier} (hq : Quiet M (-(n + 1 : ℕ) : ℤ) v)
    (h : Trace M (List.replicate (n + 1) true) (-(n + 1 : ℕ) : ℤ) v 1 z) :
    Boundary M 1 z := by
  induction n generalizing v with
  | zero =>
    obtain ⟨t, ht, s, hs, rfl⟩ := hq
    have hr : Boundary M 1 (run M true (s + M.d t)) := by
      rw [map_add, hs, zero_add]
      exact run_boundary true (i := -1) ⟨t, ht, rfl⟩
    simpa using boundary_sub hr h.2
  | succ n ih =>
    obtain ⟨t, ht, s, hs, rfl⟩ := hq
    obtain ⟨y, hy, hdy, htr⟩ := h
    have he : (-(n + 1 + 1 : ℕ) : ℤ) + step true - 1 = (-(n + 1 : ℕ) : ℤ) := by
      simp [step]
      omega
    rw [he] at hy htr
    have ht' : run M true t ∈ M.piece (-(n + 1 : ℕ) : ℤ) := by
      convert run_grade M true ht using 2 <;> simp [step] <;> omega
    have hd : M.d (y - run M true t) = 0 := by
      rw [map_sub, hdy, map_add, hs, zero_add, d_run M true ht, sub_self]
    obtain ⟨u, hu, hdu⟩ := hex _ (by omega) _ ((M.piece _).sub_mem hy ht') hd
    exact ih ⟨u, hu, run M true t, fun b => run_run M true b t, by rw [hdu]; abel⟩ htr

lemma exact_negative {N : RightDGModule algebra}
    (iso : (toDerived algebra).obj exampleModule ≅ (toDerived algebra).obj N) :
    ∀ i < 0, ExactAt N i := by
  intro i hi
  let e := derivedIso (hFunctor_inverts i) iso
  have hM : Subsingleton (HType i exampleModule) :=
    example_cohomology_trivial i (Or.inl hi)
  apply exact_of_subsingleton
  exact ⟨fun x y => (Iso.toEquiv e).symm.injective (hM.elim _ _)⟩

lemma trace_zero {M : RightDGModule algebra} (w : List Bool) {i j : ℤ}
    {v z : M.carrier} (h : Trace M w i v j z) : Trace M w i 0 j 0 := by
  induction w generalizing i v with
  | nil => exact h
  | cons b w ih =>
    cases w with
    | nil =>
      exact ⟨h.1, by simp only [map_zero, sub_zero]; exact boundary_zero M j⟩
    | cons c w =>
      obtain ⟨t, ht, hd, htr⟩ := h
      exact ⟨0, (M.piece _).zero_mem, by simp, ih htr⟩

lemma zero_reaches (n : ℕ) : Reaches exampleModule (word n) 0 := by
  refine ⟨0, (exampleModule.piece _).zero_mem, map_zero _, 0, Submodule.Quotient.mk_zero _, ?_⟩
  exact trace_zero _ (descent (n + 1) 0 _ (by simp) (by simpa using ascent n))

lemma no_bounded_rep (N : RightDGModule algebra) (hbounded : N.toDGComplex.Bounded)
    (iso : (toDerived algebra).obj exampleModule ≅ (toDerived algebra).obj N) : False := by
  obtain ⟨lo, hi, hb⟩ := hbounded
  let n := (-lo).toNat
  have hn : (-(n + 1 : ℕ) : ℤ) < lo := by dsimp [n]; omega
  have hN (q : ((traceFunctor (word n)).obj N)) : q.1 = 0 := by
    obtain ⟨v, hv, hd, z, hz, htr⟩ := q.2
    obtain ⟨t, ht, hs⟩ :=
      strip_descent (n + 1) (List.replicate (n + 1) true) (by simp) (i := 0) (by simpa [word] using htr)
    have hzero : t = 0 := by
      rcases ht with hbad | ht
      · omega
      · rw [hb _ (Or.inl (by simpa using hn)), Submodule.mem_bot] at ht
        exact ht
    have htrace : Trace N (List.replicate (n + 1) true) (-(n + 1 : ℕ) : ℤ) 0 1 z.1 := by
      simpa [hzero] using hs
    have hz0 := quiet_ascent (exact_negative iso) n (quiet_zero N _) htrace
    exact hz.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hz0)
  let e := (Iso.toEquiv (derivedIso (traceFunctor_inverts (word n)) iso))
  let z : HType 1 exampleModule := Submodule.Quotient.mk ⟨bb 0, bb_mem 0, d_bb 0⟩
  let a : (traceFunctor (word n)).obj exampleModule := ⟨z, example_reaches n⟩
  let b : (traceFunctor (word n)).obj exampleModule := ⟨0, zero_reaches n⟩
  have hab : a = b := e.injective (Subtype.ext ((hN (e a)).trans (hN (e b)).symm))
  exact bb_not_boundary ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hab))

/-- The counterexample has regular base and a bounded free algebra and free module. -/
theorem bounded_free_counterexample :
    IsRegularLocalRing ℚ ∧ algebra.toDGComplex.Bounded ∧ Module.Free ℚ algebra.carrier ∧
      Module.Free ℚ exampleModule.carrier ∧ exampleModule.toDGComplex.BoundedAbove ∧
      exampleModule.toDGComplex.BoundedCohomology ∧
      ∀ N : RightDGModule algebra, N.toDGComplex.Bounded →
        ¬ Nonempty ((toDerived algebra).obj exampleModule ≅ (toDerived algebra).obj N) := by
  refine ⟨inferInstance, algebra_bounded, ?_, ?_, example_bounded_above,
    example_bounded_cohomology, fun N hN ⟨iso⟩ => no_bounded_rep N hN iso⟩
  · change Module.Free ℚ (V AI)
    infer_instance
  · change Module.Free ℚ (V MI)
    infer_instance

end

end OMA.P_mo_50236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50236.main) := by
  intro claims
  obtain ⟨N, hbounded, ⟨iso⟩, _⟩ :=
    claims ℚ OMA.P_mo_50236.algebra OMA.P_mo_50236.exampleModule
      OMA.P_mo_50236.example_bounded_above OMA.P_mo_50236.example_bounded_cohomology
  exact OMA.P_mo_50236.no_bounded_rep N hbounded iso
