import OMAStatements.S_mo_259963
import Mathlib

namespace OMA.P259963

open unitInterval

theorem circ_eq {a b : ℝ} (h : (a : AddCircle (1:ℝ)) = (b : AddCircle (1:ℝ))) :
    ∃ m : ℤ, b = a + m := by
  have h2 : ((b - a : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h2
  refine ⟨m, ?_⟩
  simp at hm
  linarith

theorem int_const (γ : C(I, ℝ)) (h : ∀ t, ∃ m : ℤ, γ t = γ 0 + m) : γ 1 = γ 0 := by
  obtain ⟨m, hm⟩ := h 1
  have half : ∀ t, γ t ≠ γ 0 + 1 / 2 := by
    intro t ht
    obtain ⟨m', hm'⟩ := h t
    have e : (m' : ℝ) = 1 / 2 := by linarith
    rcases le_or_gt m' 0 with h0 | h0
    · have : (m' : ℝ) ≤ 0 := by exact_mod_cast h0
      linarith
    · have : (1 : ℝ) ≤ m' := by exact_mod_cast h0
      linarith
  have halfm : ∀ t, γ t ≠ γ 0 - 1 / 2 := by
    intro t ht
    obtain ⟨m', hm'⟩ := h t
    have e : (m' : ℝ) = - (1 / 2) := by linarith
    rcases le_or_gt m' (-1) with h0 | h0
    · have : (m' : ℝ) ≤ -1 := by exact_mod_cast h0
      linarith
    · have : (0 : ℝ) ≤ m' := by exact_mod_cast (show (0:ℤ) ≤ m' by omega)
      linarith
  rcases lt_trichotomy m 0 with hlt | heq | hgt
  · exfalso
    have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 γ.continuous
      (show γ 0 - 1 / 2 ∈ Set.Icc (γ 1) (γ 0) by constructor <;> linarith)
    exact halfm t ht
  · rw [hm, heq]; simp
  · exfalso
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 γ.continuous
      (show γ 0 + 1 / 2 ∈ Set.Icc (γ 0) (γ 1) by constructor <;> linarith)
    exact half t ht

theorem finite_pi0_of_cw {K : Type} [TopologicalSpace K] [Topology.CWComplex (Set.univ : Set K)]
    (hF : Topology.CWComplex.Finite (Set.univ : Set K)) : Finite (ZerothHomotopy K) := by
  have hfin : Finite (Σ n, Topology.RelCWComplex.cell (Set.univ : Set K) n) :=
    Topology.RelCWComplex.finite_cells_of_finite (finite := hF)
  let φ : (Σ n, Topology.RelCWComplex.cell (Set.univ : Set K) n) → ZerothHomotopy K :=
    fun c => Quotient.mk _ (Topology.RelCWComplex.map c.1 c.2 0)
  refine Finite.of_surjective φ ?_
  intro z
  induction z using Quotient.inductionOn with
  | h x =>
    have hx : x ∈ ⋃ (n : ℕ) (j : Topology.RelCWComplex.cell (Set.univ : Set K) n),
        Topology.RelCWComplex.closedCell n j := by
      rw [Topology.CWComplex.union]; trivial
    simp only [Set.mem_iUnion] at hx
    obtain ⟨n, j, hj⟩ := hx
    refine ⟨⟨n, j⟩, ?_⟩
    have hpc : IsPathConnected (Topology.RelCWComplex.map n j '' Metric.closedBall 0 1) :=
      ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩).image'
        (Topology.RelCWComplex.continuousOn n j)
    have h0 : Topology.RelCWComplex.map n j 0 ∈
        Topology.RelCWComplex.map n j '' Metric.closedBall 0 1 :=
      ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    exact Quotient.sound ((hpc.joinedIn _ h0 _ hj).joined)

theorem fin_transfer_aux {A B : Σ T : Type, TopologicalSpace T}
    (h : Relation.EqvGen
      (fun (A B : Σ T : Type, TopologicalSpace T) =>
        letI := A.2; letI := B.2
        ∃ f : C(A.1, B.1), OMA.S_mo_259963.IsWeakHomotopyEquiv f) A B) :
    (@Finite (@ZerothHomotopy A.1 A.2)) ↔ (@Finite (@ZerothHomotopy B.1 B.2)) := by
  induction h with
  | rel X Y hxy =>
    let _ := X.2; let _ := Y.2
    obtain ⟨f, hf⟩ := hxy
    exact Equiv.finite_iff (Equiv.ofBijective _ hf.1)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem fin_transfer {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : OMA.S_mo_259963.WeaklyEquiv X Y) :
    Finite (ZerothHomotopy X) ↔ Finite (ZerothHomotopy Y) :=
  fin_transfer_aux h

theorem serre_coe : OMA.S_mo_259963.IsSerreFibration ((↑) : ℝ → AddCircle (1:ℝ)) := by
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1:ℝ)) := AddCircle.isCoveringMap_coe 1
  refine ⟨cov.continuous, fun k H f hH => ⟨cov.liftHomotopy H f hH,
    cov.liftHomotopy_lifts H f hH, cov.liftHomotopy_zero H f hH⟩⟩

end OMA.P259963

open unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_259963.main := by
  intro h
  obtain ⟨En, inst, q, g, Φ, hq, hcomm, hΦp, hweq, hfin⟩ :=
    h ℝ (AddCircle (1:ℝ)) (↑) OMA.P259963.serre_coe
  have hne : ∃ N, Nonempty (En N) := by
    obtain ⟨c, -⟩ := hweq.1.2 (Quotient.mk _ (0:ℝ))
    refine Quotient.inductionOn c (fun w => ?_)
    exact Quot.ind (β := fun _ => ∃ N, Nonempty (En N)) (fun a => ⟨a.1, ⟨a.2.1⟩⟩) w
  obtain ⟨N, ⟨x⟩⟩ := hne
  let F : C(En N, ℝ) := ⟨fun y => Φ (Quot.mk _ ⟨N, y, 0⟩),
    Φ.continuous.comp (continuous_quot_mk.comp
      (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)))⟩
  have hFp : ∀ y, ((F y : ℝ) : AddCircle (1:ℝ)) = q N y := fun y => hΦp N y 0
  have lift : ∀ (γ : C(I, AddCircle (1:ℝ))) (y : En N), γ 0 = q N y →
      ∃ Γ : C(I, En N), (∀ t, q N (Γ t) = γ t) ∧ Γ 0 = y := by
    intro γ y hγ
    obtain ⟨H', h1, h2⟩ := (hq N).2 0 (γ.comp ContinuousMap.fst) (ContinuousMap.const _ y)
      (fun z => by simp [hγ])
    refine ⟨H'.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I (fun i => i.elim0))),
      fun t => ?_, ?_⟩
    · have := congrFun h1 (t, fun i => i.elim0)
      simpa using this
    · simpa using h2 (fun i => i.elim0)
  have hy : ∀ k : ℤ, ∃ y : En N, q N y = 0 ∧ F y = k := by
    intro k
    set r := F x with hr
    let γ : C(I, AddCircle (1:ℝ)) := ⟨fun t => ((r + (t : ℝ) * (k - r) : ℝ) : AddCircle (1:ℝ)),
      continuous_quot_mk.comp (show Continuous (fun t : I => r + (t : ℝ) * (k - r)) by fun_prop)⟩
    obtain ⟨Γ, hΓ, hΓ0⟩ := lift γ x (by simp [γ, ← hFp, hr])
    refine ⟨Γ 1, ?_, ?_⟩
    · rw [hΓ]
      show ((r + ((1 : I) : ℝ) * (k - r) : ℝ) : AddCircle (1:ℝ)) = 0
      simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩
    · let δ : C(I, ℝ) := ⟨fun t => F (Γ t) - (t : ℝ) * (k - r), by fun_prop⟩
      have hδ : ∀ t, ∃ m : ℤ, δ t = δ 0 + m := by
        intro t
        have e := (hFp (Γ t)).trans (hΓ t)
        obtain ⟨m, hm⟩ := OMA.P259963.circ_eq e.symm
        refine ⟨m, ?_⟩
        simp only [δ, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul, sub_zero, hΓ0]
        linarith [hr]
      have := OMA.P259963.int_const δ hδ
      simp only [δ, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul, sub_zero, hΓ0,
        Set.Icc.coe_one, one_mul] at this
      linarith
  choose y hyq hyF using hy
  let Fib := {z : En N // q N z = 0}
  let φ : ℤ → ZerothHomotopy Fib := fun k => Quotient.mk _ ⟨y k, hyq k⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have hj : Joined (⟨y a, hyq a⟩ : Fib) ⟨y b, hyq b⟩ := Quotient.exact hab
    obtain ⟨δ⟩ := hj
    let ε : C(I, ℝ) := ⟨fun t => F (δ t).1, by fun_prop⟩
    have hε : ∀ t, ∃ m : ℤ, ε t = ε 0 + m := by
      intro t
      have e : ((ε 0 : ℝ) : AddCircle (1:ℝ)) = ((ε t : ℝ) : AddCircle (1:ℝ)) := by
        simp only [ε, ContinuousMap.coe_mk, hFp, (δ 0).2, (δ t).2]
      exact OMA.P259963.circ_eq e
    have := OMA.P259963.int_const ε hε
    simp only [ε, ContinuousMap.coe_mk, Path.source, Path.target, hyF] at this
    exact_mod_cast this.symm
  have : Infinite (ZerothHomotopy Fib) := Infinite.of_injective φ hinj
  obtain ⟨K, tK, cw, hK, hW⟩ := hfin N 0
  have : Finite (ZerothHomotopy Fib) :=
    (OMA.P259963.fin_transfer hW).2 (OMA.P259963.finite_pi0_of_cw hK)
  exact not_finite (ZerothHomotopy Fib)
