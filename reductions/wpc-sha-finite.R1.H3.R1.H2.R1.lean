import OMAReductions.R_wpc_sha_finite_R1_H3_R1

namespace OMA.R_wpc_sha_finite_R1_H3_R1_H2_R1

open Classical OMA.S_wpc_sha_finite OMA.R_wpc_sha_finite_R1 OMA.R_wpc_sha_finite_R1_H3_R1

private lemma exists_p_divisible_tower {A : Type*} [AddCommGroup A] {p : ℕ}
    (hfin : {x : A | p • x = 0}.Finite) {y : A}
    (hdiv : ∀ j : ℕ, ∃ z : A, p ^ j • z = y) :
    ∃ s : ℕ → A, s 0 = y ∧ ∀ k : ℕ, p • s (k + 1) = s k := by
  have fiber_finite : ∀ x : A, {w : A | p • w = x}.Finite := by
    intro x
    by_cases h : ∃ b : A, p • b = x
    · obtain ⟨b, hb⟩ := h
      have hsub : {w : A | p • w = x} ⊆ (fun z : A => z + b) '' {z : A | p • z = 0} := by
        intro w hw
        refine ⟨w - b, ?_, sub_add_cancel w b⟩
        change p • (w - b) = 0
        rw [nsmul_sub, hb]
        exact sub_eq_zero.mpr hw
      exact (hfin.image _).subset hsub
    · have hempty : {w : A | p • w = x} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
        exact fun hw => h ⟨w, hw⟩
      rw [hempty]
      exact Set.finite_empty
  let InfDiv (x : A) : Prop := ∀ m : ℕ, ∃ z : A, p ^ m • z = x
  have step : ∀ x : A, InfDiv x → ∃ w : A, p • w = x ∧ InfDiv w := by
    intro x hx
    by_contra hno
    push Not at hno
    have hFfin : {w : A | p • w = x}.Finite := fiber_finite x
    let F : Finset A := hFfin.toFinset
    have hfail : ∀ w ∈ F, ∃ m : ℕ, ∀ z : A, p ^ m • z ≠ w := by
      intro w hw
      have hpw : p • w = x := (hFfin.mem_toFinset).mp hw
      have hnot := hno w hpw
      simp only [InfDiv, not_forall, not_exists] at hnot
      exact hnot
    let bound (w : A) : ℕ := if h : w ∈ F then (hfail w h).choose else 0
    let M : ℕ := F.sup bound
    obtain ⟨z, hz⟩ := hx (M + 1)
    let w : A := p ^ M • z
    have hpw : p • w = x := by
      dsimp only [w]
      rw [← mul_smul, ← pow_succ']
      exact hz
    have hwF : w ∈ F := (hFfin.mem_toFinset).mpr hpw
    have hle : bound w ≤ M := Finset.le_sup (f := bound) hwF
    have hspec : ∀ u : A, p ^ (bound w) • u ≠ w := by
      simpa [bound, hwF] using (hfail w hwF).choose_spec
    apply hspec (p ^ (M - bound w) • z)
    dsimp only [w]
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hle]
  let seq : ℕ → {x : A // InfDiv x} :=
    Nat.rec ⟨y, hdiv⟩ (fun _ cur =>
      let h := step cur.1 cur.2
      ⟨h.choose, h.choose_spec.2⟩)
  refine ⟨fun k => (seq k).1, rfl, fun k => ?_⟩
  exact (step (seq k).1 (seq k).2).choose_spec.1

/-- Finiteness of the `p`-torsion subgroup of the Tate–Shafarevich group (finite Selmer descent). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Finite {x : TateShafarevichClasses E // ∃ c : LocalCocycles E,
      Quot.mk _ c = x ∧ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, p • c.val g = galoisAction E g P - P}

/-- Vanishing of the `p`-adic Tate module of the Tate–Shafarevich group in analytic rank `≥ 2`:
no nontrivial `p`-torsion class starts an infinite compatible `p`-divisible tower. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    ∀ p : ℕ, p.Prime →
      ¬ ∃ d : ℕ → LocalCocycles E,
        (∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, p • (d 0).val g = galoisAction E g P - P) ∧
        (¬ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, (d 0).val g = galoisAction E g P - P) ∧
        ∀ k : ℕ, ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, p • (d (k + 1)).val g = (d k).val g + (galoisAction E g P - P)

theorem main : H1 → H2 → OMA.R_wpc_sha_finite_R1_H3_R1.H2 := by
  intro hfin hTate E hE N hN f hf hL0 hL1 p hp c hpc hnc
  by_contra hno
  push Not at hno
  obtain ⟨A, instA, e, hkill, hlift⟩ := presentation_with_lifts E
  let T := {x : TateShafarevichClasses E // ∃ c' : LocalCocycles E,
    Quot.mk _ c' = x ∧ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
      ∀ g, p • c'.val g = galoisAction E g P - P}
  have : Finite T := hfin E p hp
  have hroots : {x : A | p • x = 0}.Finite := by
    let lift (x : T) : {x : A | p • x = 0} :=
      ⟨e x.val, by
        obtain ⟨c', hc', h'⟩ := x.property
        rw [← hc']
        exact (hkill p c').mpr h'⟩
    apply Set.finite_coe_iff.mp
    apply Finite.of_surjective lift
    intro v
    obtain ⟨c', hc'⟩ := Quot.exists_rep (e.symm v.val)
    have eq : e (Quot.mk _ c') = v.val := hc' ▸ e.apply_symm_apply v.val
    refine ⟨⟨Quot.mk _ c', c', rfl, (hkill p c').mp (eq ▸ v.property)⟩, Subtype.ext eq⟩
  have hdiv : ∀ j : ℕ, ∃ z : A, p ^ j • z = e (Quot.mk _ c) := by
    intro j
    obtain ⟨d, hd⟩ := hno j
    exact ⟨e (Quot.mk _ d), (hlift (p ^ j) d c).mpr hd⟩
  obtain ⟨s, hs0, hsstep⟩ := exists_p_divisible_tower hroots hdiv
  let d : ℕ → LocalCocycles E := fun k =>
    if k = 0 then c else (Quot.exists_rep (e.symm (s k))).choose
  have hd_eq : ∀ k : ℕ, e (Quot.mk _ (d k)) = s k := by
    intro k
    cases k with
    | zero =>
      simp only [d, ↓reduceIte, hs0]
    | succ k =>
      simp only [d, Nat.succ_ne_zero, ↓reduceIte]
      have hrep := (Quot.exists_rep (e.symm (s (k + 1)))).choose_spec
      rw [hrep]
      exact e.apply_symm_apply (s (k + 1))
  apply hTate E N f hf hL0 hL1 p hp
  refine ⟨d, ?_, ?_, ?_⟩
  · simpa [d] using hpc
  · simpa [d] using hnc
  · intro k
    apply (hlift p (d (k + 1)) (d k)).mp
    rw [hd_eq (k + 1), hd_eq k]
    exact hsstep k

end OMA.R_wpc_sha_finite_R1_H3_R1_H2_R1
