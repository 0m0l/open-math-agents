import OMAStatements.S_mo_349702

/-!
Proof for MathOverflow 349702: `PrimeSpectrum R` is connected iff `R` is nontrivial and
has no nontrivial idempotents, via `PrimeSpectrum.isIdempotentElemEquivClopens`.
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_349702.main := by
  intro R _
  let φ := PrimeSpectrum.isIdempotentElemEquivClopens (R := R)
  have hφ0 : φ ⟨0, IsIdempotentElem.zero⟩ = ⊥ := by
    ext p
    simp [φ, PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply]
  have hφ1 : φ ⟨1, IsIdempotentElem.one⟩ = ⊤ := by
    ext p
    simp [φ, PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply]
  constructor
  · intro hconn
    have hne : Nonempty (PrimeSpectrum R) := hconn.toNonempty
    have hnt : Nontrivial R := by
      obtain ⟨p⟩ := hne
      exact nontrivial_of_ne 0 1 fun h01 =>
        p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p (by rw [← h01]; exact p.asIdeal.zero_mem) isUnit_one)
    refine ⟨hnt, fun e he => ?_⟩
    have hcl : IsClopen (φ ⟨e, he⟩ : Set (PrimeSpectrum R)) := (φ ⟨e, he⟩).isClopen
    rcases isClopen_iff.mp hcl with hbot | htop
    · left
      have hsub : φ ⟨e, he⟩ = φ ⟨0, IsIdempotentElem.zero⟩ := by
        rw [hφ0]
        ext p
        simp [hbot]
      exact congrArg Subtype.val (φ.injective hsub)
    · right
      have hsub : φ ⟨e, he⟩ = φ ⟨1, IsIdempotentElem.one⟩ := by
        rw [hφ1]
        ext p
        simp [htop]
      exact congrArg Subtype.val (φ.injective hsub)
  · rintro ⟨hnt, hidem⟩
    have : Nontrivial R := hnt
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s hs => ?_⟩
    let c : TopologicalSpace.Clopens (PrimeSpectrum R) := ⟨s, hs⟩
    let x := φ.symm c
    rcases hidem x.1 x.2 with hx0 | hx1
    · left
      have hx : x = ⟨0, IsIdempotentElem.zero⟩ := Subtype.ext hx0
      have hc : c = ⊥ := by
        rw [← φ.apply_symm_apply c]
        change φ x = ⊥
        rw [hx, hφ0]
      exact congrArg (fun t : TopologicalSpace.Clopens (PrimeSpectrum R) => (t : Set (PrimeSpectrum R))) hc
    · right
      have hx : x = ⟨1, IsIdempotentElem.one⟩ := Subtype.ext hx1
      have hc : c = ⊤ := by
        rw [← φ.apply_symm_apply c]
        change φ x = ⊤
        rw [hx, hφ1]
      exact congrArg (fun t : TopologicalSpace.Clopens (PrimeSpectrum R) => (t : Set (PrimeSpectrum R))) hc
