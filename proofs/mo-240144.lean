import OMAStatements.S_mo_240144

open OMA.S_mo_240144 Polynomial

/-- Projecting the disk to a polynomial ring kills every boundary but sends
the square of its even generator to the nonconstant polynomial X². -/
private lemma squareObstruction {B : Type} [CommRing B] [Algebra K B]
    (d : B → B) (π : B →ₐ[K] K[X]) (w : B) (hw : π w = X)
    (hπ : ∀ b, π (d b) = 0) : ¬ DiskLift B d := by
  rintro ⟨A, _, _, δ, φ, surj, _, comm, cycles⟩
  obtain ⟨a, ha⟩ := surj w
  have htwo : (2 : A) = 0 := by
    calc
      (2 : A) = (algebraMap K A) (2 : K) := (map_ofNat _ 2).symm
      _ = 0 := by rw [show (2 : K) = 0 by decide, map_zero]
  have hcycle : δ (a ^ 2) = 0 := by
    simp [δ.leibniz_pow, htwo]
  obtain ⟨c, b, hb⟩ := cycles _ hcycle
  have eqn := congrArg (fun t => π (φ t)) hb
  have hpoly : (X : K[X]) ^ 2 = C c := by
    simpa only [map_pow, ha, hw, map_add, AlgHom.commutes, comm,
      hπ, add_zero, algebraMap_eq] using eqn
  have hcoeff := congrArg (fun p : K[X] => p.coeff 2) hpoly
  simp at hcoeff

theorem OMA.solution : type_of% @OMA.S_mo_240144.main := by
  constructor
  · exact squareObstruction strictDifferential (TrivSqZeroExt.fstHom K K[X] K[X])
      (TrivSqZeroExt.inl X) rfl (fun _ => rfl)
  · let π : GradedDisk →ₐ[K] K[X] :=
      MvPolynomial.aeval (fun i : Bool => if i then 0 else X)
    apply squareObstruction gradedDifferential π (MvPolynomial.X false)
    · simp [π]
    · intro b
      simp [gradedDifferential, π]
