import OMAReductions.R_Dickson_dickson_conjecture_R1_H2_R1

open Polynomial Finset

theorem OMA.solution : OMA.R_Dickson_dickson_conjecture_R1_H2_R1.H1 := by
  classical
  intro linear fs hfs localGood hcard
  let pair (f : ℤ[X]) : ℕ × ℤ := ((f.coeff 1).toNat, f.coeff 0)
  let poly (v : ℕ × ℤ) : ℤ[X] := C (v.1 : ℤ) * X + C v.2
  have pos (f) (hf : f ∈ fs) : 0 < f.coeff 1 := by
    have hdeg : f.natDegree = 1 := natDegree_eq_of_degree_eq_some (hfs f hf).1
    rw [← hdeg]
    exact (hfs f hf).2.2.2
  -- A left inverse preserves the size of the family, including the two-form cutoff.
  have recover (f) (hf : f ∈ fs) : poly (pair f) = f := by
    dsimp [poly, pair]
    rw [Int.toNat_of_nonneg (pos f hf).le]
    exact (eq_X_add_C_of_natDegree_le_one (natDegree_eq_of_degree_eq_some (hfs f hf).1).le).symm
  have card : (fs.image pair).card = fs.card := by
    apply card_image_iff.mpr
    intro f hf g hg he
    exact (recover f hf).symm.trans ((congrArg poly he).trans (recover g hg))
  have value (f) (hf : f ∈ fs) (n : ℕ) :
      f.eval (n : ℤ) = ((pair f).1 : ℤ) * n + (pair f).2 := by
    conv_lhs => rw [← recover f hf]
    simp [poly]
  -- Choose one residue for the entire family before deriving coprimality.
  have avoid (p : ℕ) (hp : p.Prime) :
      ∃ r : ℕ, r < p ∧ ∀ v ∈ fs.image pair, ¬ (p : ℤ) ∣ (v.1 : ℤ) * r + v.2 := by
    obtain ⟨n, hn⟩ := localGood p hp
    refine ⟨n % p, Nat.mod_lt n hp.pos, ?_⟩
    intro v hv hbad
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hv
    apply hn f hf
    rw [value f hf]
    obtain ⟨a, ha⟩ := hbad
    refine ⟨a + (pair f).1 * (n / p : ℕ), ?_⟩
    have he := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div n p)
    simp only [Nat.cast_add, Nat.cast_mul] at he
    linear_combination (pair f).1 * (-he) + ha
  have primitive : ∀ v ∈ fs.image pair, 0 < v.1 ∧ v.1.Coprime v.2.natAbs := by
    intro v hv
    constructor
    · obtain ⟨f, hf, rfl⟩ := mem_image.mp hv
      have hpos := pos f hf
      dsimp [pair]
      omega
    · apply Nat.coprime_of_dvd
      intro p hp hpa hpb
      obtain ⟨r, _, hr⟩ := avoid p hp
      exact hr v hv (dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpa) _)
        (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpb)))
  apply Set.infinite_coe_iff.mpr
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hprime⟩ := linear (fs.image pair) primitive avoid (card ▸ hcard) (N + 1)
  refine ⟨n, ?_, hn⟩
  intro f hf
  obtain ⟨q, hq, he⟩ := hprime (pair f) (mem_image_of_mem pair hf)
  rw [value f hf, he]
  exact_mod_cast hq
