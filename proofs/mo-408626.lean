import OMAStatements.S_mo_408626

namespace OMA.S_mo_408626

private lemma part1 (q X : ℝ) (hq : 0 < q) (hX : |X| < 1) :
    HasSum (fun m => splitShellVol q m * (X / q) ^ m) ((1 - X / q) / (1 - X)) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have h1X : 1 - X ≠ 0 := by
    have := (abs_lt.mp hX).2
    linarith
  rw [← hasSum_nat_add_iff' 1]
  have h0 : splitShellVol q 0 * (X / q) ^ 0 = 1 := by simp [splitShellVol]
  rw [Finset.sum_range_one, h0]
  have hterm : (fun m => splitShellVol q (m + 1) * (X / q) ^ (m + 1)) =
      fun m => ((1 - 1 / q) * X) * X ^ m := by
    funext m
    simp only [splitShellVol, div_pow, pow_succ]
    field_simp [hq0]
  rw [hterm]
  have hgeom : HasSum (fun m => ((1 - 1 / q) * X) * X ^ m)
      (((1 - 1 / q) * X) * (1 - X)⁻¹) :=
    (hasSum_geometric_of_abs_lt_one hX).mul_left _
  have heq : ((1 - 1 / q) * X) * (1 - X)⁻¹ = (1 - X / q) / (1 - X) - 1 := by
    field_simp [hq0, h1X]
    ring
  rwa [heq] at hgeom

private lemma su3_term_decomp (q X : ℝ) (hq : q ≠ 0) (m : ℕ) :
    su3ShellVol q (m + 1) * (X / q ^ 2) ^ (m + 1) =
      ((1 + 1 / q - 1 / q ^ 2 - 1 / q ^ 3) / 2 * X) * X ^ m +
      ((1 - 1 / q + 1 / q ^ 2 - 1 / q ^ 3) / 2 * (-X)) * (-X) ^ m := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have h1 : (k + k + 1) % 2 = 1 := by omega
    have h2 : (k + k) % 2 = 0 := by omega
    have hpow : (-X) ^ (k + k) = X ^ (k + k) := by
      have : k + k = 2 * k := by omega
      rw [this, pow_mul, neg_sq, ← pow_mul]
    simp only [su3ShellVol, su3BallVol, h1, h2]
    have he1 : 2 * (k + k + 1) - 1 = 4 * k + 1 := by omega
    have he2 : 2 * (k + k) - 0 = 4 * k := by omega
    have he3 : 2 * (k + k + 1) = 4 * k + 2 := by omega
    rw [he1, he2, div_pow, ← pow_mul, he3, hpow]
    have hqpow : q ^ (4 * k + 2) = q ^ (4 * k) * q ^ 2 := by rw [← pow_add]
    have hqpow1 : q ^ (4 * k + 1) = q ^ (4 * k) * q := by rw [pow_succ]
    rw [hqpow, hqpow1, pow_succ]
    have hq4 : q ^ (4 * k) ≠ 0 := pow_ne_zero _ hq
    field_simp [hq, hq4]
    ring
  · subst hk
    have h1 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    have hpow : (-X) ^ (2 * k + 1) = -(X ^ (2 * k + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
      ring
    simp only [su3ShellVol, su3BallVol, h1, h2]
    have he1 : 2 * (2 * k + 1 + 1) - 0 = 4 * k + 4 := by omega
    have he2 : 2 * (2 * k + 1) - 1 = 4 * k + 1 := by omega
    have he3 : 2 * (2 * k + 1 + 1) = 4 * k + 4 := by omega
    rw [he1, he2, div_pow, ← pow_mul, he3, hpow]
    have hqpow : q ^ (4 * k + 4) = q ^ (4 * k + 1) * q ^ 3 := by rw [← pow_add]
    rw [hqpow, pow_succ]
    have hq4 : q ^ (4 * k + 1) ≠ 0 := pow_ne_zero _ hq
    field_simp [hq, hq4]
    ring

private lemma part2 (q X : ℝ) (hq : 0 < q) (hX : |X| < 1) :
    HasSum (fun m => su3ShellVol q m * (X / q ^ 2) ^ m)
      (((1 - X / q ^ 2) / (1 - X)) * ((1 + X / q) / (1 + X))) := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have h1X : 1 - X ≠ 0 := by
    have := (abs_lt.mp hX).2
    linarith
  have h1pX : 1 + X ≠ 0 := by
    have := (abs_lt.mp hX).1
    linarith
  have hnegX : |-X| < 1 := by rwa [abs_neg]
  rw [← hasSum_nat_add_iff' 1]
  have h0 : su3ShellVol q 0 * (X / q ^ 2) ^ 0 = 1 := by simp [su3ShellVol]
  rw [Finset.sum_range_one, h0]
  have hterm : (fun m => su3ShellVol q (m + 1) * (X / q ^ 2) ^ (m + 1)) =
      fun m =>
        ((1 + 1 / q - 1 / q ^ 2 - 1 / q ^ 3) / 2 * X) * X ^ m +
        ((1 - 1 / q + 1 / q ^ 2 - 1 / q ^ 3) / 2 * (-X)) * (-X) ^ m := by
    funext m
    exact su3_term_decomp q X hq0 m
  rw [hterm]
  have hs1 := (hasSum_geometric_of_abs_lt_one hX).mul_left
    ((1 + 1 / q - 1 / q ^ 2 - 1 / q ^ 3) / 2 * X)
  have hs2 := (hasSum_geometric_of_abs_lt_one hnegX).mul_left
    ((1 - 1 / q + 1 / q ^ 2 - 1 / q ^ 3) / 2 * (-X))
  have hsum := hs1.add hs2
  have heq :
      ((1 + 1 / q - 1 / q ^ 2 - 1 / q ^ 3) / 2 * X) * (1 - X)⁻¹ +
      ((1 - 1 / q + 1 / q ^ 2 - 1 / q ^ 3) / 2 * (-X)) * (1 - -X)⁻¹ =
      ((1 - X / q ^ 2) / (1 - X)) * ((1 + X / q) / (1 + X)) - 1 := by
    have h1pX' : 1 - -X = 1 + X := by ring
    rw [h1pX']
    field_simp [hq0, h1X, h1pX]
    ring
  rwa [heq] at hsum

private lemma part3 (K k : Type) [AddCommGroup K] [AddCommGroup k]
    [Fintype K] [Fintype k] [DecidableEq k]
    (Tr : K →+ k) (Nm : K → k) (hTr : Function.Surjective Tr) :
    Fintype.card { p : K × K // Nm p.1 + Tr p.2 = 0 } * Fintype.card k =
      Fintype.card K * Fintype.card K := by
  classical
  obtain ⟨s, hs⟩ := hTr.hasRightInverse
  let e1 : { p : K × K // Nm p.1 + Tr p.2 = 0 } ≃ K × Tr.ker := {
    toFun := fun p =>
      (p.1.1, ⟨p.1.2 + s (Nm p.1.1), by
        change Tr (p.1.2 + s (Nm p.1.1)) = 0
        rw [map_add, hs (Nm p.1.1), add_comm, p.2]⟩)
    invFun := fun q =>
      ⟨(q.1, q.2.1 - s (Nm q.1)), by
        rw [map_sub, hs (Nm q.1), q.2.2, zero_sub, add_neg_cancel]⟩
    left_inv := fun ⟨⟨u, v⟩, hp⟩ => by
      ext <;> simp
    right_inv := fun ⟨u, ⟨w, hw⟩⟩ => by
      ext <;> simp
  }
  let e2 : K ≃ Tr.ker × k := {
    toFun := fun x =>
      (⟨x - s (Tr x), by
        change Tr (x - s (Tr x)) = 0
        rw [map_sub, hs (Tr x), sub_self]⟩, Tr x)
    invFun := fun q => q.1.1 + s q.2
    left_inv := fun x => by simp
    right_inv := fun ⟨⟨w, hw⟩, y⟩ => by
      ext
      · change (w + s y) - s (Tr (w + s y)) = w
        rw [map_add, hw, zero_add, hs y, add_sub_cancel_right]
      · change Tr (w + s y) = y
        rw [map_add, hw, zero_add, hs y]
  }
  have h1 : Fintype.card { p : K × K // Nm p.1 + Tr p.2 = 0 } =
      Fintype.card K * Fintype.card Tr.ker := by
    rw [Fintype.card_congr e1, Fintype.card_prod]
  have h2 : Fintype.card K = Fintype.card Tr.ker * Fintype.card k := by
    rw [Fintype.card_congr e2, Fintype.card_prod]
  rw [h1, mul_assoc, ← h2]

private lemma part4 (ι : Type) [Fintype ι] (spec : ι → RootFactor)
    (hspec : ∀ i, 0 < (spec i).q ∧ |(spec i).X| < 1) :
    (∏ i : ι, ∑' m : ℕ, rootShellTerm (spec i) m) = ∏ i : ι, gkFactor (spec i) := by
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rcases hspec i with ⟨hq, hX⟩
  cases hk : (spec i).kind with
  | splitA1 =>
    simp only [rootShellTerm, gkFactor, hk]
    exact (part1 (spec i).q (spec i).X hq hX).tsum_eq
  | quasiSplit2A2 =>
    simp only [rootShellTerm, gkFactor, hk]
    exact (part2 (spec i).q (spec i).X hq hX).tsum_eq

end OMA.S_mo_408626

theorem OMA.solution : type_of% @OMA.S_mo_408626.main :=
  ⟨OMA.S_mo_408626.part1, OMA.S_mo_408626.part2,
   fun K k _ _ _ _ _ Tr Nm hTr => OMA.S_mo_408626.part3 K k Tr Nm hTr,
   fun ι _ spec hspec => OMA.S_mo_408626.part4 ι spec hspec⟩
