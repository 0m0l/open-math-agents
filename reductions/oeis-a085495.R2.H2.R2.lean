import OMAReductions.R_oeis_a085495_R2

-- Reduction oeis-a085495.R2.H2.R2 of step oeis-a085495.R2.H2
-- Credit: @theopavlove

namespace OMA.R_oeis_a085495_R2_H2_R2

open Matrix

/- Reduce to maximal finite groups with no faithful split determinant-one
representation of the given degree. This rules out even abstract alternative
block realizations. If the joint image is proper, Lagrange supplies the
factor two. If it is full, each factor has trivial determinant separately
and it suffices to enlarge just the first factor by strong induction. -/

def H1 : Prop := ∀ n : ℕ, Even n → 0 < n → n ≤ 10 →
  ∀ H : Subgroup (GL (Fin n) ℚ), Finite H →
  (∀ x : H, GeneralLinearGroup.det x.val = 1) →
  (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ H < K) →
  (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
    ∃ (A : Subgroup (GL (Fin a) ℚ)) (B : Subgroup (GL (Fin b) ℚ)),
      Finite A ∧ Finite B ∧ ∃ f : H →* A × B, Function.Injective f ∧
        ∀ x : H, GeneralLinearGroup.det (f x).1.val * GeneralLinearGroup.det (f x).2.val = 1) →
  ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

def H2 : Prop := ∀ n : ℕ, Even n → 12 ≤ n →
  ∀ H : Subgroup (GL (Fin n) ℚ), Finite H →
  (∀ x : H, GeneralLinearGroup.det x.val = 1) →
  (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ H < K) →
  (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
    ∃ (A : Subgroup (GL (Fin a) ℚ)) (B : Subgroup (GL (Fin b) ℚ)),
      Finite A ∧ Finite B ∧ ∃ f : H →* A × B, Function.Injective f ∧
        ∀ x : H, GeneralLinearGroup.det (f x).1.val * GeneralLinearGroup.det (f x).2.val = 1) →
  ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/oeis-a085495.R1.H1.R1.H1.lean#L85-L146 (via LTS Wiki)
-- Adapted RootGroupCount.rationalBlockProduct, retaining finiteness.
theorem blocks {m n : ℕ} (A : Subgroup (GL (Fin m) ℚ))
    (B : Subgroup (GL (Fin n) ℚ)) [Finite A] [Finite B] :
    ∃ C : Subgroup (GL (Fin (m+n)) ℚ), Finite C ∧ Nat.card C = Nat.card A * Nat.card B := by
  let squareBlocks (A : Matrix (Fin m) (Fin m) ℚ)
      (B : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℚ :=
    Matrix.fromBlocks A 0 0 B

  have squareBlocks_mul (A C : Matrix (Fin m) (Fin m) ℚ)
      (B D : Matrix (Fin n) (Fin n) ℚ) :
      squareBlocks A B * squareBlocks C D = squareBlocks (A*C) (B*D) := by
    simp [squareBlocks, Matrix.fromBlocks_multiply]

  let glBlocks : GL (Fin m) ℚ × GL (Fin n) ℚ →* GL (Fin m ⊕ Fin n) ℚ := {
    toFun g :=
      { val := squareBlocks (g.1 : Matrix (Fin m) (Fin m) ℚ) (g.2 : Matrix (Fin n) (Fin n) ℚ)
        inv := squareBlocks (↑(g.1⁻¹)) (↑(g.2⁻¹))
        val_inv := by
          rw [squareBlocks_mul]
          change squareBlocks (g.1.val * g.1.inv) (g.2.val * g.2.inv) = 1
          rw [g.1.val_inv, g.2.val_inv]
          exact Matrix.fromBlocks_one
        inv_val := by
          rw [squareBlocks_mul]
          change squareBlocks (g.1.inv * g.1.val) (g.2.inv * g.2.val) = 1
          rw [g.1.inv_val, g.2.inv_val]
          exact Matrix.fromBlocks_one }
    map_one' := by
      apply Units.ext
      exact Matrix.fromBlocks_one
    map_mul' g h := by
      apply Units.ext
      change squareBlocks ((g.1 * h.1 : GL (Fin m) ℚ) : Matrix (Fin m) (Fin m) ℚ)
          ((g.2 * h.2 : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) =
        squareBlocks (↑g.1) (↑g.2) * squareBlocks (↑h.1) (↑h.2)
      rw [squareBlocks_mul]
      rfl

  }
  have glBlocks_injective : Function.Injective glBlocks := by
    intro a b h
    have hm := congrArg Units.val h
    change squareBlocks a.1.val a.2.val = squareBlocks b.1.val b.2.val at hm
    apply Prod.ext
    · apply Units.ext
      simpa only [squareBlocks, Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ hm
    · apply Units.ext
      simpa only [squareBlocks, Matrix.toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ hm
  let e := Matrix.reindexRingEquiv ℚ (finSumFinEquiv (m:=m) (n:=n))
  let re : GL (Fin m ⊕ Fin n) ℚ →* GL (Fin (m+n)) ℚ := Units.map e.toMonoidHom
  let inc : A × B →* GL (Fin m) ℚ × GL (Fin n) ℚ :=
    { toFun := fun g => (↑g.1, ↑g.2)
      map_one' := rfl
      map_mul' _ _ := rfl }
  let f := re.comp (glBlocks.comp inc)
  have hi : Function.Injective inc := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hf : Function.Injective f := (Units.map_injective e.injective).comp
    (glBlocks_injective.comp hi)
  refine ⟨f.range, Finite.of_equiv _ (MonoidHom.ofInjective hf).toEquiv, ?_⟩
  exact (Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv).trans (Nat.card_prod _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/oeis-a085495.R2.H2.R1.lean#L25-L34 (via LTS Wiki)
theorem strict_double {G : Type} [Group G] {A B : Subgroup G} [Finite B] (h : A < B) :
    2 * Nat.card A ≤ Nat.card B := by
  have hlt : Nat.card A < Nat.card B := by
    exact Set.ncard_lt_ncard (show (A : Set G) ⊂ (B : Set G) from h) (Set.toFinite _)
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le h.le
  have hk2 : 2 ≤ k := by
    by_contra! hh
    interval_cases k <;> simp_all
  simpa [hk, Nat.mul_comm] using Nat.mul_le_mul_left (Nat.card A) hk2

theorem enlarge (small : H1) (large : H2) (n : ℕ) (hn : 0 < n)
    (H : Subgroup (GL (Fin n) ℚ)) [Finite H]
    (det : ∀ x : H, GeneralLinearGroup.det x.val = 1) :
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hOver : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ H < K
    · obtain ⟨K, hK, hlt⟩ := hOver
      exact ⟨K, hK, strict_double hlt⟩
    have maximal : ∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ H < K :=
      fun K hf hlt => hOver ⟨K, hf, hlt⟩
    rcases Nat.even_or_odd n with even | odd
    · have base : (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧
          ∃ (A : Subgroup (GL (Fin a) ℚ)) (B : Subgroup (GL (Fin b) ℚ)),
            Finite A ∧ Finite B ∧ ∃ f : H →* A × B, Function.Injective f ∧
              ∀ x : H, GeneralLinearGroup.det (f x).1.val * GeneralLinearGroup.det (f x).2.val = 1) →
          ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K := by
        by_cases low : n ≤ 10
        · exact small n even hn low H inferInstance det maximal
        · exact large n even (by obtain ⟨k,hk⟩ := even; omega) H inferInstance det maximal
      by_cases h : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K
      · exact h
      obtain ⟨a,b,ha,hb,hab,A,B,hA,hB,f,hf,df⟩ := not_not.mp (mt base h)
      subst n
      have eq := Nat.card_congr (MonoidHom.ofInjective hf).toEquiv
      by_cases full : f.range = ⊤
      · have da : ∀ x : A, GeneralLinearGroup.det x.val = 1 := by
          intro x
          have mem : (x, (1 : B)) ∈ f.range := by rw [full]; trivial
          obtain ⟨z, hz⟩ := mem
          simpa only [hz, Subgroup.coe_one, map_one, mul_one] using df z
        obtain ⟨C,hC,hc⟩ := ih a (by omega) ha A da
        obtain ⟨K,hK,hk⟩ := blocks C B
        refine ⟨K, hK, ?_⟩
        rw [eq, full, Subgroup.card_top, Nat.card_prod, hk, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hc
      · obtain ⟨K,hK,hk⟩ := blocks A B
        have bound := strict_double (lt_top_iff_ne_top.mpr full : f.range < ⊤)
        rw [Subgroup.card_top, Nat.card_prod] at bound
        exact ⟨K,hK,by rw [eq, hk]; exact bound⟩
    · let r : GL (Fin n) ℚ := Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom (-1)
      have out : r ∉ H.subtype.range := by
        rintro ⟨x,hx⟩
        have hd : GeneralLinearGroup.det r = -1 := by
          ext
          simp [r, Matrix.det_neg, odd.neg_one_pow]
        rw [← hx, show GeneralLinearGroup.det (H.subtype x) = 1 from det x] at hd
        exact (by decide : (1:ℚˣ) ≠ -1) hd
      obtain ⟨K,hK,hk⟩ := OMA.R_oeis_a085495_R2.extension H.subtype
        Subtype.val_injective r (by simp [r]) out (fun x => ⟨x, by simp [r]⟩)
      exact ⟨K,hK,hk.ge⟩

theorem main : H1 → H2 → OMA.R_oeis_a085495_R2.H2 := by
  intro small large n _ hn H hH _
  let S := H.map SpecialLinearGroup.toGL
  have hdet : ∀ x : S, GeneralLinearGroup.det x.val = 1 := by
    rintro ⟨_,y,_,rfl⟩
    ext
    simp
  have eq := Nat.card_congr (H.equivMapOfInjective SpecialLinearGroup.toGL
    SpecialLinearGroup.toGL_injective).toEquiv
  letI : Finite S := Finite.of_equiv H (H.equivMapOfInjective SpecialLinearGroup.toGL
    SpecialLinearGroup.toGL_injective).toEquiv
  rw [eq]
  exact enlarge small large n (by omega) S hdet

end OMA.R_oeis_a085495_R2_H2_R2
