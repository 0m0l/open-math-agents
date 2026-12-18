import OMAStatements.S_mo_443122

namespace OMA.S_mo_443122

/-! ### Part 1: Universal property of Whitehead's `Γ(A)` -/

private lemma part1 (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    ∃ (e : (WhiteheadGamma A →+ B) ≃+ QuadMap A B),
      ∀ (φ : WhiteheadGamma A →+ B) (x : A), (e φ).toFun x = φ (whiteheadMk x) := by
  let toQ : (WhiteheadGamma A →+ B) → QuadMap A B := fun φ =>
    { toFun := fun x => φ (whiteheadMk x)
      map_neg' := fun x => by
        have hmem : FreeAbelianGroup.of (-x) - FreeAbelianGroup.of x ∈ whiteheadRel A :=
          AddSubgroup.subset_closure (Or.inl ⟨x, rfl⟩)
        have hq : whiteheadMk (-x) - whiteheadMk x = 0 := by
          unfold whiteheadMk
          rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
          exact hmem
        have h0 : φ (whiteheadMk (-x)) - φ (whiteheadMk x) = 0 := by
          rw [← map_sub, hq, map_zero]
        exact sub_eq_zero.mp h0
      cross_add_left' := fun x y z => by
        have hmem : FreeAbelianGroup.of (x + y + z) - FreeAbelianGroup.of (x + y) -
            FreeAbelianGroup.of (x + z) - FreeAbelianGroup.of (y + z) +
            FreeAbelianGroup.of x + FreeAbelianGroup.of y + FreeAbelianGroup.of z ∈ whiteheadRel A :=
          AddSubgroup.subset_closure (Or.inr ⟨x, y, z, rfl⟩)
        have hq : whiteheadMk (x + y + z) - whiteheadMk (x + y) -
            whiteheadMk (x + z) - whiteheadMk (y + z) +
            whiteheadMk x + whiteheadMk y + whiteheadMk z = 0 := by
          unfold whiteheadMk
          rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub,
            ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
            QuotientAddGroup.eq_zero_iff]
          exact hmem
        have h0 : φ (whiteheadMk (x + y + z)) - φ (whiteheadMk (x + y)) -
            φ (whiteheadMk (x + z)) - φ (whiteheadMk (y + z)) +
            φ (whiteheadMk x) + φ (whiteheadMk y) + φ (whiteheadMk z) = 0 := by
          rw [← map_sub, ← map_sub, ← map_sub, ← map_add, ← map_add, ← map_add, hq, map_zero]
        apply sub_eq_zero.mp
        rw [← h0]
        have hc : ∀ (a1 a2 a3 a4 a5 a6 a7 : B),
            (a1 - a2 - a7) - ((a3 - a5 - a7) + (a4 - a6 - a7)) =
            a1 - a2 - a3 - a4 + a5 + a6 + a7 := by
          intro a1 a2 a3 a4 a5 a6 a7
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
          have hs :
              a1 + (-a2 + (-a7 + (-a3 + (a5 + (a7 + (-a4 + (a6 + a7))))))) =
              a1 + (-a2 + (-a3 + (-a4 + (a5 + (a6 + a7))))) + (-a7 + a7) := by ac_rfl
          rw [hs, neg_add_cancel, add_zero]
        exact hc _ _ _ _ _ _ _ }
  let fromQ : QuadMap A B → (WhiteheadGamma A →+ B) := fun q =>
    QuotientAddGroup.lift (whiteheadRel A) (FreeAbelianGroup.lift q.toFun) (by
      intro g hg
      have hle : whiteheadRel A ≤ (FreeAbelianGroup.lift q.toFun).ker := by
        rw [whiteheadRel, AddSubgroup.closure_le]
        rintro _ (⟨x, rfl⟩ | ⟨x, y, z, rfl⟩)
        · simp [AddMonoidHom.mem_ker, q.map_neg' x]
        · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker]
          simp only [map_add, map_sub]
          have hof : ∀ a : A, FreeAbelianGroup.lift q.toFun (FreeAbelianGroup.of a) = q.toFun a :=
            fun a => by simp
          rw [hof, hof, hof, hof, hof, hof, hof]
          have hq := q.cross_add_left' x y z
          have hsub : q.toFun (x + y + z) - q.toFun (x + y) - q.toFun (x + z) - q.toFun (y + z) +
              q.toFun x + q.toFun y + q.toFun z =
              (q.toFun (x + y + z) - q.toFun (x + y) - q.toFun z) -
              ((q.toFun (x + z) - q.toFun x - q.toFun z) + (q.toFun (y + z) - q.toFun y - q.toFun z)) := by
            have hc : ∀ (a1 a2 a3 a4 a5 a6 a7 : B),
                a1 - a2 - a3 - a4 + a5 + a6 + a7 =
                (a1 - a2 - a7) - ((a3 - a5 - a7) + (a4 - a6 - a7)) := by
              intro a1 a2 a3 a4 a5 a6 a7
              simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
              have hs :
                  a1 + (-a2 + (-a7 + (-a3 + (a5 + (a7 + (-a4 + (a6 + a7))))))) =
                  a1 + (-a2 + (-a3 + (-a4 + (a5 + (a6 + a7))))) + (-a7 + a7) := by ac_rfl
              rw [hs, neg_add_cancel, add_zero]
            exact hc _ _ _ _ _ _ _
          rw [hsub, hq, sub_self]
      exact hle hg)
  refine ⟨
    { toFun := toQ
      invFun := fromQ
      left_inv := fun φ => by
        ext x
        simp [fromQ, toQ, whiteheadMk]
      right_inv := fun q => by
        cases q
        rw [QuadMap.mk.injEq]
        funext x
        simp [toQ, fromQ, whiteheadMk]
      map_add' := fun φ ψ => by
        rw [QuadMap.mk.injEq]
        funext x
        rfl },
    fun φ x => rfl⟩

/-! ### Part 2: Trace homomorphism `AbelianH3 A B →+ QuadMap A B` -/

private lemma cocycle_c_zero_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (z : AbelianThreeCocycle A B) : z.c 0 0 = 0 := by
  have hc := z.cocycle 0 0 0 0
  simp only [add_zero, sub_self, zero_add, sub_zero] at hc
  have h1 := z.hex₁ 0 0 0
  simp only [add_zero, hc, sub_self, zero_add, sub_zero] at h1
  exact neg_eq_zero.mp (by rw [← h1]; simp)

private lemma cocycle_cross_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (z : AbelianThreeCocycle A B) (x y : A) :
    z.c (x + y) (x + y) - z.c x x - z.c y y = z.c x y + z.c y x := by
  have h1 := z.hex₁ x y (x + y)
  have h2 := z.hex₂ x x y
  have h3 := z.hex₂ y x y
  have h4 := z.cocycle x y x y
  rw [add_comm y x] at h4
  apply sub_eq_zero.mp
  have hcomb :
      (z.c (x + y) (x + y) - z.c x x - z.c y y) - (z.c x y + z.c y x) =
      (z.h x y (x + y) - z.h x (x + y) y + z.h (x + y) x y + z.c (x + y) (x + y) - z.c x (x + y) - z.c y (x + y)) +
      ((z.c x (x + y) - z.c x x - z.c x y) - (z.h x x y - z.h x x y + z.h x y x)) +
      ((z.c y (x + y) - z.c y x - z.c y y) - (z.h y x y - z.h x y y + z.h x y y)) +
      (z.h y x y - z.h (x + y) x y + z.h x (x + y) y - z.h x y (x + y) + z.h x y x) := by
    have hc : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : B),
        a1 - a2 - a3 - (a4 + a5) =
        (a6 - a7 + a8 + a1 - a9 - a10) +
        ((a9 - a2 - a4) - (a11 - a11 + a12)) +
        ((a10 - a5 - a3) - (a13 - a14 + a14)) +
        (a13 - a8 + a7 - a6 + a12) := by
      intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
      have hs :
          a6 + (-a7 + (a8 + (a1 + (-a9 + (-a10 + (a9 + (-a2 + (-a4 + (-a11 + (a11 + (-a12 +
          (a10 + (-a5 + (-a3 + (-a13 + (a14 + (-a14 + (a13 + (-a8 + (a7 + (-a6 + a12))))))))))))))))))))) =
          a1 + (-a2 + (-a3 + (-a4 + -a5))) +
          (a6 + -a6) + (-a7 + a7) + (a8 + -a8) + (-a9 + a9) + (-a10 + a10) +
          (-a11 + a11) + (-a12 + a12) + (-a13 + a13) + (a14 + -a14) := by ac_rfl
      rw [hs, add_neg_cancel, neg_add_cancel, add_neg_cancel, neg_add_cancel, neg_add_cancel,
        neg_add_cancel, neg_add_cancel, neg_add_cancel, add_neg_cancel]
      simp only [add_zero]
    exact hc _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hcomb, h1, h2, h3, h4, sub_self, sub_self, add_zero, add_zero, add_zero]

private lemma cocycle_sym_add_left {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (z : AbelianThreeCocycle A B) (x y w : A) :
    (z.c (x + y) w + z.c w (x + y)) = (z.c x w + z.c w x) + (z.c y w + z.c w y) := by
  have h1 := z.hex₁ x y w
  have h2 := z.hex₂ w x y
  apply sub_eq_zero.mp
  have hcomb :
      (z.c (x + y) w + z.c w (x + y)) - ((z.c x w + z.c w x) + (z.c y w + z.c w y)) =
      (z.h x y w - z.h x w y + z.h w x y + z.c (x + y) w - z.c x w - z.c y w) +
      ((z.c w (x + y) - z.c w x - z.c w y) - (z.h w x y - z.h x w y + z.h x y w)) := by
    have hcancel : ∀ (a b c d e f g h i : B),
        (a + b) - ((c + d) + (e + f)) =
        (g - h + i + a - c - e) + ((b - d - f) - (i - h + g)) := by
      intro a b c d e f g h i
      simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
      have hs :
          g + (-h + (i + (a + (-c + (-e + (b + (-d + (-f + (-i + (h + -g)))))))))) =
          a + (b + (-c + (-d + (-e + -f)))) + (g + -g) + (-h + h) + (i + -i) := by ac_rfl
      rw [hs, add_neg_cancel, neg_add_cancel, add_neg_cancel, add_zero, add_zero, add_zero]
    exact hcancel _ _ _ _ _ _ _ _ _
  rw [hcomb, h1, h2, sub_self, add_zero]

private lemma part2 (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    ∃ (tr : AbelianH3 A B →+ QuadMap A B),
      (∀ (z : AbelianThreeCocycle A B) (x : A),
        (tr (QuotientAddGroup.mk z)).toFun x = z.c x x) ∧
      (∀ (z : AbelianThreeCocycle A B) (x y : A),
        (tr (QuotientAddGroup.mk z)).toFun (x + y) -
          (tr (QuotientAddGroup.mk z)).toFun x -
          (tr (QuotientAddGroup.mk z)).toFun y = z.c x y + z.c y x) := by
  let trRaw : AbelianThreeCocycle A B →+ QuadMap A B :=
    { toFun := fun z =>
        { toFun := fun x => z.c x x
          map_neg' := fun x => by
            have h0 : z.c 0 x + z.c x 0 = 0 := by
              have h := cocycle_sym_add_left z 0 0 x
              rw [add_zero] at h
              exact add_left_cancel (h.symm.trans (add_zero _).symm)
            have hneg : z.c (-x) x + z.c x (-x) = -(z.c x x + z.c x x) := by
              have h := cocycle_sym_add_left z (-x) x x
              rw [neg_add_cancel, h0] at h
              exact eq_neg_of_add_eq_zero_left h.symm
            have hcr := cocycle_cross_eq z (-x) x
            rw [neg_add_cancel, cocycle_c_zero_zero, hneg] at hcr
            have h1 : -z.c (-x) (-x) - z.c x x = -(z.c x x + z.c x x) := by
              simpa only [zero_sub] using hcr
            have h2 : -z.c (-x) (-x) = -z.c x x := by
              have h3 := congrArg (· + z.c x x) h1
              simp only [sub_add_cancel, neg_add, add_assoc, neg_add_cancel, add_zero] at h3
              exact h3
            exact neg_injective h2
          cross_add_left' := fun x y w => by
            rw [cocycle_cross_eq, cocycle_cross_eq, cocycle_cross_eq]
            exact cocycle_sym_add_left z x y w }
      map_zero' := by
        rw [QuadMap.mk.injEq]
        funext x; rfl
      map_add' := fun u v => by
        rw [QuadMap.mk.injEq]
        funext x; rfl }
  refine ⟨QuotientAddGroup.lift (AbelianThreeCoboundary A B) trRaw (by
    rintro _ ⟨f, rfl⟩
    rw [AddMonoidHom.mem_ker]
    change QuadMap.mk _ _ _ = QuadMap.mk _ _ _
    rw [QuadMap.mk.injEq]
    funext x
    exact sub_self (f x x)), ?_, ?_⟩
  · intro z x; rfl
  · intro z x y; exact cocycle_cross_eq z x y

/-! ### Part 3: Surjectivity of `tr` on `FreeAbelianGroup I` -/

private lemma part3 (I B : Type*) [AddCommGroup B] (q : QuadMap (FreeAbelianGroup I) B) :
    ∃ (z : AbelianThreeCocycle (FreeAbelianGroup I) B),
      ∀ x : FreeAbelianGroup I, z.c x x = q.toFun x := by
  classical
  let pair : I → I → Set I := fun i j => { x | x = i ∨ x = j }
  have hpair_comm : ∀ i j, pair i j = pair j i := fun i j => by
    ext x; exact Or.comm
  have hpair_ne : ∀ i j, ∃ x, x ∈ pair i j := fun i j => ⟨i, Or.inl rfl⟩
  let r : I → I → Prop := fun i j => i ≠ j ∧ Classical.choose (hpair_ne i j) = i
  let bq : FreeAbelianGroup I → FreeAbelianGroup I → B :=
    fun x y => q.toFun (x + y) - q.toFun x - q.toFun y
  let cHom : FreeAbelianGroup I →+ (FreeAbelianGroup I →+ B) :=
    FreeAbelianGroup.lift fun i =>
      FreeAbelianGroup.lift fun j =>
        if i = j then q.toFun (FreeAbelianGroup.of i)
        else if r i j then bq (FreeAbelianGroup.of i) (FreeAbelianGroup.of j)
        else 0
  let c : FreeAbelianGroup I → FreeAbelianGroup I → B := fun x y => cHom x y
  have hc_add_l : ∀ x y w, c (x + y) w = c x w + c y w := fun x y w => by
    simp [c]
  have hc_add_r : ∀ x y w, c x (y + w) = c x y + c x w := fun x y w => by
    simp [c]
  have hq0 : q.toFun 0 = 0 := by
    have h := q.cross_add_left' 0 0 0
    simp only [add_zero, sub_self, zero_sub] at h
    exact neg_eq_zero.mp (add_left_cancel (h.symm.trans (add_zero _).symm))
  have hc_sym_of : ∀ i j : I,
      c (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) +
      c (FreeAbelianGroup.of j) (FreeAbelianGroup.of i) =
      bq (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [c, cHom]
      have hneg : bq (-FreeAbelianGroup.of i) (FreeAbelianGroup.of i) =
          -bq (FreeAbelianGroup.of i) (FreeAbelianGroup.of i) := by
        have h := q.cross_add_left' (-FreeAbelianGroup.of i) (FreeAbelianGroup.of i) (FreeAbelianGroup.of i)
        have h0 : bq 0 (FreeAbelianGroup.of i) = 0 := by
          simp [bq, hq0]
        change bq (-FreeAbelianGroup.of i + FreeAbelianGroup.of i) (FreeAbelianGroup.of i) =
          bq (-FreeAbelianGroup.of i) (FreeAbelianGroup.of i) + bq (FreeAbelianGroup.of i) (FreeAbelianGroup.of i) at h
        rw [neg_add_cancel, h0] at h
        exact eq_neg_of_add_eq_zero_left h.symm
      have hneg2 : bq (-FreeAbelianGroup.of i) (FreeAbelianGroup.of i) =
          -(q.toFun (FreeAbelianGroup.of i) + q.toFun (FreeAbelianGroup.of i)) := by
        simp only [bq, neg_add_cancel, hq0, q.map_neg', sub_eq_add_neg, neg_add, zero_add]
      exact neg_injective (hneg2.symm.trans hneg)
    · have hchoose_eq : Classical.choose (hpair_ne i j) = Classical.choose (hpair_ne j i) := by
        congr 1; exact hpair_comm i j
      have hmem : Classical.choose (hpair_ne i j) = i ∨ Classical.choose (hpair_ne i j) = j :=
        Classical.choose_spec (hpair_ne i j)
      rcases hmem with hwi | hwj
      · have hrij : r i j := ⟨hij, hwi⟩
        have hnrji : ¬ r j i := fun h => hij (hwi.symm.trans (hchoose_eq.trans h.2))
        dsimp only [c, cHom]
        simp [hij, Ne.symm hij, hrij, hnrji]
      · have hrji : r j i := ⟨Ne.symm hij, hchoose_eq.symm.trans hwj⟩
        have hnrij : ¬ r i j := fun h => hij (h.2.symm.trans hwj)
        dsimp only [c, cHom]
        simp [hij, Ne.symm hij, hrji, hnrij]
        simp only [bq, add_comm (FreeAbelianGroup.of j) (FreeAbelianGroup.of i), sub_eq_add_neg, add_assoc]
        ac_rfl
  have hb_add_l : ∀ x y w, bq (x + y) w = bq x w + bq y w := q.cross_add_left'
  have hb_comm : ∀ x y, bq x y = bq y x := fun x y => by
    simp only [bq, add_comm x y, sub_eq_add_neg, add_assoc]
    ac_rfl
  have hb_add_r : ∀ x y w, bq x (y + w) = bq x y + bq x w := fun x y w => by
    rw [hb_comm x (y + w), hb_add_l, hb_comm y x, hb_comm w x]
  have hb_zero_l : ∀ y, bq 0 y = 0 := fun y => by
    have h := hb_add_l 0 0 y; rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hb_neg_l : ∀ x y, bq (-x) y = -bq x y := fun x y => by
    have h := hb_add_l (-x) x y
    rw [neg_add_cancel, hb_zero_l] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hb_neg_r : ∀ x y, bq x (-y) = -bq x y := fun x y => by
    rw [hb_comm, hb_neg_l, hb_comm]
  have hc_sym : ∀ x y, c x y + c y x = bq x y := by
    intro x
    refine FreeAbelianGroup.induction_on x ?_ ?_ ?_ ?_
    · intro y
      simp [c, hb_zero_l]
    · intro i y
      refine FreeAbelianGroup.induction_on y ?_ ?_ ?_ ?_
      · have h0 : bq (FreeAbelianGroup.of i) 0 = 0 := by rw [hb_comm, hb_zero_l]
        simp [c, h0]
      · intro j; exact hc_sym_of i j
      · intro j ih
        simp only [c, map_neg, AddMonoidHom.neg_apply, hb_neg_r]
        rw [← neg_add, ih]
      · intro y1 y2 ih1 ih2
        rw [hc_add_r, hc_add_l, hb_add_r, ← ih1, ← ih2]
        simp only [add_assoc]; ac_rfl
    · intro i ih y
      simp only [c, map_neg, AddMonoidHom.neg_apply, hb_neg_l]
      rw [← neg_add, ih y]
    · intro x1 x2 ih1 ih2 y
      rw [hc_add_l, hc_add_r, hb_add_l, ← ih1 y, ← ih2 y]
      simp only [add_assoc]; ac_rfl
  refine ⟨
    { h := fun _ _ _ => 0
      c := c
      cocycle := fun _ _ _ _ => by simp
      hex₁ := fun x y w => by simp [hc_add_l]
      hex₂ := fun x y w => by simp [hc_add_r] }, ?_⟩
  intro x
  refine FreeAbelianGroup.induction_on x ?_ ?_ ?_ ?_
  · simp [c, hq0]
  · intro i
    simp [c, cHom]
  · intro i ih
    simp only [c, map_neg, AddMonoidHom.neg_apply, neg_neg, q.map_neg']
    exact ih
  · intro x1 x2 ih1 ih2
    dsimp only at ih1 ih2 ⊢
    have hq_add : q.toFun (x1 + x2) = q.toFun x1 + q.toFun x2 + bq x1 x2 := by
      simp only [bq, sub_eq_add_neg, add_assoc]
      have h : q.toFun x1 + (q.toFun x2 + (q.toFun (x1 + x2) + (-q.toFun x1 + -q.toFun x2))) =
          q.toFun (x1 + x2) + (q.toFun x1 + -q.toFun x1) + (q.toFun x2 + -q.toFun x2) := by ac_rfl
      rw [h, add_neg_cancel, add_neg_cancel, add_zero, add_zero]
    rw [hq_add, ← ih1, ← ih2, ← hc_sym x1 x2, hc_add_l, hc_add_r, hc_add_r]
    simp only [add_assoc]; ac_rfl

end OMA.S_mo_443122

theorem OMA.solution : type_of% @OMA.S_mo_443122.main :=
  ⟨OMA.S_mo_443122.part1, OMA.S_mo_443122.part2, OMA.S_mo_443122.part3⟩
