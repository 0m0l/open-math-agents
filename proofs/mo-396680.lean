import OMAStatements.S_mo_396680

/-!
We prove injectivity by eliminating one generator at a time. For a chosen generator e,
the iterated brackets ad(e)^n(y) with y different from e serve as replacement generators.
In the associative algebra, represent e by the derivation shifting n, and each y by
left multiplication by the generator indexed by (0,y). Acting on 1 recovers the
associative expression on the replacement generators. On the Lie side, a bracket tree
containing e becomes a combination of trees with fewer leaves, plus a scalar multiple of e.
-/

namespace OMA.S_mo_396680

noncomputable section

universe u v

local instance commutatorLieRing {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing

variable (R : Type u) [CommRing R] {X : Type v}

@[simp] private theorem rho_of (x : X) :
    rho R X (FreeLieAlgebra.of R x) = FreeAlgebra.ι R x :=
  FreeLieAlgebra.lift_of_apply _ _

private abbrev Replacement {X : Type v} (e : X) := ℕ × {x : X // x ≠ e}

private def iteratedBracket (e : X) : ℕ → {x : X // x ≠ e} → FreeLieAlgebra R X
  | 0, x => FreeLieAlgebra.of R x.1
  | n + 1, x => ⁅FreeLieAlgebra.of R e, iteratedBracket e n x⁆

private def replace (e : X) : FreeLieAlgebra R (Replacement e) →ₗ⁅R⁆ FreeLieAlgebra R X :=
  FreeLieAlgebra.lift R fun x => iteratedBracket R e x.1 x.2

@[simp] private theorem replace_of (e : X) (x : Replacement e) :
    replace R e (FreeLieAlgebra.of R x) = iteratedBracket R e x.1 x.2 :=
  FreeLieAlgebra.lift_of_apply _ _

section Representation

variable {Y : Type v}

/-- The square-zero extension records each generator and its derivative. -/
private def shiftPair (x : ℕ × Y) :
    TrivSqZeroExt (FreeAlgebra R (ℕ × Y)) (FreeAlgebra R (ℕ × Y)) :=
  (FreeAlgebra.ι R x, FreeAlgebra.ι R (x.1 + 1, x.2))

private def shiftLift : FreeAlgebra R (ℕ × Y) →ₐ[R]
    TrivSqZeroExt (FreeAlgebra R (ℕ × Y)) (FreeAlgebra R (ℕ × Y)) :=
  FreeAlgebra.lift R (shiftPair R)

private def shift : Module.End R (FreeAlgebra R (ℕ × Y)) :=
  ((TrivSqZeroExt.sndHom (FreeAlgebra R (ℕ × Y)) _).restrictScalars R).comp
    (shiftLift R).toLinearMap

private theorem shiftLift_fst (a : FreeAlgebra R (ℕ × Y)) : (shiftLift R a).fst = a := by
  have h : (TrivSqZeroExt.fstHom R _ _).comp (shiftLift R) =
      AlgHom.id R (FreeAlgebra R (ℕ × Y)) := by
    apply FreeAlgebra.hom_ext
    funext x
    change (shiftLift R (FreeAlgebra.ι R x)).fst = FreeAlgebra.ι R x
    rw [shiftLift, FreeAlgebra.lift_ι_apply]; rfl
  exact DFunLike.congr_fun h a

@[simp] private theorem shift_generator (x : ℕ × Y) :
    shift R (FreeAlgebra.ι R x) = FreeAlgebra.ι R (x.1 + 1, x.2) := by
  change (shiftLift R (FreeAlgebra.ι R x)).snd = _
  rw [shiftLift, FreeAlgebra.lift_ι_apply]; rfl

@[simp] private theorem shift_one : shift R (1 : FreeAlgebra R (ℕ × Y)) = 0 := by
  change (shiftLift R (1 : FreeAlgebra R (ℕ × Y))).snd = 0
  rw [map_one, TrivSqZeroExt.snd_one]

private theorem shift_mul (a b : FreeAlgebra R (ℕ × Y)) :
    shift R (a * b) = a * shift R b + shift R a * b := by
  change (shiftLift R (a * b)).snd = a * (shiftLift R b).snd + (shiftLift R a).snd * b
  rw [map_mul, TrivSqZeroExt.snd_mul, shiftLift_fst, shiftLift_fst, smul_eq_mul, op_smul_eq_mul]

private def leftMul : FreeAlgebra R (ℕ × Y) →ₐ[R]
    Module.End R (FreeAlgebra R (ℕ × Y)) :=
  Algebra.lsmul R R _

@[simp] private theorem leftMul_apply (a b : FreeAlgebra R (ℕ × Y)) :
    leftMul R a b = a * b := rfl

private theorem shift_bracket (a : FreeAlgebra R (ℕ × Y)) :
    ⁅shift R (Y := Y), leftMul R a⁆ = leftMul R (shift R a) := by
  apply LinearMap.ext
  intro b
  change shift R (a * b) - a * shift R b = shift R a * b
  rw [shift_mul, add_comm (a * shift R b), add_sub_cancel_right]

private def act (e : X) : FreeAlgebra R X →ₐ[R]
    Module.End R (FreeAlgebra R (Replacement e)) := by
  classical
  exact FreeAlgebra.lift R fun x =>
    if h : x = e then shift R else leftMul R (FreeAlgebra.ι R (0, ⟨x, h⟩))

@[simp] private theorem act_pivot (e : X) :
    act R e (FreeAlgebra.ι R e) = shift R := by
  classical
  simp [act]

private theorem act_iterated (e : X) (n : ℕ) (y : {x : X // x ≠ e}) :
    act R e (rho R X (iteratedBracket R e n y)) = leftMul R (FreeAlgebra.ι R (n, y)) := by
  classical
  induction n with
  | zero => simp [iteratedBracket, act, y.property]
  | succ n ih =>
    change (act R e).toLieHom (rho R X ⁅FreeLieAlgebra.of R e, iteratedBracket R e n y⁆) = _
    rw [LieHom.map_lie, LieHom.map_lie]
    change ⁅act R e (rho R X (FreeLieAlgebra.of R e)),
      act R e (rho R X (iteratedBracket R e n y))⁆ = _
    rw [rho_of, act_pivot, ih, shift_bracket, shift_generator]

private theorem act_replace (e : X) (z : FreeLieAlgebra R (Replacement e)) :
    act R e (rho R X (replace R e z)) = leftMul R (rho R (Replacement e) z) := by
  have h : (act R e).toLieHom.comp ((rho R X).comp (replace R e)) =
      (leftMul R).toLieHom.comp (rho R (Replacement e)) := by
    apply FreeLieAlgebra.hom_ext
    intro x
    simpa only [LieHom.comp_apply, AlgHom.toLieHom_apply, rho_of, replace_of] using
      act_iterated R e x.1 x.2
  exact DFunLike.congr_fun h z

/-- Evaluating the action at 1 extracts the associative image of the replacement term. -/
private theorem act_sum (e : X) (c : R) (z : FreeLieAlgebra R (Replacement e)) :
    act R e (rho R X (c • FreeLieAlgebra.of R e + replace R e z)) 1 =
      rho R (Replacement e) z := by
  rw [map_add, map_smul, map_add, map_smul, rho_of, act_pivot, act_replace]
  simp

end Representation

/-- Evaluate a labelled bracket tree in the free Lie algebra. -/
private def tree : FreeMagma X → FreeLieAlgebra R X
  | .of x => FreeLieAlgebra.of R x
  | .mul a b => ⁅tree a, tree b⁆

@[simp] private theorem tree_of (x : X) : tree R (.of x) = FreeLieAlgebra.of R x := rfl

@[simp] private theorem tree_mul (a b : FreeMagma X) :
    tree R (a * b) = ⁅tree R a, tree R b⁆ := rfl

private def degree (weight : X → ℕ) : FreeMagma X → ℕ
  | .of x => weight x
  | .mul a b => degree weight a + degree weight b

@[simp] private theorem degree_of (weight : X → ℕ) (x : X) :
    degree weight (.of x) = weight x := rfl

@[simp] private theorem degree_mul (weight : X → ℕ) (a b : FreeMagma X) :
    degree weight (a * b) = degree weight a + degree weight b := rfl

private abbrev leaves (t : FreeMagma X) : ℕ := degree (fun _ => 1) t

private theorem leaves_pos (t : FreeMagma X) : 0 < leaves t := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => simp
  | ih2 a b ha hb => exact Nat.add_pos_left ha _

private def bounded (X : Type v) (n : ℕ) : Submodule R (FreeLieAlgebra R X) :=
  Submodule.span R {z | ∃ t : FreeMagma X, leaves t ≤ n ∧ tree R t = z}

private theorem tree_mem_bounded (t : FreeMagma X) {n : ℕ} (h : leaves t ≤ n) :
    tree R t ∈ bounded R X n :=
  Submodule.subset_span ⟨t, h, rfl⟩

private theorem bounded_mono {n m : ℕ} (h : n ≤ m) : bounded R X n ≤ bounded R X m :=
  Submodule.span_mono (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht.trans h, rfl⟩)

private theorem bracket_mem_bounded {n m : ℕ} {a b : FreeLieAlgebra R X}
    (ha : a ∈ bounded R X n) (hb : b ∈ bounded R X m) :
    ⁅a, b⁆ ∈ bounded R X (n + m) := by
  refine Submodule.span_induction₂ (p := fun a b _ _ => ⁅a, b⁆ ∈ bounded R X (n + m))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    simpa only [tree_mul] using tree_mem_bounded R (s * t) (Nat.add_le_add hs ht)
  · intro b hb
    rw [zero_lie]
    exact Submodule.zero_mem _
  · intro a ha
    rw [lie_zero]
    exact Submodule.zero_mem _
  · intro a₁ a₂ b _ _ _ h₁ h₂
    rw [add_lie]
    exact Submodule.add_mem _ h₁ h₂
  · intro a b₁ b₂ _ _ _ h₁ h₂
    rw [lie_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro c a b _ _ h
    rw [smul_lie]
    exact Submodule.smul_mem _ c h
  · intro c a b _ _ h
    rw [lie_smul]
    exact Submodule.smul_mem _ c h

private theorem ofMagma_mk (t : FreeMagma X) :
    FreeLieAlgebra.mk R (MonoidAlgebra.ofMagma R _ t) = tree R t := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => rfl
  | ih2 a b ha hb =>
    rw [map_mul, map_mul]
    change ⁅FreeLieAlgebra.mk R (MonoidAlgebra.ofMagma R _ a),
      FreeLieAlgebra.mk R (MonoidAlgebra.ofMagma R _ b)⁆ = _
    rw [ha, hb, tree_mul]; rfl

private theorem exists_bound (z : FreeLieAlgebra R X) : ∃ n, z ∈ bounded R X n := by
  obtain ⟨z⟩ := z
  change ∃ n, FreeLieAlgebra.mk R z ∈ bounded R X n
  induction z using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [map_zero]; exact Submodule.zero_mem _⟩
  | add a b ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨n + m, ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (bounded_mono R (Nat.le_add_right n m) hn)
      (bounded_mono R (Nat.le_add_left m n) hm)
  | single t c =>
    refine ⟨leaves t, ?_⟩
    have h : MonoidAlgebra.single t c = c • MonoidAlgebra.ofMagma R _ t := by
      rw [MonoidAlgebra.ofMagma_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, ofMagma_mk]
    exact Submodule.smul_mem _ _ (tree_mem_bounded R t le_rfl)

private theorem bounded_zero (z : FreeLieAlgebra R X) (hz : z ∈ bounded R X 0) : z = 0 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, _⟩ := hz
    exact (Nat.not_lt_zero _ ((leaves_pos t).trans_le ht)).elim
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- The adjoint action of the pivot preserves the number of replacement leaves. -/
private theorem shift_tree (e : X) (t : FreeMagma (Replacement e)) :
    ∃ w ∈ bounded R (Replacement e) (leaves t),
      replace R e w = ⁅FreeLieAlgebra.of R e, replace R e (tree R t)⁆ := by
  induction t using FreeMagma.recOnMul with
  | ih1 x =>
    refine ⟨tree R (.of (x.1 + 1, x.2)), tree_mem_bounded R _ le_rfl, ?_⟩
    simp [iteratedBracket]
  | ih2 a b ha hb =>
    obtain ⟨wa, hwa, ea⟩ := ha
    obtain ⟨wb, hwb, eb⟩ := hb
    refine ⟨⁅wa, tree R b⁆ + ⁅tree R a, wb⁆, ?_, ?_⟩
    · exact Submodule.add_mem _ (bracket_mem_bounded R hwa (tree_mem_bounded R b le_rfl))
        (bracket_mem_bounded R (tree_mem_bounded R a le_rfl) hwb)
    · simp only [tree_mul, map_add, LieHom.map_lie, ea, eb]
      exact (leibniz_lie _ _ _).symm

private theorem shift_bounded (e : X) {n : ℕ} {z : FreeLieAlgebra R (Replacement e)}
    (hz : z ∈ bounded R (Replacement e) n) :
    ∃ w ∈ bounded R (Replacement e) n, replace R e w = ⁅FreeLieAlgebra.of R e, replace R e z⁆ := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    obtain ⟨w, hw, eq⟩ := shift_tree R e t
    exact ⟨w, bounded_mono R ht hw, eq⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨wa, hwa, ea⟩ := ha
    obtain ⟨wb, hwb, eb⟩ := hb
    exact ⟨wa + wb, Submodule.add_mem _ hwa hwb, by simp only [map_add, lie_add, ea, eb]⟩
  | smul c a _ ha =>
    obtain ⟨w, hw, eq⟩ := ha
    exact ⟨c • w, Submodule.smul_mem _ _ hw, by simp only [map_smul, lie_smul, eq]⟩

section Erasure

variable [DecidableEq X]

private def otherWeight (e x : X) : ℕ := if x = e then 0 else 1

private def labels : FreeMagma X → Finset X
  | .of x => {x}
  | .mul a b => labels a ∪ labels b

@[simp] private theorem labels_of (x : X) : labels (FreeMagma.of x) = {x} := rfl

@[simp] private theorem labels_mul (a b : FreeMagma X) :
    labels (a * b) = labels a ∪ labels b := rfl

private theorem labels_nonempty (t : FreeMagma X) : (labels t).Nonempty := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => exact ⟨x, by simp⟩
  | ih2 a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    exact ⟨x, by simp [hx]⟩

private theorem otherWeight_bounds (e : X) (t : FreeMagma X) :
    degree (otherWeight e) t ≤ leaves t ∧
      (e ∈ labels t → degree (otherWeight e) t < leaves t) := by
  induction t using FreeMagma.recOnMul with
  | ih1 x =>
    by_cases h : e = x
    · subst x
      simp [otherWeight]
    · simp [otherWeight, h, Ne.symm h]
  | ih2 a b ha hb =>
    simp only [degree_mul, labels_mul, Finset.mem_union]
    exact ⟨Nat.add_le_add ha.1 hb.1, fun he =>
      he.elim (fun h => Nat.add_lt_add_of_lt_of_le (ha.2 h) hb.1)
        (fun h => Nat.add_lt_add_of_le_of_lt ha.1 (hb.2 h))⟩

/-- Rewrite a tree using a scalar pivot term and a bounded replacement term. -/
private theorem split_tree (e : X) (t : FreeMagma X) :
    ∃ c : R, ∃ w ∈ bounded R (Replacement e) (degree (otherWeight e) t),
      tree R t = c • FreeLieAlgebra.of R e + replace R e w := by
  induction t using FreeMagma.recOnMul with
  | ih1 x =>
    by_cases h : x = e
    · subst x
      exact ⟨1, 0, Submodule.zero_mem _, by simp⟩
    · refine ⟨0, tree R (.of (0, ⟨x, h⟩)), tree_mem_bounded R _ ?_, ?_⟩
      · simp [otherWeight, h]
      · simp [iteratedBracket]
  | ih2 a b ha hb =>
    obtain ⟨c, wa, hwa, ea⟩ := ha
    obtain ⟨d, wb, hwb, eb⟩ := hb
    obtain ⟨sa, hsa, da⟩ := shift_bounded R e hwa
    obtain ⟨sb, hsb, db⟩ := shift_bounded R e hwb
    refine ⟨0, c • sb + (-d) • sa + ⁅wa, wb⁆, ?_, ?_⟩
    · simp only [degree_mul]
      apply Submodule.add_mem _ _ (bracket_mem_bounded R hwa hwb)
      apply Submodule.add_mem
      · exact bounded_mono R (Nat.le_add_left _ _) (Submodule.smul_mem _ c hsb)
      · exact bounded_mono R (Nat.le_add_right _ _) (Submodule.smul_mem _ (-d) hsa)
    · have skew : ⁅replace R e wa, FreeLieAlgebra.of R e⁆ =
          -⁅FreeLieAlgebra.of R e, replace R e wa⁆ := (lie_skew _ _).symm
      simp only [tree_mul, ea, eb, zero_smul, zero_add, map_add, map_smul, LieHom.map_lie,
        add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, skew, da, db, neg_smul, smul_neg,
        map_neg]
      abel

private def kill (s : Finset X) : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X :=
  FreeLieAlgebra.lift R fun x => if x ∈ s then 0 else FreeLieAlgebra.of R x

@[simp] private theorem kill_of (s : Finset X) (x : X) :
    kill R s (FreeLieAlgebra.of R x) = if x ∈ s then 0 else FreeLieAlgebra.of R x :=
  FreeLieAlgebra.lift_of_apply _ _

private theorem kill_tree (s : Finset X) (t : FreeMagma X) :
    kill R s (tree R t) = if Disjoint s (labels t) then tree R t else 0 := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => by_cases hx : x ∈ s <;> simp [hx]
  | ih2 a b ha hb =>
    simp only [tree_mul, labels_mul, LieHom.map_lie, ha, hb, Finset.disjoint_union_right]
    by_cases da : Disjoint s (labels a) <;> by_cases db : Disjoint s (labels b) <;> simp [da, db]

private theorem kill_kernel (s : Finset X) {z : FreeLieAlgebra R X}
    (hz : rho R X z = 0) : rho R X (kill R s z) = 0 := by
  let f := FreeAlgebra.lift R fun x : X => if x ∈ s then 0 else FreeAlgebra.ι R x
  have h : (rho R X).comp (kill R s) = f.toLieHom.comp (rho R X) := by
    apply FreeLieAlgebra.hom_ext
    intro x
    simp only [LieHom.comp_apply, kill_of, rho_of, AlgHom.toLieHom_apply, f, FreeAlgebra.lift_ι_apply]
    by_cases hx : x ∈ s <;> simp [hx]
  change ((rho R X).comp (kill R s)) z = 0
  rw [h]
  simp [hz]

/-- Only trees that contain the erased generator contribute to the difference. -/
private theorem split_difference (e : X) {n : ℕ} {z : FreeLieAlgebra R X}
    (hz : z ∈ bounded R X (n + 1)) :
    ∃ c : R, ∃ w ∈ bounded R (Replacement e) n,
      z - kill R {e} z = c • FreeLieAlgebra.of R e + replace R e w := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, rfl⟩ := hz
    by_cases he : e ∈ labels t
    · obtain ⟨c, w, hw, eq⟩ := split_tree R e t
      have hlt := (otherWeight_bounds e t).2 he
      exact ⟨c, w, bounded_mono R (by omega) hw, by simpa [kill_tree, he] using eq⟩
    · exact ⟨0, 0, Submodule.zero_mem _, by simp [kill_tree, he]⟩
  | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, wa, hwa, ea⟩ := ha
    obtain ⟨d, wb, hwb, eb⟩ := hb
    refine ⟨c + d, wa + wb, Submodule.add_mem _ hwa hwb, ?_⟩
    calc
      a + b - kill R {e} (a + b) = (a - kill R {e} a) + (b - kill R {e} b) := by
        rw [map_add]
        abel
      _ = _ := by rw [ea, eb, add_smul, map_add]; abel
  | smul c a _ ha =>
    obtain ⟨d, w, hw, eq⟩ := ha
    refine ⟨c * d, c • w, Submodule.smul_mem _ _ hw, ?_⟩
    rw [map_smul, ← smul_sub, eq, smul_add, smul_smul, map_smul]

private theorem killed_by_finite_set (z : FreeLieAlgebra R X) :
    ∃ s : Finset X, ∀ t, s ⊆ t → kill R t z = 0 := by
  obtain ⟨n, hz⟩ := exists_bound R z
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, _, rfl⟩ := hz
    refine ⟨labels a, fun s hs => ?_⟩
    obtain ⟨x, hx⟩ := labels_nonempty a
    have hd : ¬ Disjoint s (labels a) := fun h => Finset.disjoint_left.mp h (hs hx) hx
    simp [kill_tree, hd]
  | zero => exact ⟨∅, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨sa, ea⟩ := ha
    obtain ⟨sb, eb⟩ := hb
    refine ⟨sa ∪ sb, fun s hs => ?_⟩
    rw [map_add, ea s (Finset.subset_union_left.trans hs), eb s (Finset.subset_union_right.trans hs),
      add_zero]
  | smul c a _ ha =>
    obtain ⟨sa, ea⟩ := ha
    exact ⟨sa, fun s hs => by rw [map_smul, ea s hs, smul_zero]⟩

/-- Every Lie polynomial is killed by erasing a finite set of generators. -/
private theorem kill_fixed (z : FreeLieAlgebra R X)
    (h : ∀ e : X, kill R {e} z = z) : z = 0 := by
  have fixed : ∀ s : Finset X, kill R s z = z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : kill R (∅ : Finset X) = LieHom.id := by
        apply FreeLieAlgebra.hom_ext
        intro x
        simp
      rw [h0]
      rfl
    | insert e s he ih =>
      have hcomp : kill R (insert e s) = (kill R s).comp (kill R {e}) := by
        apply FreeLieAlgebra.hom_ext
        intro x
        by_cases hxe : x = e <;> by_cases hxs : x ∈ s <;> simp [hxe, hxs]
      rw [hcomp, LieHom.comp_apply, h e, ih]
  obtain ⟨s, hs⟩ := killed_by_finite_set R z
  exact (fixed s).symm.trans (hs s (Finset.Subset.refl s))

end Erasure

private theorem bounded_kernel (n : ℕ) (X : Type v) (z : FreeLieAlgebra R X)
    (hz : z ∈ bounded R X n) (h : rho R X z = 0) : z = 0 := by
  classical
  induction n generalizing X with
  | zero => exact bounded_zero R z hz
  | succ n ih =>
    apply kill_fixed R z
    intro e
    obtain ⟨c, w, hw, eq⟩ := split_difference R e hz
    have hd : rho R X (z - kill R {e} z) = 0 := by
      rw [map_sub, h, kill_kernel R {e} h, sub_zero]
    have hsum : rho R X (c • FreeLieAlgebra.of R e + replace R e w) = 0 := by
      rwa [eq] at hd
    have hw0 : rho R (Replacement e) w = 0 := by
      rw [← act_sum R e c w, hsum, map_zero]
      rfl
    have hwzero := ih _ w hw hw0
    rw [hwzero, map_zero, add_zero] at eq hsum
    -- Evaluation with each original generator set to 1 detects the remaining scalar.
    have hc : c = 0 := by
      let f := FreeAlgebra.lift R fun _ : X => (1 : R)
      have heval := congrArg (fun a => f a) hsum
      simpa [f] using heval
    have hdifference : z - kill R {e} z = 0 := by simpa [hc] using eq
    exact (sub_eq_zero.mp hdifference).symm

private theorem rho_injective (X : Type v) : Function.Injective (rho R X) := by
  intro a b h
  apply sub_eq_zero.mp
  obtain ⟨n, hn⟩ := exists_bound R (a - b)
  exact bounded_kernel R n X (a - b) hn (by rw [map_sub, h, sub_self])

end
end OMA.S_mo_396680

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396680.main) := by
  rintro ⟨R, X, ring, h⟩
  exact h.2 (@OMA.S_mo_396680.rho_injective R ring X)
