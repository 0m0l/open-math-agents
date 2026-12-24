import OMAStatements.S_mo_510578

/-!
# Proof of MathOverflow 510578 (Sets -> Spaces and Sets -> 1-Groupoids colimit shapes)

We show that the semi-simplex category `DeltaInj` (objects `n : ℕ` representing `Fin (n + 1)`,
morphisms strictly increasing maps `Fin (m + 1) ↪o Fin (n + 1)`) is not a disjoint union of
filtered categories, yet preserves all `Set ↪ 1-Groupoids` and `Set ↪ Spaces` colimits:
1. `DeltaInj` is not a coproduct of filtered categories because the two face maps
   `face0, face1 : [0] ⟶ [1]` cannot be coequalized by any strictly increasing map.
2. For every `F : DeltaInj ⥤ Type`, `F.Elements` has simply connected connected components:
   explicit span amalgamation reduces loops to parallel pairs `α, β`, and a block-separated
   iterated amalgamation chain together with an explicit 3-map construction trivializes consecutive
   powers `loopPow α β (m + 2)` and `loopPow α β (m + 3)`, collapsing `α ~ β` in `Π₁(F.Elements)`.
3. For every `F : DeltaInj ⥤ Type`, the unnormalized integral simplicial nerve chain complex
   `C_*(N(F.Elements); ℤ)` is exact in all positive degrees: a recursively constructed universal
   `ℤ`-coequalizer `yN N` of augmentation `1` yields a chain contracting homotopy on every finite
   subcomplex bounded by `N`.
-/

namespace OMA.Mo510578Proof

open OMA.S_mo_510578 CategoryTheory

universe u v

/-! ## Part 0: The semi-simplex category `DeltaInj` -/

/-- The semi-simplex category `Δ_inj` of nonempty finite linear orders and strictly increasing
maps. -/
structure DeltaInj : Type where
  len : ℕ

private abbrev ordRefl (n : ℕ) : Fin n ↪o Fin n :=
  (OrderIso.refl (Fin n)).toOrderEmbedding

instance : SmallCategory DeltaInj where
  Hom m n := Fin (m.len + 1) ↪o Fin (n.len + 1)
  id m := ordRefl (m.len + 1)
  comp f g := f.trans g
  id_comp _ := DFunLike.ext _ _ fun _ => rfl
  comp_id _ := DFunLike.ext _ _ fun _ => rfl
  assoc _ _ _ := DFunLike.ext _ _ fun _ => rfl

private abbrev homEmb {m n : DeltaInj} (f : m ⟶ n) : Fin (m.len + 1) ↪o Fin (n.len + 1) := f

private lemma deltaInj_hom_ext {m n : DeltaInj} {f g : m ⟶ n}
    (h : ∀ x : Fin (m.len + 1), homEmb f x = homEmb g x) : f = g :=
  DFunLike.ext (homEmb f) (homEmb g) h

@[simp]
lemma deltaInj_id_apply (m : DeltaInj) (x : Fin (m.len + 1)) : homEmb (𝟙 m) x = x := rfl

@[simp]
lemma deltaInj_comp_apply {a b c : DeltaInj} (f : a ⟶ b) (g : b ⟶ c) (x : Fin (a.len + 1)) :
    homEmb (f ≫ g) x = homEmb g (homEmb f x) := rfl

/-! ## Part 1: `DeltaInj` is not a disjoint union of filtered categories -/

private def face0 : DeltaInj.mk 0 ⟶ DeltaInj.mk 1 :=
  OrderEmbedding.ofStrictMono (fun _ => (0 : Fin 2))
    (fun a b h => absurd h (by
      have ha : a.val < 1 := a.isLt
      have hb : b.val < 1 := b.isLt
      change ¬ (a.val < b.val); omega))

private def face1 : DeltaInj.mk 0 ⟶ DeltaInj.mk 1 :=
  OrderEmbedding.ofStrictMono (fun _ => (1 : Fin 2))
    (fun a b h => absurd h (by
      have ha : a.val < 1 := a.isLt
      have hb : b.val < 1 := b.isLt
      change ¬ (a.val < b.val); omega))

theorem not_isCoproductOfFiltered_deltaInj : ¬ IsCoproductOfFiltered DeltaInj := by
  intro ⟨_, hcoeq⟩
  obtain ⟨c, h, hEq⟩ := hcoeq face0 face1
  have h01 : homEmb h (0 : Fin 2) < homEmb h (1 : Fin 2) :=
    (homEmb h).strictMono (by decide : (0 : Fin 2) < 1)
  have hval := congrArg (fun f => homEmb f (0 : Fin 1)) hEq
  exact ne_of_lt h01 hval

/-! ## Part 2: General `Zigzag` / `PathRel` lemmas -/

private def zigzagAppend {C : Type u} [Category.{v} C] :
    ∀ {x y z : C}, Zigzag C x y → Zigzag C y z → Zigzag C x z
  | _, _, _, .nil _, q => q
  | _, _, _, .fwd f p, q => .fwd f (zigzagAppend p q)
  | _, _, _, .bwd f p, q => .bwd f (zigzagAppend p q)

private lemma zigzagAppend_nil_right {C : Type u} [Category.{v} C] {x y : C}
    (p : Zigzag C x y) : zigzagAppend p (.nil y) = p := by
  induction p with
  | nil _ => rfl
  | fwd f _ ih => exact congrArg (Zigzag.fwd f) ih
  | bwd f _ ih => exact congrArg (Zigzag.bwd f) ih

private lemma zigzagAppend_assoc {C : Type u} [Category.{v} C] {x y z w : C}
    (p : Zigzag C x y) (q : Zigzag C y z) (r : Zigzag C z w) :
    zigzagAppend (zigzagAppend p q) r = zigzagAppend p (zigzagAppend q r) := by
  induction p with
  | nil _ => rfl
  | fwd f _ ih => exact congrArg (Zigzag.fwd f) (ih q)
  | bwd f _ ih => exact congrArg (Zigzag.bwd f) (ih q)

private lemma pathRel_append_left {C : Type u} [Category.{v} C] {x y z : C}
    {p₁ p₂ : Zigzag C x y} (h : PathRel C p₁ p₂) (q : Zigzag C y z) :
    PathRel C (zigzagAppend p₁ q) (zigzagAppend p₂ q) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm (ih q)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ q) (ih₂ q)
  | fwd_cong f _ ih => exact .fwd_cong f (ih q)
  | bwd_cong f _ ih => exact .bwd_cong f (ih q)
  | id_fwd _ => exact .id_fwd _
  | comp_fwd f g _ => exact .comp_fwd f g _
  | fwd_bwd f _ => exact .fwd_bwd f _
  | bwd_fwd f _ => exact .bwd_fwd f _

private lemma pathRel_append_right {C : Type u} [Category.{v} C] {x y z : C}
    (p : Zigzag C x y) {q₁ q₂ : Zigzag C y z} (h : PathRel C q₁ q₂) :
    PathRel C (zigzagAppend p q₁) (zigzagAppend p q₂) := by
  induction p with
  | nil _ => exact h
  | fwd f _ ih => exact .fwd_cong f (ih h)
  | bwd f _ ih => exact .bwd_cong f (ih h)

private lemma pathRel_bwd_comp {C : Type u} [Category.{v} C] {x y z w : C}
    (f : x ⟶ y) (g : y ⟶ z) (p : Zigzag C x w) :
    PathRel C (.bwd (f ≫ g) p) (.bwd g (.bwd f p)) := by
  have h1 : PathRel C (.bwd g (.bwd f p))
      (.bwd (f ≫ g) (.fwd (f ≫ g) (.bwd g (.bwd f p)))) :=
    .symm (.bwd_fwd (f ≫ g) _)
  have h2 : PathRel C (.fwd (f ≫ g) (.bwd g (.bwd f p)))
      (.fwd f (.fwd g (.bwd g (.bwd f p)))) :=
    .symm (.comp_fwd f g _)
  have h3 : PathRel C (.fwd f (.fwd g (.bwd g (.bwd f p)))) (.fwd f (.bwd f p)) :=
    .fwd_cong f (.fwd_bwd g _)
  have h4 : PathRel C (.fwd f (.bwd f p)) p := .fwd_bwd f p
  exact .symm (.trans h1 (.bwd_cong (f ≫ g) (.trans h2 (.trans h3 h4))))

private lemma pathRel_fwd_eq_of_three_maps {C : Type u} [Category.{v} C] {x y z : C}
    (α β : x ⟶ y) (w₀ w₁ w₂ : y ⟶ z)
    (h01 : α ≫ w₁ = α ≫ w₀) (h12 : β ≫ w₂ = β ≫ w₁) (h02 : α ≫ w₂ = β ≫ w₀) :
    PathRel C (.fwd α (.nil y)) (.fwd β (.nil y)) := by
  have hw01 : PathRel C (.fwd w₀ (.nil z)) (.fwd w₁ (.nil z)) := by
    have ha : PathRel C (.fwd α (.fwd w₀ (.nil z))) (.fwd α (.fwd w₁ (.nil z))) := by
      refine .trans (.comp_fwd α w₀ _) ?_
      rw [← h01]
      exact .symm (.comp_fwd α w₁ _)
    exact .trans (.symm (.bwd_fwd α _)) (.trans (.bwd_cong α ha) (.bwd_fwd α _))
  have hw12 : PathRel C (.fwd w₁ (.nil z)) (.fwd w₂ (.nil z)) := by
    have hb : PathRel C (.fwd β (.fwd w₁ (.nil z))) (.fwd β (.fwd w₂ (.nil z))) := by
      refine .trans (.comp_fwd β w₁ _) ?_
      rw [← h12]
      exact .symm (.comp_fwd β w₂ _)
    exact .trans (.symm (.bwd_fwd β _)) (.trans (.bwd_cong β hb) (.bwd_fwd β _))
  have hw02 : PathRel C (.fwd w₀ (.nil z)) (.fwd w₂ (.nil z)) := .trans hw01 hw12
  have hab : PathRel C (.fwd α (.fwd w₂ (.nil z))) (.fwd β (.fwd w₂ (.nil z))) := by
    refine .trans (.comp_fwd α w₂ _) ?_
    rw [h02]
    exact .trans (.symm (.comp_fwd β w₀ _)) (.fwd_cong β hw02)
  have happ := pathRel_append_left hab (.bwd w₂ (.nil y))
  exact .trans (.symm (.fwd_cong α (.fwd_bwd w₂ _)))
    (.trans happ (.fwd_cong β (.fwd_bwd w₂ _)))

private def loopPow {C : Type u} [Category.{v} C] {x y : C} (α β : x ⟶ y) :
    ℕ → Zigzag C x x
  | 0 => .nil x
  | r + 1 => .fwd α (.bwd β (loopPow α β r))

private lemma pathRel_loopPow_chain {C : Type u} [Category.{v} C] {x y z : C}
    (α β : x ⟶ y) {r : ℕ} (h : Fin (r + 1) → (y ⟶ z))
    (hstep : ∀ t : Fin r, β ≫ h t.castSucc = α ≫ h t.succ)
    (hend : PathRel C (.fwd (α ≫ h 0) (.nil z)) (.fwd (β ≫ h (Fin.last r)) (.nil z))) :
    PathRel C (loopPow α β (r + 1)) (.nil x) := by
  have hbase : ∀ (s : Fin (r + 1)),
      PathRel C (.fwd α (.bwd β (.fwd (β ≫ h s) (.nil z)))) (.fwd (α ≫ h s) (.nil z)) := by
    intro s
    refine .trans (.fwd_cong α (.bwd_cong β (.symm (.comp_fwd β (h s) _)))) ?_
    exact .trans (.fwd_cong α (.bwd_fwd β _)) (.comp_fwd α (h s) _)
  have hwalk : ∀ (k t : ℕ) (hkt : t + k ≤ r),
      PathRel C (zigzagAppend (loopPow α β (k + 1)) (.fwd (β ≫ h ⟨t + k, by omega⟩) (.nil z)))
        (.fwd (α ≫ h ⟨t, by omega⟩) (.nil z)) := by
    intro k
    induction k with
    | zero =>
      intro t hkt
      exact hbase ⟨t, by omega⟩
    | succ k ih =>
      intro t hkt
      have hsub := ih (t + 1) (by omega)
      have hidx : (⟨t + 1 + k, by omega⟩ : Fin (r + 1)) = ⟨t + (k + 1), by omega⟩ :=
        Fin.ext (show t + 1 + k = t + (k + 1) by omega)
      rw [hidx] at hsub
      have h1 : PathRel C
          (zigzagAppend (loopPow α β (k + 2)) (.fwd (β ≫ h ⟨t + (k + 1), by omega⟩) (.nil z)))
          (.fwd α (.bwd β (.fwd (α ≫ h ⟨t + 1, by omega⟩) (.nil z)))) :=
        .fwd_cong α (.bwd_cong β hsub)
      have hst : β ≫ h ⟨t, by omega⟩ = α ≫ h ⟨t + 1, by omega⟩ := hstep ⟨t, by omega⟩
      refine .trans h1 ?_
      rw [← hst]
      exact hbase ⟨t, by omega⟩
  have hfull : PathRel C
      (zigzagAppend (loopPow α β (r + 1)) (.fwd (β ≫ h (Fin.last r)) (.nil z)))
      (.fwd (β ≫ h (Fin.last r)) (.nil z)) := by
    have hw := hwalk r 0 (by omega)
    have hl : (⟨0 + r, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext (show 0 + r = r by omega)
    have h0 : (⟨0, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext rfl
    rw [hl, h0] at hw
    exact .trans hw hend
  have happ := pathRel_append_left hfull (.bwd (β ≫ h (Fin.last r)) (.nil x))
  rw [zigzagAppend_assoc] at happ
  have hlhs : PathRel C (loopPow α β (r + 1))
      (zigzagAppend (loopPow α β (r + 1))
        (.fwd (β ≫ h (Fin.last r)) (.bwd (β ≫ h (Fin.last r)) (.nil x)))) := by
    conv_lhs => rw [← zigzagAppend_nil_right (loopPow α β (r + 1))]
    exact pathRel_append_right _ (.symm (.fwd_bwd _ (.nil x)))
  exact .trans hlhs (.trans happ (.fwd_bwd _ (.nil x)))

private lemma pathRel_fwd_eq_of_loopPow_consec {C : Type u} [Category.{v} C] {x y : C}
    (α β : x ⟶ y) {k : ℕ}
    (hk : PathRel C (loopPow α β k) (.nil x))
    (hk1 : PathRel C (loopPow α β (k + 1)) (.nil x)) :
    PathRel C (.fwd α (.nil y)) (.fwd β (.nil y)) := by
  have hstep : PathRel C (.fwd α (.bwd β (.nil x))) (.nil x) :=
    .trans (.fwd_cong α (.bwd_cong β (.symm hk))) hk1
  have happ := pathRel_append_left hstep (.fwd β (.nil y))
  exact .trans (.symm (.fwd_cong α (.bwd_fwd β (.nil y)))) happ

/-! ## Part 3: Combinatorics of `OrderEmbedding` on `Fin` -/

/-- Recursive step function returning `b i` for the largest `i < k` with `a i ≤ x` (or `0`). -/
private def pushOffset : ∀ (k : ℕ), (Fin k → ℕ) → (Fin k → ℕ) → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, a, b, x =>
      if a (Fin.last k) ≤ x then b (Fin.last k)
      else pushOffset k (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) x

private lemma pushOffset_le {k : ℕ} {a b : Fin k → ℕ} {M : ℕ}
    (hb : ∀ i, b i ≤ M) (x : ℕ) : pushOffset k a b x ≤ M := by
  induction k with
  | zero => exact Nat.zero_le M
  | succ k ih =>
    simp only [pushOffset]
    split_ifs
    · exact hb (Fin.last k)
    · exact ih (fun i => hb i.castSucc)

private lemma pushOffset_mono {k : ℕ} (a : Fin k → ℕ) {b : Fin k → ℕ} (hb : Monotone b) :
    Monotone (pushOffset k a b) := by
  induction k with
  | zero => intro _ _ _; exact le_rfl
  | succ k ih =>
    intro x y hxy
    simp only [pushOffset]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact pushOffset_le (fun i => hb (Fin.le_last i.castSucc)) x
    · exact ih (a ∘ Fin.castSucc) (fun i j hij => hb (Fin.castSucc_le_castSucc_iff.mpr hij)) hxy

private lemma pushOffset_apply_self {k : ℕ} {a b : Fin k → ℕ} (ha : StrictMono a) (i : Fin k) :
    pushOffset k a b (a i) = b i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [pushOffset]
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      have hlt : a j.castSucc < a (Fin.last k) := ha (Fin.castSucc_lt_last j)
      rw [if_neg (by omega)]
      exact ih (fun p q hpq => ha (Fin.castSucc_lt_castSucc_iff.mpr hpq)) j

/-- Explicit span amalgamation of `u : Fin m ↪o Fin n₁` and `v : Fin m ↪o Fin n₂` into
`Fin (n₁ + n₂)`. -/
private def amalgamateFin {m n₁ n₂ : ℕ} (u : Fin m ↪o Fin n₁) (v : Fin m ↪o Fin n₂) :
    (Fin n₁ ↪o Fin (n₁ + n₂)) × (Fin n₂ ↪o Fin (n₁ + n₂)) :=
  let uN : Fin m → ℕ := fun i => (u i).val
  let vN : Fin m → ℕ := fun i => (v i).val
  have hv_mono : Monotone vN := fun _ _ h => v.monotone h
  have hu_mono : Monotone uN := fun _ _ h => u.monotone h
  let w₁ : Fin n₁ ↪o Fin (n₁ + n₂) :=
    OrderEmbedding.ofStrictMono
      (fun x => ⟨x.val + pushOffset m uN vN x.val, by
        have h1 : pushOffset m uN vN x.val ≤ n₂ :=
          pushOffset_le (fun i => Nat.le_of_lt (v i).isLt) x.val
        have h2 : x.val < n₁ := x.isLt
        omega⟩)
      (fun x y hxy => by
        change x.val + pushOffset m uN vN x.val < y.val + pushOffset m uN vN y.val
        have hm := pushOffset_mono uN hv_mono (Nat.le_of_lt hxy)
        have hlt : x.val < y.val := hxy
        omega)
  let w₂ : Fin n₂ ↪o Fin (n₁ + n₂) :=
    OrderEmbedding.ofStrictMono
      (fun y => ⟨pushOffset m vN uN y.val + y.val, by
        have h1 : pushOffset m vN uN y.val ≤ n₁ :=
          pushOffset_le (fun i => Nat.le_of_lt (u i).isLt) y.val
        have h2 : y.val < n₂ := y.isLt
        omega⟩)
      (fun x y hxy => by
        change pushOffset m vN uN x.val + x.val < pushOffset m vN uN y.val + y.val
        have hm := pushOffset_mono vN hu_mono (Nat.le_of_lt hxy)
        have hlt : x.val < y.val := hxy
        omega)
  (w₁, w₂)

private lemma amalgamateFin_comm {m n₁ n₂ : ℕ} (u : Fin m ↪o Fin n₁) (v : Fin m ↪o Fin n₂) :
    u.trans (amalgamateFin u v).1 = v.trans (amalgamateFin u v).2 := by
  refine DFunLike.ext _ _ fun i => Fin.ext ?_
  change (u i).val + pushOffset m (fun j => (u j).val) (fun j => (v j).val) (u i).val =
    pushOffset m (fun j => (v j).val) (fun j => (u j).val) (v i).val + (v i).val
  have hu : StrictMono (fun j => (u j).val) := fun _ _ h => u.strictMono h
  have hv : StrictMono (fun j => (v j).val) := fun _ _ h => v.strictMono h
  rw [pushOffset_apply_self hu i, pushOffset_apply_self hv i]

/-- Span amalgamation directly in `DeltaInj`. -/
private lemma deltaInj_amalgamate {m n₁ n₂ : DeltaInj} (u : m ⟶ n₁) (v : m ⟶ n₂) :
    ∃ (k : DeltaInj) (w₁ : n₁ ⟶ k) (w₂ : n₂ ⟶ k), u ≫ w₁ = v ≫ w₂ := by
  let p := amalgamateFin u v
  refine ⟨⟨n₁.len + n₂.len + 1⟩, ?_, ?_, ?_⟩
  · exact p.1.trans (Fin.castLEOrderEmb (by omega : n₁.len + 1 + (n₂.len + 1) ≤
      n₁.len + n₂.len + 1 + 1))
  · exact p.2.trans (Fin.castLEOrderEmb (by omega : n₁.len + 1 + (n₂.len + 1) ≤
      n₁.len + n₂.len + 1 + 1))
  · have hc := amalgamateFin_comm u v
    refine deltaInj_hom_ext fun i => ?_
    simp only [deltaInj_comp_apply, homEmb, RelEmbedding.trans_apply]
    exact congrArg (Fin.castLEOrderEmb _) (congrArg (fun f => f i) hc)

/-- Iterated `r`-step span amalgamation producing `h : Fin (r + 1) → (Fin n ↪o Fin K)` with
`v.trans (h t.castSucc) = u.trans (h t.succ)`. -/
private def chainAmalg {m n : ℕ} (u v : Fin m ↪o Fin n) :
    ∀ r : ℕ, Σ K : ℕ, (Fin (r + 1) → (Fin n ↪o Fin K))
  | 0 => ⟨n, fun _ => ordRefl n⟩
  | r + 1 =>
      let ⟨K, h⟩ := chainAmalg u v r
      let p := amalgamateFin (v.trans (h (Fin.last r))) u
      ⟨K + n, Fin.lastCases p.2 (fun t => (h t).trans p.1)⟩

private lemma chainAmalg_step {m n : ℕ} (u v : Fin m ↪o Fin n) (r : ℕ) (t : Fin r) :
    v.trans ((chainAmalg u v r).2 t.castSucc) = u.trans ((chainAmalg u v r).2 t.succ) := by
  induction r with
  | zero => exact Fin.elim0 t
  | succ r ih =>
    simp only [chainAmalg]
    refine Fin.lastCases ?_ ?_ t
    · have hcast :
          Fin.lastCases
            (amalgamateFin (v.trans ((chainAmalg u v r).2 (Fin.last r))) u).2
            (fun s => ((chainAmalg u v r).2 s).trans
              (amalgamateFin (v.trans ((chainAmalg u v r).2 (Fin.last r))) u).1)
            (Fin.last r).castSucc =
          ((chainAmalg u v r).2 (Fin.last r)).trans
            (amalgamateFin (v.trans ((chainAmalg u v r).2 (Fin.last r))) u).1 :=
        Fin.lastCases_castSucc (Fin.last r)
      have hsucc : (Fin.last r).succ = Fin.last (r + 1) := Fin.succ_last r
      rw [hcast, hsucc, Fin.lastCases_last]
      exact amalgamateFin_comm (v.trans ((chainAmalg u v r).2 (Fin.last r))) u
    · intro s
      rw [Fin.lastCases_castSucc, ← Fin.castSucc_succ, Fin.lastCases_castSucc]
      have hih := ih s
      refine DFunLike.ext _ _ fun i => ?_
      simp only [RelEmbedding.trans_apply]
      exact congrArg _ (congrArg (fun f => f i) hih)

/-- Single-block 3-map construction when every `u' i < every v' j` (`0 < m`). -/
private lemma three_maps_of_lt {m K : ℕ} (hm : 0 < m) (u' v' : Fin m ↪o Fin K)
    (hsep : ∀ i j : Fin m, u' i < v' j) :
    ∃ (K_fin : ℕ) (w₀ w₁ w₂ : Fin K ↪o Fin K_fin),
      u'.trans w₁ = u'.trans w₀ ∧
      v'.trans w₂ = v'.trans w₁ ∧
      u'.trans w₂ = v'.trans w₀ := by
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) (u' ⟨0, hm⟩).isLt
  let lastM : Fin m := ⟨m - 1, by omega⟩
  let M : ℕ := (u' lastM).val
  have hu_le_M : ∀ i : Fin m, (u' i).val ≤ M := fun i =>
    u'.monotone (show i ≤ lastM by change i.val ≤ m - 1; omega)
  have hM_lt_v : ∀ j : Fin m, M < (v' j).val := fun j => hsep lastM j
  let S : ℕ := K + 2
  let J : ℕ := S * K
  have hSK : K < S := by omega
  have hJ_pos : 0 < J := Nat.mul_pos (by omega) hK
  let uN : Fin m → ℕ := fun i => (u' i).val
  let bN : Fin m → ℕ := fun i => J + S * (v' i).val - (u' i).val
  have hb_mono : Monotone bN := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hv : (v' i).val + 1 ≤ (v' j).val := v'.strictMono hlt
      have hui : (u' i).val < K := (u' i).isLt
      have huj : (u' j).val < K := (u' j).isLt
      have hvi : (v' i).val < K := (v' i).isLt
      have hvj : (v' j).val < K := (v' j).isLt
      change J + S * (v' i).val - (u' i).val ≤ J + S * (v' j).val - (u' j).val
      have hmul : S * (v' i).val + S ≤ S * (v' j).val := by
        calc S * (v' i).val + S = S * ((v' i).val + 1) := by ring
          _ ≤ S * (v' j).val := Nat.mul_le_mul_left S hv
      omega
  have hb_le : ∀ i : Fin m, bN i ≤ J + S * (K - 1) := by
    intro i
    have hvi : (v' i).val ≤ K - 1 := by have := (v' i).isLt; omega
    have hmul : S * (v' i).val ≤ S * (K - 1) := Nat.mul_le_mul_left S hvi
    change J + S * (v' i).val - (u' i).val ≤ J + S * (K - 1)
    omega
  have hS_mul_lt : ∀ x : Fin K, S * x.val < J := by
    intro x
    have hx : x.val + 1 ≤ K := x.isLt
    calc S * x.val < S * (x.val + 1) := by
          have : S * (x.val + 1) = S * x.val + S := by ring
          omega
      _ ≤ S * K := Nat.mul_le_mul_left S hx
  let w₀ : Fin K ↪o Fin (3 * J) :=
    OrderEmbedding.ofStrictMono
      (fun x => ⟨if x.val ≤ M then S * x.val else J + S * x.val, by
        have hlt := hS_mul_lt x
        split_ifs <;> omega⟩)
      (fun x y hxy => by
        change (if x.val ≤ M then S * x.val else J + S * x.val) <
          (if y.val ≤ M then S * y.val else J + S * y.val)
        have hlt : x.val < y.val := hxy
        have hmul : S * x.val < S * y.val := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        have hxJ := hS_mul_lt x
        split_ifs <;> omega)
  let w₁ : Fin K ↪o Fin (3 * J) :=
    OrderEmbedding.ofStrictMono
      (fun x => ⟨if x.val ≤ M then S * x.val else 2 * J + S * x.val, by
        have hlt := hS_mul_lt x
        split_ifs <;> omega⟩)
      (fun x y hxy => by
        change (if x.val ≤ M then S * x.val else 2 * J + S * x.val) <
          (if y.val ≤ M then S * y.val else 2 * J + S * y.val)
        have hlt : x.val < y.val := hxy
        have hmul : S * x.val < S * y.val := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        have hxJ := hS_mul_lt x
        split_ifs <;> omega)
  let w₂ : Fin K ↪o Fin (3 * J) :=
    OrderEmbedding.ofStrictMono
      (fun x => ⟨if x.val ≤ M then x.val + pushOffset m uN bN x.val else 2 * J + S * x.val, by
        have hlt := hS_mul_lt x
        have hpb : pushOffset m uN bN x.val ≤ J + S * (K - 1) := pushOffset_le hb_le x.val
        have hSK1 : S * (K - 1) + S = J := by
          have : (K - 1) + 1 = K := by omega
          calc S * (K - 1) + S = S * ((K - 1) + 1) := by ring
            _ = S * K := by rw [this]
        have hxK : x.val < K := x.isLt
        split_ifs <;> omega⟩)
      (fun x y hxy => by
        change (if x.val ≤ M then x.val + pushOffset m uN bN x.val else 2 * J + S * x.val) <
          (if y.val ≤ M then y.val + pushOffset m uN bN y.val else 2 * J + S * y.val)
        have hlt : x.val < y.val := hxy
        have hmul : S * x.val < S * y.val := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        have hpb : pushOffset m uN bN x.val ≤ J + S * (K - 1) := pushOffset_le hb_le x.val
        have hSK1 : S * (K - 1) + S = J := by
          have : (K - 1) + 1 = K := by omega
          calc S * (K - 1) + S = S * ((K - 1) + 1) := by ring
            _ = S * K := by rw [this]
        have hxK : x.val < K := x.isLt
        have hm := pushOffset_mono uN hb_mono (Nat.le_of_lt hlt)
        split_ifs <;> omega)
  refine ⟨3 * J, w₀, w₁, w₂, ?_, ?_, ?_⟩
  · refine DFunLike.ext _ _ fun i => Fin.ext ?_
    change (if (u' i).val ≤ M then S * (u' i).val else 2 * J + S * (u' i).val) =
      (if (u' i).val ≤ M then S * (u' i).val else J + S * (u' i).val)
    rw [if_pos (hu_le_M i), if_pos (hu_le_M i)]
  · refine DFunLike.ext _ _ fun i => Fin.ext ?_
    change (if (v' i).val ≤ M then (v' i).val + pushOffset m uN bN (v' i).val
        else 2 * J + S * (v' i).val) =
      (if (v' i).val ≤ M then S * (v' i).val else 2 * J + S * (v' i).val)
    have hgt : ¬ ((v' i).val ≤ M) := by have := hM_lt_v i; omega
    rw [if_neg hgt, if_neg hgt]
  · refine DFunLike.ext _ _ fun i => Fin.ext ?_
    change (if (u' i).val ≤ M then (u' i).val + pushOffset m uN bN (u' i).val
        else 2 * J + S * (u' i).val) =
      (if (v' i).val ≤ M then S * (v' i).val else J + S * (v' i).val)
    have hgt : ¬ ((v' i).val ≤ M) := by have := hM_lt_v i; omega
    rw [if_pos (hu_le_M i), if_neg hgt]
    have hu_strict : StrictMono uN := fun _ _ h => u'.strictMono h
    rw [pushOffset_apply_self hu_strict i]
    have hui : (u' i).val < K := (u' i).isLt
    have hKJ : K ≤ J := Nat.le_mul_of_pos_left K (by omega)
    change (u' i).val + (J + S * (v' i).val - (u' i).val) = J + S * (v' i).val
    omega

/-- Ordinal concatenation of two order embeddings on `Fin`. -/
private def finAppendEmb {a b c d : ℕ} (f : Fin a ↪o Fin b) (g : Fin c ↪o Fin d) :
    Fin (a + c) ↪o Fin (b + d) :=
  OrderEmbedding.ofStrictMono
    (fun x =>
      if hx : x.val < a then ⟨(f ⟨x.val, hx⟩).val, by have := (f ⟨x.val, hx⟩).isLt; omega⟩
      else ⟨b + (g ⟨x.val - a, by omega⟩).val, by have := (g ⟨x.val - a, by omega⟩).isLt; omega⟩)
    (fun x y hxy => by
      have hlt : x.val < y.val := hxy
      refine Fin.lt_def.mpr ?_
      dsimp only
      split_ifs with hx hy hy
      · exact f.strictMono (show (⟨x.val, hx⟩ : Fin a) < ⟨y.val, hy⟩ from hlt)
      · dsimp only; have := (f ⟨x.val, hx⟩).isLt; omega
      · omega
      · dsimp only
        have hg : (g ⟨x.val - a, by omega⟩).val < (g ⟨y.val - a, by omega⟩).val :=
          g.strictMono (show (⟨x.val - a, by omega⟩ : Fin c) < ⟨y.val - a, by omega⟩ by
            change x.val - a < y.val - a; omega)
        omega)

private lemma finAppendEmb_apply_lt {a b c d : ℕ} (f : Fin a ↪o Fin b) (g : Fin c ↪o Fin d)
    (x : Fin (a + c)) (hx : x.val < a) :
    (finAppendEmb f g x).val = (f ⟨x.val, hx⟩).val := by
  change (if hx' : x.val < a then (⟨(f ⟨x.val, hx'⟩).val, by
      have := (f ⟨x.val, hx'⟩).isLt; omega⟩ : Fin (b + d))
    else ⟨b + (g ⟨x.val - a, by omega⟩).val, by
      have := (g ⟨x.val - a, by omega⟩).isLt; omega⟩).val = _
  rw [dif_pos hx]

private lemma finAppendEmb_apply_ge {a b c d : ℕ} (f : Fin a ↪o Fin b) (g : Fin c ↪o Fin d)
    (x : Fin (a + c)) (hx : ¬ (x.val < a)) :
    (finAppendEmb f g x).val = b + (g ⟨x.val - a, by omega⟩).val := by
  change (if hx' : x.val < a then (⟨(f ⟨x.val, hx'⟩).val, by
      have := (f ⟨x.val, hx'⟩).isLt; omega⟩ : Fin (b + d))
    else ⟨b + (g ⟨x.val - a, by omega⟩).val, by
      have := (g ⟨x.val - a, by omega⟩).isLt; omega⟩).val = _
  rw [dif_neg hx]

/-- Single-block `<` case (`u 0 < v 0`, no split point, `m ≤ r`). -/
private lemma single_block_lt {m n r : ℕ} (hm : 0 < m) (hr : m ≤ r)
    (u v : Fin m ↪o Fin n) (h0 : u ⟨0, hm⟩ < v ⟨0, hm⟩)
    (hnosplit : ∀ (s : ℕ) (hs1 : 0 < s) (hsm : s < m),
      min (u ⟨s, hsm⟩).val (v ⟨s, hsm⟩).val ≤
        max (u ⟨s - 1, by omega⟩).val (v ⟨s - 1, by omega⟩).val) :
    ∃ (K K_fin : ℕ) (h : Fin (r + 1) → (Fin n ↪o Fin K)) (w₀ w₁ w₂ : Fin K ↪o Fin K_fin),
      (∀ t : Fin r, v.trans (h t.castSucc) = u.trans (h t.succ)) ∧
      (u.trans (h 0)).trans w₁ = (u.trans (h 0)).trans w₀ ∧
      (v.trans (h (Fin.last r))).trans w₂ = (v.trans (h (Fin.last r))).trans w₁ ∧
      (u.trans (h 0)).trans w₂ = (v.trans (h (Fin.last r))).trans w₀ := by
  have hlt_all : ∀ (i : ℕ) (hi : i < m), (u ⟨i, hi⟩).val < (v ⟨i, hi⟩).val := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hns := hnosplit (i + 1) (by omega) hi
      have hv_inc : (v ⟨i, by omega⟩).val < (v ⟨i + 1, hi⟩).val :=
        v.strictMono (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
      have hmax : max (u ⟨i, by omega⟩).val (v ⟨i, by omega⟩).val = (v ⟨i, by omega⟩).val :=
        max_eq_right (Nat.le_of_lt hprev)
      have hmin : min (u ⟨i + 1, hi⟩).val (v ⟨i + 1, hi⟩).val ≤ (v ⟨i, by omega⟩).val := by
        simpa [hmax] using hns
      omega
  have hov : ∀ (i : ℕ) (hi : i + 1 < m), (u ⟨i + 1, hi⟩).val ≤ (v ⟨i, by omega⟩).val := by
    intro i hi
    have hprev := hlt_all i (by omega)
    have hns := hnosplit (i + 1) (by omega) hi
    have hv_inc : (v ⟨i, by omega⟩).val < (v ⟨i + 1, hi⟩).val :=
      v.strictMono (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
    have hmax : max (u ⟨i, by omega⟩).val (v ⟨i, by omega⟩).val = (v ⟨i, by omega⟩).val :=
      max_eq_right (Nat.le_of_lt hprev)
    have hmin : min (u ⟨i + 1, hi⟩).val (v ⟨i + 1, hi⟩).val ≤ (v ⟨i, by omega⟩).val := by
      simpa [hmax] using hns
    omega
  let ch := chainAmalg u v r
  let K := ch.1
  let h := ch.2
  have hstep : ∀ t : Fin r, v.trans (h t.castSucc) = u.trans (h t.succ) := chainAmalg_step u v r
  -- Walk down from `(0, m - 1)` to `(m - 1, 0)` along the chain!
  have hwalk : ∀ (k : ℕ) (hk : k < m),
      h 0 (u ⟨m - 1, by omega⟩) ≤ h ⟨k, by omega⟩ (u ⟨m - 1 - k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0eq : (⟨0, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext rfl
      rw [h0eq]
      exact le_rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have h1 : h ⟨k, by omega⟩ (u ⟨m - 1 - k, by omega⟩) ≤
          h ⟨k, by omega⟩ (v ⟨m - 1 - (k + 1), by omega⟩) := by
        apply (h ⟨k, by omega⟩).monotone
        have hidx : m - 1 - (k + 1) + 1 = m - 1 - k := by omega
        have hov' := hov (m - 1 - (k + 1)) (by omega)
        change (u ⟨m - 1 - k, by omega⟩).val ≤ (v ⟨m - 1 - (k + 1), by omega⟩).val
        have heq : (⟨m - 1 - (k + 1) + 1, by omega⟩ : Fin m) = ⟨m - 1 - k, by omega⟩ :=
          Fin.ext hidx
        rw [← heq]
        exact hov'
      have h2 : h ⟨k, by omega⟩ (v ⟨m - 1 - (k + 1), by omega⟩) =
          h ⟨k + 1, by omega⟩ (u ⟨m - 1 - (k + 1), by omega⟩) :=
        congrArg (fun f => f ⟨m - 1 - (k + 1), by omega⟩) (hstep ⟨k, by omega⟩)
      exact le_trans hprev (h2 ▸ h1)
  have hv0_mono : ∀ (t₁ t₂ : ℕ) (ht₁ : t₁ ≤ t₂) (ht₂ : t₂ ≤ r),
      h ⟨t₁, by omega⟩ (v ⟨0, hm⟩) ≤ h ⟨t₂, by omega⟩ (v ⟨0, hm⟩) := by
    intro t₁ t₂ ht₁
    induction t₂ with
    | zero =>
      intro _
      have : t₁ = 0 := by omega
      subst this
      exact le_rfl
    | succ t₂ ih =>
      intro ht₂
      rcases eq_or_lt_of_le ht₁ with rfl | hlt
      · exact le_rfl
      · have hprev := ih (by omega) (by omega)
        have hst : h ⟨t₂, by omega⟩ (v ⟨0, hm⟩) = h ⟨t₂ + 1, by omega⟩ (u ⟨0, hm⟩) :=
          congrArg (fun f => f ⟨0, hm⟩) (hstep ⟨t₂, by omega⟩)
        have hinc : h ⟨t₂ + 1, by omega⟩ (u ⟨0, hm⟩) < h ⟨t₂ + 1, by omega⟩ (v ⟨0, hm⟩) :=
          (h ⟨t₂ + 1, by omega⟩).strictMono h0
        exact le_trans hprev (le_of_lt (hst ▸ hinc))
  have hsep : ∀ i j : Fin m, (u.trans (h 0)) i < (v.trans (h (Fin.last r))) j := by
    intro i j
    have hi : (u.trans (h 0)) i ≤ h 0 (u ⟨m - 1, by omega⟩) :=
      OrderEmbedding.monotone (u.trans (h 0))
        (show i ≤ ⟨m - 1, by omega⟩ by change i.val ≤ m - 1; omega)
    have hw := hwalk (m - 1) (by omega)
    have hidx0 : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, hm⟩ :=
      Fin.ext (show m - 1 - (m - 1) = 0 by omega)
    rw [hidx0] at hw
    have hmid : h ⟨m - 1, by omega⟩ (u ⟨0, hm⟩) < h ⟨m - 1, by omega⟩ (v ⟨0, hm⟩) :=
      (h ⟨m - 1, by omega⟩).strictMono h0
    have hvm := hv0_mono (m - 1) r (by omega) le_rfl
    have hlast : (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r := Fin.ext rfl
    rw [hlast] at hvm
    have hj : h (Fin.last r) (v ⟨0, hm⟩) ≤ (v.trans (h (Fin.last r))) j :=
      OrderEmbedding.monotone (v.trans (h (Fin.last r))) (show ⟨0, hm⟩ ≤ j from Nat.zero_le _)
    exact lt_of_le_of_lt (le_trans hi hw) (lt_of_lt_of_le hmid (le_trans hvm hj))
  obtain ⟨K_fin, w₀, w₁, w₂, hw01, hw12, hw02⟩ :=
    three_maps_of_lt hm (u.trans (h 0)) (v.trans (h (Fin.last r))) hsep
  exact ⟨K, K_fin, h, w₀, w₁, w₂, hstep, hw01, hw12, hw02⟩

/-- Main combinatorial engine: for any `u, v : Fin m ↪o Fin n` and `r ≥ m`, there exists a
block-separated `r`-step chain `h_0, ..., h_r` together with a 3-map witness `w₀, w₁, w₂`. -/
private lemma exists_chain_and_three_maps :
    ∀ (m n r : ℕ), m ≤ r → ∀ (u v : Fin m ↪o Fin n),
      ∃ (K K_fin : ℕ) (h : Fin (r + 1) → (Fin n ↪o Fin K)) (w₀ w₁ w₂ : Fin K ↪o Fin K_fin),
        (∀ t : Fin r, v.trans (h t.castSucc) = u.trans (h t.succ)) ∧
        (u.trans (h 0)).trans w₁ = (u.trans (h 0)).trans w₀ ∧
        (v.trans (h (Fin.last r))).trans w₂ = (v.trans (h (Fin.last r))).trans w₁ ∧
        (u.trans (h 0)).trans w₂ = (v.trans (h (Fin.last r))).trans w₀ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n r hr u v
    by_cases hm : m = 0
    · subst hm
      refine ⟨n, n, fun _ => ordRefl n, ordRefl n, ordRefl n, ordRefl n, ?_, ?_, ?_, ?_⟩ <;>
        first
        | (intro _; exact DFunLike.ext _ _ fun i => Fin.elim0 i)
        | (exact DFunLike.ext _ _ fun i => Fin.elim0 i)
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      by_cases hsplit : ∃ (s : ℕ) (_ : 0 < s) (hsm : s < m),
          max (u ⟨s - 1, by omega⟩).val (v ⟨s - 1, by omega⟩).val <
            min (u ⟨s, hsm⟩).val (v ⟨s, hsm⟩).val
      · obtain ⟨s, hs1, hsm, hlt_split⟩ := hsplit
        let c : ℕ := max (u ⟨s - 1, by omega⟩).val (v ⟨s - 1, by omega⟩).val + 1
        have hc_le_n : c ≤ n := by
          have : min (u ⟨s, hsm⟩).val (v ⟨s, hsm⟩).val < n :=
            lt_of_le_of_lt (min_le_left _ _) (u ⟨s, hsm⟩).isLt
          omega
        have huL_lt : ∀ i : Fin s, (u ⟨i.val, by omega⟩).val < c := by
          intro i
          have hle : (u ⟨i.val, by omega⟩).val ≤ (u ⟨s - 1, by omega⟩).val :=
            u.monotone (show (⟨i.val, by omega⟩ : Fin m) ≤ ⟨s - 1, by omega⟩ by
              change i.val ≤ s - 1; omega)
          have := le_max_left (u ⟨s - 1, by omega⟩).val (v ⟨s - 1, by omega⟩).val
          omega
        have hvL_lt : ∀ i : Fin s, (v ⟨i.val, by omega⟩).val < c := by
          intro i
          have hle : (v ⟨i.val, by omega⟩).val ≤ (v ⟨s - 1, by omega⟩).val :=
            v.monotone (show (⟨i.val, by omega⟩ : Fin m) ≤ ⟨s - 1, by omega⟩ by
              change i.val ≤ s - 1; omega)
          have := le_max_right (u ⟨s - 1, by omega⟩).val (v ⟨s - 1, by omega⟩).val
          omega
        have huR_ge : ∀ i : Fin (m - s), c ≤ (u ⟨s + i.val, by omega⟩).val := by
          intro i
          have hle : (u ⟨s, hsm⟩).val ≤ (u ⟨s + i.val, by omega⟩).val :=
            u.monotone (show (⟨s, hsm⟩ : Fin m) ≤ ⟨s + i.val, by omega⟩ by
              change s ≤ s + i.val; omega)
          have := min_le_left (u ⟨s, hsm⟩).val (v ⟨s, hsm⟩).val
          omega
        have hvR_ge : ∀ i : Fin (m - s), c ≤ (v ⟨s + i.val, by omega⟩).val := by
          intro i
          have hle : (v ⟨s, hsm⟩).val ≤ (v ⟨s + i.val, by omega⟩).val :=
            v.monotone (show (⟨s, hsm⟩ : Fin m) ≤ ⟨s + i.val, by omega⟩ by
              change s ≤ s + i.val; omega)
          have := min_le_right (u ⟨s, hsm⟩).val (v ⟨s, hsm⟩).val
          omega
        let uL : Fin s ↪o Fin c := OrderEmbedding.ofStrictMono
          (fun i => ⟨(u ⟨i.val, by omega⟩).val, huL_lt i⟩)
          (fun i j hij => u.strictMono
            (show (⟨i.val, by omega⟩ : Fin m) < ⟨j.val, by omega⟩ from hij))
        let vL : Fin s ↪o Fin c := OrderEmbedding.ofStrictMono
          (fun i => ⟨(v ⟨i.val, by omega⟩).val, hvL_lt i⟩)
          (fun i j hij => v.strictMono
            (show (⟨i.val, by omega⟩ : Fin m) < ⟨j.val, by omega⟩ from hij))
        let uR : Fin (m - s) ↪o Fin (n - c) := OrderEmbedding.ofStrictMono
          (fun i => ⟨(u ⟨s + i.val, by omega⟩).val - c, by
            have := (u ⟨s + i.val, by omega⟩).isLt; have := huR_ge i; omega⟩)
          (fun i j hij => by
            have h1 := huR_ge i
            have h2 : (u ⟨s + i.val, by omega⟩).val < (u ⟨s + j.val, by omega⟩).val :=
              u.strictMono (show (⟨s + i.val, by omega⟩ : Fin m) < ⟨s + j.val, by omega⟩ by
                change s + i.val < s + j.val; omega)
            change (u ⟨s + i.val, by omega⟩).val - c < (u ⟨s + j.val, by omega⟩).val - c
            omega)
        let vR : Fin (m - s) ↪o Fin (n - c) := OrderEmbedding.ofStrictMono
          (fun i => ⟨(v ⟨s + i.val, by omega⟩).val - c, by
            have := (v ⟨s + i.val, by omega⟩).isLt; have := hvR_ge i; omega⟩)
          (fun i j hij => by
            have h1 := hvR_ge i
            have h2 : (v ⟨s + i.val, by omega⟩).val < (v ⟨s + j.val, by omega⟩).val :=
              v.strictMono (show (⟨s + i.val, by omega⟩ : Fin m) < ⟨s + j.val, by omega⟩ by
                change s + i.val < s + j.val; omega)
            change (v ⟨s + i.val, by omega⟩).val - c < (v ⟨s + j.val, by omega⟩).val - c
            omega)
        obtain ⟨KL, KL_fin, hL, wL₀, wL₁, wL₂, hLstep, hL01, hL12, hL02⟩ :=
          ih s hsm c r (by omega) uL vL
        obtain ⟨KR, KR_fin, hR, wR₀, wR₁, wR₂, hRstep, hR01, hR12, hR02⟩ :=
          ih (m - s) (by omega) (n - c) r (by omega) uR vR
        let castN : Fin n ↪o Fin (c + (n - c)) :=
          (Fin.castOrderIso (by omega : n = c + (n - c))).toOrderEmbedding
        let h : Fin (r + 1) → (Fin n ↪o Fin (KL + KR)) :=
          fun t => castN.trans (finAppendEmb (hL t) (hR t))
        let w₀ := finAppendEmb wL₀ wR₀
        let w₁ := finAppendEmb wL₁ wR₁
        let w₂ := finAppendEmb wL₂ wR₂
        have hu_apply : ∀ (t : Fin (r + 1)) (i : Fin m),
            (u.trans (h t)) i =
              if hi : i.val < s then
                ⟨((uL.trans (hL t)) ⟨i.val, hi⟩).val, by
                  have := ((uL.trans (hL t)) ⟨i.val, hi⟩).isLt; omega⟩
              else
                ⟨KL + ((uR.trans (hR t)) ⟨i.val - s, by omega⟩).val, by
                  have := ((uR.trans (hR t)) ⟨i.val - s, by omega⟩).isLt; omega⟩ := by
          intro t i
          refine Fin.ext ?_
          by_cases hi : i.val < s
          · have hlt : (castN (u i)).val < c := huL_lt ⟨i.val, hi⟩
            rw [dif_pos hi]
            exact finAppendEmb_apply_lt (hL t) (hR t) (castN (u i)) hlt
          · have hEq : (⟨s + (i.val - s), by omega⟩ : Fin m) = i :=
              Fin.ext (show s + (i.val - s) = i.val by omega)
            have hge : c ≤ (u i).val := by simpa [hEq] using huR_ge ⟨i.val - s, by omega⟩
            have hnot : ¬ ((castN (u i)).val < c) := by
              change ¬ ((u i).val < c); omega
            rw [dif_neg hi]
            change (finAppendEmb (hL t) (hR t) (castN (u i))).val = _
            rw [finAppendEmb_apply_ge (hL t) (hR t) (castN (u i)) hnot]
            change KL + ((hR t) ⟨(u i).val - c, by
              have := (u i).isLt; omega⟩).val =
              KL + ((hR t) ⟨(u ⟨s + (i.val - s), by omega⟩).val - c, by
                have := (u ⟨s + (i.val - s), by omega⟩).isLt
                have := huR_ge ⟨i.val - s, by omega⟩; omega⟩).val
            simp only [hEq]
        have hv_apply : ∀ (t : Fin (r + 1)) (i : Fin m),
            (v.trans (h t)) i =
              if hi : i.val < s then
                ⟨((vL.trans (hL t)) ⟨i.val, hi⟩).val, by
                  have := ((vL.trans (hL t)) ⟨i.val, hi⟩).isLt; omega⟩
              else
                ⟨KL + ((vR.trans (hR t)) ⟨i.val - s, by omega⟩).val, by
                  have := ((vR.trans (hR t)) ⟨i.val - s, by omega⟩).isLt; omega⟩ := by
          intro t i
          refine Fin.ext ?_
          by_cases hi : i.val < s
          · have hlt : (castN (v i)).val < c := hvL_lt ⟨i.val, hi⟩
            rw [dif_pos hi]
            exact finAppendEmb_apply_lt (hL t) (hR t) (castN (v i)) hlt
          · have hEq : (⟨s + (i.val - s), by omega⟩ : Fin m) = i :=
              Fin.ext (show s + (i.val - s) = i.val by omega)
            have hge : c ≤ (v i).val := by simpa [hEq] using hvR_ge ⟨i.val - s, by omega⟩
            have hnot : ¬ ((castN (v i)).val < c) := by
              change ¬ ((v i).val < c); omega
            rw [dif_neg hi]
            change (finAppendEmb (hL t) (hR t) (castN (v i))).val = _
            rw [finAppendEmb_apply_ge (hL t) (hR t) (castN (v i)) hnot]
            change KL + ((hR t) ⟨(v i).val - c, by
              have := (v i).isLt; omega⟩).val =
              KL + ((hR t) ⟨(v ⟨s + (i.val - s), by omega⟩).val - c, by
                have := (v ⟨s + (i.val - s), by omega⟩).isLt
                have := hvR_ge ⟨i.val - s, by omega⟩; omega⟩).val
            simp only [hEq]
        have happend_apply : ∀ (fL : Fin KL ↪o Fin KL_fin) (fR : Fin KR ↪o Fin KR_fin)
            (gL : Fin s ↪o Fin KL) (gR : Fin (m - s) ↪o Fin KR) (i : Fin m),
            finAppendEmb fL fR
              (if hi : i.val < s then
                ⟨(gL ⟨i.val, hi⟩).val, by have := (gL ⟨i.val, hi⟩).isLt; omega⟩
              else ⟨KL + (gR ⟨i.val - s, by omega⟩).val, by
                have := (gR ⟨i.val - s, by omega⟩).isLt; omega⟩) =
            if hi : i.val < s then
              ⟨((gL.trans fL) ⟨i.val, hi⟩).val, by have := ((gL.trans fL) ⟨i.val, hi⟩).isLt; omega⟩
            else
              ⟨KL_fin + ((gR.trans fR) ⟨i.val - s, by omega⟩).val, by
                have := ((gR.trans fR) ⟨i.val - s, by omega⟩).isLt; omega⟩ := by
          intro fL fR gL gR i
          refine Fin.ext ?_
          by_cases hi : i.val < s
          · have hlt := (gL ⟨i.val, hi⟩).isLt
            rw [dif_pos hi, dif_pos hi]
            exact finAppendEmb_apply_lt fL fR _ hlt
          · have hnot : ¬ (KL + (gR ⟨i.val - s, by omega⟩).val < KL) := by omega
            have hsub : KL + (gR ⟨i.val - s, by omega⟩).val - KL =
                (gR ⟨i.val - s, by omega⟩).val := by omega
            rw [dif_neg hi, dif_neg hi]
            rw [finAppendEmb_apply_ge fL fR _ hnot]
            simp only [hsub]
            rfl
        refine ⟨KL + KR, KL_fin + KR_fin, h, w₀, w₁, w₂, ?_, ?_, ?_, ?_⟩
        · intro t
          refine DFunLike.ext _ _ fun i => ?_
          rw [hv_apply, hu_apply]
          by_cases hi : i.val < s
          · simp only [dif_pos hi]
            exact Fin.ext (congrArg (fun f => (f ⟨i.val, hi⟩).val) (hLstep t))
          · simp only [dif_neg hi]
            have hRval := congrArg (fun f => (f ⟨i.val - s, by omega⟩).val) (hRstep t)
            exact Fin.ext (congrArg (KL + ·) hRval)
        · refine DFunLike.ext _ _ fun i => ?_
          change finAppendEmb wL₁ wR₁ ((u.trans (h 0)) i) =
            finAppendEmb wL₀ wR₀ ((u.trans (h 0)) i)
          rw [hu_apply, happend_apply, happend_apply]
          by_cases hi : i.val < s
          · simp only [dif_pos hi]
            exact Fin.ext (congrArg (fun f => (f ⟨i.val, hi⟩).val) hL01)
          · simp only [dif_neg hi]
            have hRval := congrArg (fun f => (f ⟨i.val - s, by omega⟩).val) hR01
            exact Fin.ext (congrArg (KL_fin + ·) hRval)
        · refine DFunLike.ext _ _ fun i => ?_
          change finAppendEmb wL₂ wR₂ ((v.trans (h (Fin.last r))) i) =
            finAppendEmb wL₁ wR₁ ((v.trans (h (Fin.last r))) i)
          rw [hv_apply, happend_apply, happend_apply]
          by_cases hi : i.val < s
          · simp only [dif_pos hi]
            exact Fin.ext (congrArg (fun f => (f ⟨i.val, hi⟩).val) hL12)
          · simp only [dif_neg hi]
            have hRval := congrArg (fun f => (f ⟨i.val - s, by omega⟩).val) hR12
            exact Fin.ext (congrArg (KL_fin + ·) hRval)
        · refine DFunLike.ext _ _ fun i => ?_
          change finAppendEmb wL₂ wR₂ ((u.trans (h 0)) i) =
            finAppendEmb wL₀ wR₀ ((v.trans (h (Fin.last r))) i)
          rw [hu_apply, hv_apply, happend_apply, happend_apply]
          by_cases hi : i.val < s
          · simp only [dif_pos hi]
            exact Fin.ext (congrArg (fun f => (f ⟨i.val, hi⟩).val) hL02)
          · simp only [dif_neg hi]
            have hRval := congrArg (fun f => (f ⟨i.val - s, by omega⟩).val) hR02
            exact Fin.ext (congrArg (KL_fin + ·) hRval)
      · -- Single overlap block: no split point exists.
        have hnosplit : ∀ (s : ℕ) (hs1 : 0 < s) (hsm : s < m),
            min (u ⟨s, hsm⟩).val (v ⟨s, hsm⟩).val ≤
              max (u ⟨s - 1, by omega⟩).val (v ⟨s - 1, by omega⟩).val := by
          intro s hs1 hsm
          by_contra hlt
          exact hsplit ⟨s, hs1, hsm, by omega⟩
        rcases lt_trichotomy (u ⟨0, hm_pos⟩) (v ⟨0, hm_pos⟩) with hlt | heq | hgt
        · exact single_block_lt hm_pos hr u v hlt hnosplit
        · -- `u 0 = v 0` forces `m = 1`, hence `u = v`.
          have hm1 : m = 1 := by
            by_contra hne
            have h1lt : 1 < m := by omega
            have hns := hnosplit 1 (by omega) h1lt
            have h1m1 : (⟨1 - 1, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ := Fin.ext rfl
            rw [h1m1] at hns
            have hu1 : (u ⟨0, hm_pos⟩).val < (u ⟨1, h1lt⟩).val :=
              u.strictMono (show (⟨0, hm_pos⟩ : Fin m) < ⟨1, h1lt⟩ by change 0 < 1; omega)
            have hv1 : (v ⟨0, hm_pos⟩).val < (v ⟨1, h1lt⟩).val :=
              v.strictMono (show (⟨0, hm_pos⟩ : Fin m) < ⟨1, h1lt⟩ by change 0 < 1; omega)
            have h0v : (u ⟨0, hm_pos⟩).val = (v ⟨0, hm_pos⟩).val := congrArg Fin.val heq
            omega
          have huv : u = v := by
            refine DFunLike.ext _ _ fun i => ?_
            have hi0 : i = ⟨0, hm_pos⟩ := Fin.ext (by omega)
            rw [hi0, heq]
          subst huv
          refine ⟨n, n, fun _ => ordRefl n, ordRefl n, ordRefl n, ordRefl n, ?_, rfl, rfl, rfl⟩
          intro _; rfl
        · -- `v 0 < u 0`: apply `single_block_lt` to `(v, u)` and reverse the chain & 3 maps!
          have hnosplit_swap : ∀ (s : ℕ) (hs1 : 0 < s) (hsm : s < m),
              min (v ⟨s, hsm⟩).val (u ⟨s, hsm⟩).val ≤
                max (v ⟨s - 1, by omega⟩).val (u ⟨s - 1, by omega⟩).val := by
            intro s hs1 hsm
            rw [min_comm, max_comm]
            exact hnosplit s hs1 hsm
          obtain ⟨K, K_fin, h', w₀', w₁', w₂', hstep', hw01', hw12', hw02'⟩ :=
            single_block_lt hm_pos hr v u hgt hnosplit_swap
          refine ⟨K, K_fin, fun t => h' t.rev, w₂', w₁', w₀', ?_, ?_, ?_, ?_⟩
          · intro t
            dsimp only
            rw [Fin.rev_castSucc, Fin.rev_succ]
            exact (hstep' t.rev).symm
          · dsimp only
            simp only [Fin.rev_zero]
            exact hw12'.symm
          · dsimp only
            simp only [Fin.rev_last]
            exact hw01'.symm
          · dsimp only
            simp only [Fin.rev_zero, Fin.rev_last]
            exact hw02'.symm

/-! ## Part 4: Simply connectedness of `F.Elements` (`PreservesSetColimGrpd DeltaInj`) -/

private lemma elements_amalgamate (F : DeltaInj ⥤ Type) {z x y : F.Elements}
    (f : z ⟶ x) (g : z ⟶ y) :
    ∃ (q : F.Elements) (w₁ : x ⟶ q) (w₂ : y ⟶ q), f ≫ w₁ = g ≫ w₂ := by
  obtain ⟨k, u₁, u₂, hcomm⟩ := deltaInj_amalgamate f.val g.val
  let q : F.Elements := ⟨k, F.map u₁ x.2⟩
  have hq2 : F.map u₂ y.2 = q.2 := by
    change F.map u₂ y.2 = F.map u₁ x.2
    rw [← f.property, ← g.property]
    have hf : F.map u₁ (F.map f.val z.2) = F.map (f.val ≫ u₁) z.2 := by
      simp [F.map_comp]
    have hg : F.map u₂ (F.map g.val z.2) = F.map (g.val ≫ u₂) z.2 := by
      simp [F.map_comp]
    rw [hf, hg, hcomm]
  refine ⟨q, ⟨u₁, rfl⟩, ⟨u₂, hq2⟩, Subtype.ext hcomm⟩

private lemma zigzag_to_cospan (F : DeltaInj ⥤ Type) {x y : F.Elements}
    (p : Zigzag F.Elements x y) :
    ∃ (z : F.Elements) (f : x ⟶ z) (g : y ⟶ z),
      PathRel F.Elements p (.fwd f (.bwd g (.nil y))) := by
  induction p with
  | nil x =>
    refine ⟨x, 𝟙 x, 𝟙 x, ?_⟩
    exact .symm (.fwd_bwd (𝟙 x) (.nil x))
  | fwd a p ih =>
    obtain ⟨z, f, g, hp⟩ := ih
    refine ⟨z, a ≫ f, g, ?_⟩
    exact .trans (.fwd_cong a hp) (.comp_fwd a f _)
  | bwd a p ih =>
    obtain ⟨z, f, g, hp⟩ := ih
    obtain ⟨q, w₁, w₂, hcomm⟩ := elements_amalgamate F a f
    refine ⟨q, w₁, g ≫ w₂, ?_⟩
    have h1 : PathRel F.Elements (.bwd a p) (.bwd a (.fwd f (.bwd g (.nil _)))) :=
      .bwd_cong a hp
    have h2 : PathRel F.Elements (.fwd w₁ (.bwd (g ≫ w₂) (.nil _)))
        (.fwd w₁ (.bwd w₂ (.bwd g (.nil _)))) :=
      .fwd_cong w₁ (pathRel_bwd_comp g w₂ (.nil _))
    have h3 : PathRel F.Elements (.bwd a (.fwd f (.bwd g (.nil _))))
        (.fwd w₁ (.bwd w₂ (.bwd g (.nil _)))) := by
      have ha1 : PathRel F.Elements (.bwd a (.fwd a (.fwd w₁ (.bwd w₂ (.bwd g (.nil _))))))
          (.fwd w₁ (.bwd w₂ (.bwd g (.nil _)))) :=
        .bwd_fwd a _
      have ha2 : PathRel F.Elements (.fwd a (.fwd w₁ (.bwd w₂ (.bwd g (.nil _)))))
          (.fwd f (.fwd w₂ (.bwd w₂ (.bwd g (.nil _))))) := by
        refine .trans (.comp_fwd a w₁ _) ?_
        rw [hcomm]
        exact .symm (.comp_fwd f w₂ _)
      have ha3 : PathRel F.Elements (.fwd f (.fwd w₂ (.bwd w₂ (.bwd g (.nil _)))))
          (.fwd f (.bwd g (.nil _))) :=
        .fwd_cong f (.fwd_bwd w₂ _)
      exact .symm (.trans (.symm ha1) (.bwd_cong a (.trans ha2 ha3)))
    exact .trans h1 (.trans h3 (.symm h2))

private lemma elements_loopPow_trivial (F : DeltaInj ⥤ Type) {x y : F.Elements}
    (α β : x ⟶ y) (r : ℕ) (hr : x.1.len + 1 ≤ r) :
    PathRel F.Elements (loopPow α β (r + 1)) (.nil x) := by
  obtain ⟨K, K_fin, h, w₀, w₁, w₂, hstep, hw01, hw12, hw02⟩ :=
    exists_chain_and_three_maps (x.1.len + 1) (y.1.len + 1) r hr α.val β.val
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) (h 0 (0 : Fin (y.1.len + 1))).isLt
  have hKfin : 0 < K_fin := Nat.lt_of_le_of_lt (Nat.zero_le _) (w₀ ⟨0, hK⟩).isLt
  let kObj : DeltaInj := ⟨K - 1⟩
  let kFinObj : DeltaInj := ⟨K_fin - 1⟩
  let castK : Fin K ↪o Fin (kObj.len + 1) :=
    (Fin.castOrderIso (show K = K - 1 + 1 by omega)).toOrderEmbedding
  let castK_inv : Fin (kObj.len + 1) ↪o Fin K :=
    (Fin.castOrderIso (show K - 1 + 1 = K by omega)).toOrderEmbedding
  let castKfin : Fin K_fin ↪o Fin (kFinObj.len + 1) :=
    (Fin.castOrderIso (show K_fin = K_fin - 1 + 1 by omega)).toOrderEmbedding
  let hD : Fin (r + 1) → (y.1 ⟶ kObj) := fun t => (h t).trans castK
  let wD₀ : kObj ⟶ kFinObj := (castK_inv.trans w₀).trans castKfin
  let wD₁ : kObj ⟶ kFinObj := (castK_inv.trans w₁).trans castKfin
  let wD₂ : kObj ⟶ kFinObj := (castK_inv.trans w₂).trans castKfin
  have hcancel : ∀ (f : Fin (x.1.len + 1) ↪o Fin K) (w : Fin K ↪o Fin K_fin),
      (f.trans castK).trans ((castK_inv.trans w).trans castKfin) =
        (f.trans w).trans castKfin := by
    intro f w
    refine DFunLike.ext _ _ fun i => Fin.ext rfl
  have hstepD : ∀ t : Fin r, β.val ≫ hD t.castSucc = α.val ≫ hD t.succ := by
    intro t
    refine deltaInj_hom_ext fun i => ?_
    simp only [deltaInj_comp_apply, homEmb, hD, RelEmbedding.trans_apply]
    exact congrArg castK (congrArg (fun f => f i) (hstep t))
  have hw01D : (α.val ≫ hD 0) ≫ wD₁ = (α.val ≫ hD 0) ≫ wD₀ := by
    change ((α.val.trans (h 0)).trans castK).trans ((castK_inv.trans w₁).trans castKfin) =
      ((α.val.trans (h 0)).trans castK).trans ((castK_inv.trans w₀).trans castKfin)
    rw [hcancel, hcancel, hw01]
  have hw12D : (β.val ≫ hD (Fin.last r)) ≫ wD₂ = (β.val ≫ hD (Fin.last r)) ≫ wD₁ := by
    change ((β.val.trans (h (Fin.last r))).trans castK).trans
        ((castK_inv.trans w₂).trans castKfin) =
      ((β.val.trans (h (Fin.last r))).trans castK).trans
        ((castK_inv.trans w₁).trans castKfin)
    rw [hcancel, hcancel, hw12]
  have hw02D : (α.val ≫ hD 0) ≫ wD₂ = (β.val ≫ hD (Fin.last r)) ≫ wD₀ := by
    change ((α.val.trans (h 0)).trans castK).trans ((castK_inv.trans w₂).trans castKfin) =
      ((β.val.trans (h (Fin.last r))).trans castK).trans ((castK_inv.trans w₀).trans castKfin)
    rw [hcancel, hcancel, hw02]
  -- Lift `hD` to `F.Elements`!
  let z : F.Elements := ⟨kObj, F.map (hD 0) y.2⟩
  have hD_map : ∀ t : Fin (r + 1), F.map (hD t) y.2 = z.2 := by
    intro t
    rcases t with ⟨tval, ht⟩
    induction tval with
    | zero => rfl
    | succ tval ih =>
      have hprev := ih (by omega)
      have hst : β.val ≫ hD ⟨tval, by omega⟩ = α.val ≫ hD ⟨tval + 1, ht⟩ := hstepD ⟨tval, by omega⟩
      have hα : F.map (hD ⟨tval + 1, ht⟩) y.2 = F.map (α.val ≫ hD ⟨tval + 1, ht⟩) x.2 := by
        calc F.map (hD ⟨tval + 1, ht⟩) y.2
            = F.map (hD ⟨tval + 1, ht⟩) (F.map α.val x.2) := by rw [α.property]
          _ = F.map (α.val ≫ hD ⟨tval + 1, ht⟩) x.2 := by simp [F.map_comp]
      have hβ : F.map (hD ⟨tval, by omega⟩) y.2 = F.map (β.val ≫ hD ⟨tval, by omega⟩) x.2 := by
        calc F.map (hD ⟨tval, by omega⟩) y.2
            = F.map (hD ⟨tval, by omega⟩) (F.map β.val x.2) := by rw [β.property]
          _ = F.map (β.val ≫ hD ⟨tval, by omega⟩) x.2 := by simp [F.map_comp]
      rw [hα, ← hst, ← hβ, hprev]
  let hE : Fin (r + 1) → (y ⟶ z) := fun t => ⟨hD t, hD_map t⟩
  have hstepE : ∀ t : Fin r, β ≫ hE t.castSucc = α ≫ hE t.succ := fun t => Subtype.ext (hstepD t)
  -- Lift `wD₀, wD₁, wD₂` to `F.Elements`!
  let α' : x ⟶ z := α ≫ hE 0
  let β' : x ⟶ z := β ≫ hE (Fin.last r)
  let q : F.Elements := ⟨kFinObj, F.map wD₀ z.2⟩
  have hw1_map : F.map wD₁ z.2 = q.2 := by
    calc F.map wD₁ z.2
        = F.map wD₁ (F.map α'.val x.2) := by rw [α'.property]
      _ = F.map ((α.val ≫ hD 0) ≫ wD₁) x.2 := by simp [α', hE, F.map_comp]
      _ = F.map ((α.val ≫ hD 0) ≫ wD₀) x.2 := by rw [hw01D]
      _ = F.map wD₀ (F.map α'.val x.2) := by simp [α', hE, F.map_comp]
      _ = q.2 := by rw [α'.property]
  have hw2_map : F.map wD₂ z.2 = q.2 := by
    calc F.map wD₂ z.2
        = F.map wD₂ (F.map β'.val x.2) := by rw [β'.property]
      _ = F.map ((β.val ≫ hD (Fin.last r)) ≫ wD₂) x.2 := by simp [β', hE, F.map_comp]
      _ = F.map ((β.val ≫ hD (Fin.last r)) ≫ wD₁) x.2 := by rw [hw12D]
      _ = F.map wD₁ (F.map β'.val x.2) := by simp [β', hE, F.map_comp]
      _ = F.map wD₁ z.2 := by rw [β'.property]
      _ = q.2 := hw1_map
  let wE₀ : z ⟶ q := ⟨wD₀, rfl⟩
  let wE₁ : z ⟶ q := ⟨wD₁, hw1_map⟩
  let wE₂ : z ⟶ q := ⟨wD₂, hw2_map⟩
  have hend : PathRel F.Elements (.fwd α' (.nil z)) (.fwd β' (.nil z)) :=
    pathRel_fwd_eq_of_three_maps α' β' wE₀ wE₁ wE₂
      (Subtype.ext hw01D) (Subtype.ext hw12D) (Subtype.ext hw02D)
  exact pathRel_loopPow_chain α β hE hstepE hend

theorem preservesSetColimGrpd_deltaInj : PreservesSetColimGrpd DeltaInj := by
  intro F x p
  obtain ⟨y, α, β, hp⟩ := zigzag_to_cospan F p
  have h1 := elements_loopPow_trivial F α β (x.1.len + 1) le_rfl
  have h2 := elements_loopPow_trivial F α β (x.1.len + 2) (by omega)
  have hαβ : PathRel F.Elements (.fwd α (.nil y)) (.fwd β (.nil y)) :=
    pathRel_fwd_eq_of_loopPow_consec α β h1 h2
  have happ := pathRel_append_left hαβ (.bwd β (.nil x))
  exact .trans hp (.trans happ (.fwd_bwd β (.nil x)))

/-! ## Part 5: Recursive universal `ℤ`-coequalizer `W n p` on `List ℕ →₀ ℤ` -/

private def Kseq : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * Kseq n + 2

private def joinList (n : ℕ) (s t : List ℕ) : List ℕ :=
  s ++ t.map (· + (Kseq n + 2))

private def joinMidList (n : ℕ) (s t : List ℕ) : List ℕ :=
  s ++ ((Kseq n + 1) :: t.map (· + (Kseq n + 2)))

private noncomputable def bilinearMap {α β γ : Type*} (op : α → β → γ)
    (x : α →₀ ℤ) (y : β →₀ ℤ) : γ →₀ ℤ :=
  x.sum fun a ca => y.sum fun b cb => Finsupp.single (op a b) (ca * cb)

private noncomputable def chainAug {α : Type*} (z : α →₀ ℤ) : ℤ :=
  z.sum fun _ c => c

private lemma chainAug_zero {α : Type*} : chainAug (0 : α →₀ ℤ) = 0 := by
  simp [chainAug]

private lemma chainAug_single {α : Type*} (a : α) (c : ℤ) :
    chainAug (Finsupp.single a c) = c := by
  simp [chainAug]

private lemma chainAug_add {α : Type*} (x y : α →₀ ℤ) :
    chainAug (x + y) = chainAug x + chainAug y := by
  simp [chainAug, Finsupp.sum_add_index']

private lemma chainAug_sub {α : Type*} (x y : α →₀ ℤ) :
    chainAug (x - y) = chainAug x - chainAug y := by
  have h : x - y + y = x := sub_add_cancel x y
  have := congrArg chainAug h
  rw [chainAug_add] at this
  omega

private lemma chainAug_sum {α ι : Type*} (s : Finset ι) (f : ι → (α →₀ ℤ)) :
    chainAug (∑ i ∈ s, f i) = ∑ i ∈ s, chainAug (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chainAug_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, chainAug_add, ih]

private lemma chainAug_bilinearMap {α β γ : Type*} (op : α → β → γ)
    (x : α →₀ ℤ) (y : β →₀ ℤ) :
    chainAug (bilinearMap op x y) = chainAug x * chainAug y := by
  classical
  unfold bilinearMap
  simp only [Finsupp.sum, chainAug_sum, chainAug_single, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

private lemma mapDomain_bilinearMap {α β γ δ : Type*} (f : γ → δ) (op : α → β → γ)
    (x : α →₀ ℤ) (y : β →₀ ℤ) :
    (bilinearMap op x y).mapDomain f = bilinearMap (fun a b => f (op a b)) x y := by
  classical
  unfold bilinearMap
  simp only [Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]

private lemma bilinearMap_congr_support {α β γ : Type*} {op₁ op₂ : α → β → γ}
    {x : α →₀ ℤ} {y : β →₀ ℤ}
    (h : ∀ a ∈ x.support, ∀ b ∈ y.support, op₁ a b = op₂ a b) :
    bilinearMap op₁ x y = bilinearMap op₂ x y := by
  classical
  unfold bilinearMap
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [h a ha b hb]

private lemma bilinearMap_mapDomain_left {α α' β γ : Type*} (f : α → α') (op : α' → β → γ)
    (x : α →₀ ℤ) (y : β →₀ ℤ) :
    bilinearMap (fun a b => op (f a) b) x y = bilinearMap op (x.mapDomain f) y := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp [bilinearMap]
  | add x₁ x₂ ih₁ ih₂ =>
    have hL : ∀ u v : α →₀ ℤ,
        bilinearMap (fun a b => op (f a) b) (u + v) y =
          bilinearMap (fun a b => op (f a) b) u y + bilinearMap (fun a b => op (f a) b) v y := by
      intro u v
      unfold bilinearMap
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        simp only [Finsupp.sum, ← Finset.sum_add_distrib, add_mul, Finsupp.single_add])]
    have hR : ∀ u v : α' →₀ ℤ,
        bilinearMap op (u + v) y = bilinearMap op u y + bilinearMap op v y := by
      intro u v
      unfold bilinearMap
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        simp only [Finsupp.sum, ← Finset.sum_add_distrib, add_mul, Finsupp.single_add])]
    rw [hL, Finsupp.mapDomain_add, hR, ih₁, ih₂]
  | single a c =>
    rw [Finsupp.mapDomain_single]
    unfold bilinearMap
    simp [Finsupp.sum_single_index]

private lemma bilinearMap_mapDomain_right {α β β' γ : Type*} (g : β → β') (op : α → β' → γ)
    (x : α →₀ ℤ) (y : β →₀ ℤ) :
    bilinearMap (fun a b => op a (g b)) x y = bilinearMap op x (y.mapDomain g) := by
  classical
  induction y using Finsupp.induction_linear with
  | zero => simp [bilinearMap]
  | add y₁ y₂ ih₁ ih₂ =>
    have hL : ∀ u v : β →₀ ℤ,
        bilinearMap (fun a b => op a (g b)) x (u + v) =
          bilinearMap (fun a b => op a (g b)) x u + bilinearMap (fun a b => op a (g b)) x v := by
      intro u v
      unfold bilinearMap
      simp only [Finsupp.sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change ((u + v).sum fun b cb => Finsupp.single (op a (g b)) (x a * cb)) = _
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [mul_add, Finsupp.single_add])]
      rfl
    have hR : ∀ u v : β' →₀ ℤ,
        bilinearMap op x (u + v) = bilinearMap op x u + bilinearMap op x v := by
      intro u v
      unfold bilinearMap
      simp only [Finsupp.sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change ((u + v).sum fun b cb => Finsupp.single (op a b) (x a * cb)) = _
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
        rw [mul_add, Finsupp.single_add])]
      rfl
    rw [hL, Finsupp.mapDomain_add, hR, ih₁, ih₂]
  | single b c =>
    rw [Finsupp.mapDomain_single]
    unfold bilinearMap
    simp [Finsupp.sum_single_index]

private lemma mem_support_bilinearMap {α β γ : Type*} {op : α → β → γ}
    {x : α →₀ ℤ} {y : β →₀ ℤ} {c : γ} (hc : c ∈ (bilinearMap op x y).support) :
    ∃ a ∈ x.support, ∃ b ∈ y.support, c = op a b := by
  classical
  unfold bilinearMap at hc
  simp only [Finsupp.sum] at hc
  have h1 := Finsupp.mem_support_iff.mp hc
  by_contra hall
  apply h1
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have hne : op a b ≠ c := fun h => hall ⟨a, ha, b, hb, h.symm⟩
  exact Finsupp.single_eq_of_ne hne.symm

private lemma mem_support_finsetSum_aux {α ι : Type*} {s : Finset ι} {f : ι → (α →₀ ℤ)} {a : α}
    (ha : a ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, a ∈ (f i).support := by
  have hne := Finsupp.mem_support_iff.mp ha
  by_contra hall
  apply hne
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_contra hfi
  exact hall ⟨i, hi, Finsupp.mem_support_iff.mpr hfi⟩

/-- Recursive universal `ℤ`-coequalizer chains `W n p` on strictly increasing lists of length `p`
with entries `≤ Kseq n`. -/
private noncomputable def W : ℕ → ℕ → (List ℕ →₀ ℤ)
  | 0, 0 => Finsupp.single [] 1
  | 0, 1 => Finsupp.single [0] 1
  | 0, _ + 2 => 0
  | _ + 1, 0 => Finsupp.single [] 1
  | n + 1, p + 1 =>
      (∑ q ∈ Finset.range (p + 1), bilinearMap (joinMidList n) (W n q) (W n (p - q))) -
      (∑ q ∈ Finset.Ico 1 (p + 1), bilinearMap (joinList n) (W n q) (W n (p + 1 - q)))

private def ValidList (K p : ℕ) (l : List ℕ) : Prop :=
  l.length = p ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, x ≤ K

private lemma validList_joinList {n p q : ℕ} {s t : List ℕ}
    (hs : ValidList (Kseq n) p s) (ht : ValidList (Kseq n) q t) :
    ValidList (Kseq (n + 1)) (p + q) (joinList n s t) := by
  rcases hs with ⟨hsl, hsp, hsb⟩
  rcases ht with ⟨htl, htp, htb⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [joinList, hsl, htl]
  · rw [joinList, List.pairwise_append]
    refine ⟨hsp, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact htp.imp fun h => by omega
    · intro x hx y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨z, _, rfl⟩
      have := hsb x hx
      omega
  · intro x hx
    rw [joinList, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨z, hz, rfl⟩
    · have := hsb x hx; simp only [Kseq]; omega
    · have := htb z hz; simp only [Kseq]; omega

private lemma validList_joinMidList {n p q : ℕ} {s t : List ℕ}
    (hs : ValidList (Kseq n) p s) (ht : ValidList (Kseq n) q t) :
    ValidList (Kseq (n + 1)) (p + 1 + q) (joinMidList n s t) := by
  rcases hs with ⟨hsl, hsp, hsb⟩
  rcases ht with ⟨htl, htp, htb⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [joinMidList, hsl, htl]; omega
  · rw [joinMidList, List.pairwise_append]
    refine ⟨hsp, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨z, _, rfl⟩
        omega
      · rw [List.pairwise_map]
        exact htp.imp fun h => by omega
    · intro x hx y hy
      have hxle := hsb x hx
      rw [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨z, _, rfl⟩ <;> omega
  · intro x hx
    rw [joinMidList, List.mem_append, List.mem_cons, List.mem_map] at hx
    rcases hx with hx | rfl | ⟨z, hz, rfl⟩
    · have := hsb x hx; simp only [Kseq]; omega
    · simp only [Kseq]; omega
    · have := htb z hz; simp only [Kseq]; omega

private lemma W_valid : ∀ (n p : ℕ), p ≤ n + 1 →
    ∀ l ∈ (W n p).support, ValidList (Kseq n) p l := by
  intro n
  induction n with
  | zero =>
    intro p hp l hl
    rcases p with _ | _ | p
    · have : l = [] := by
        simpa [W] using hl
      subst this
      exact ⟨rfl, List.Pairwise.nil, fun _ h => nomatch h⟩
    · have : l = [0] := by
        simpa [W] using hl
      subst this
      exact ⟨rfl, List.pairwise_singleton _ _, fun x hx => by simp at hx; omega⟩
    · omega
  | succ n ih =>
    intro p hp l hl
    rcases p with _ | p
    · have : l = [] := by
        simpa [W] using hl
      subst this
      exact ⟨rfl, List.Pairwise.nil, fun _ h => nomatch h⟩
    · simp only [W] at hl
      have hsub := Finsupp.support_sub hl
      rw [Finset.mem_union] at hsub
      rcases hsub with h1 | h2
      · obtain ⟨q, hq, hlq⟩ := mem_support_finsetSum_aux h1
        rw [Finset.mem_range] at hq
        obtain ⟨s, hs, t, ht, rfl⟩ := mem_support_bilinearMap hlq
        have hvs := ih q (by omega) s hs
        have hvt := ih (p - q) (by omega) t ht
        have hv := validList_joinMidList hvs hvt
        have hlen : q + 1 + (p - q) = p + 1 := by omega
        rwa [hlen] at hv
      · obtain ⟨q, hq, hlq⟩ := mem_support_finsetSum_aux h2
        rw [Finset.mem_Ico] at hq
        obtain ⟨s, hs, t, ht, rfl⟩ := mem_support_bilinearMap hlq
        have hvs := ih q (by omega) s hs
        have hvt := ih (p + 1 - q) (by omega) t ht
        have hv := validList_joinList hvs hvt
        have hlen : q + (p + 1 - q) = p + 1 := by omega
        rwa [hlen] at hv

private lemma chainAug_W : ∀ (n p : ℕ), p ≤ n + 1 → chainAug (W n p) = 1 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    rcases p with _ | _ | p
    · simp [W, chainAug_single]
    · simp [W, chainAug_single]
    · omega
  | succ n ih =>
    intro p hp
    rcases p with _ | p
    · simp [W, chainAug_single]
    · simp only [W, chainAug_sub, chainAug_sum]
      have h1 : ∑ q ∈ Finset.range (p + 1),
          chainAug (bilinearMap (joinMidList n) (W n q) (W n (p - q))) = (p + 1 : ℤ) := by
        have hterm : ∀ q ∈ Finset.range (p + 1),
            chainAug (bilinearMap (joinMidList n) (W n q) (W n (p - q))) = 1 := by
          intro q hq
          rw [Finset.mem_range] at hq
          rw [chainAug_bilinearMap, ih q (by omega), ih (p - q) (by omega), one_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
        simp
      have h2 : ∑ q ∈ Finset.Ico 1 (p + 1),
          chainAug (bilinearMap (joinList n) (W n q) (W n (p + 1 - q))) = (p : ℤ) := by
        have hterm : ∀ q ∈ Finset.Ico 1 (p + 1),
            chainAug (bilinearMap (joinList n) (W n q) (W n (p + 1 - q))) = 1 := by
          intro q hq
          rw [Finset.mem_Ico] at hq
          rw [chainAug_bilinearMap, ih q (by omega), ih (p + 1 - q) (by omega), one_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico]
        simp
      rw [h1, h2]
      omega

private lemma eraseIdx_joinList {n p : ℕ} {s t : List ℕ} (hs : s.length = p) (j : ℕ) :
    (joinList n s t).eraseIdx j =
      if j < p then joinList n (s.eraseIdx j) t
      else joinList n s (t.eraseIdx (j - p)) := by
  unfold joinList
  split_ifs with hj
  · rw [List.eraseIdx_append_of_lt_length (by omega)]
  · rw [List.eraseIdx_append_of_length_le (by omega), hs, List.eraseIdx_map]

private lemma eraseIdx_joinMidList {n p : ℕ} {s t : List ℕ} (hs : s.length = p) (j : ℕ) :
    (joinMidList n s t).eraseIdx j =
      if j < p then joinMidList n (s.eraseIdx j) t
      else if j = p then joinList n s t
      else joinMidList n s (t.eraseIdx (j - p - 1)) := by
  unfold joinMidList joinList
  split_ifs with h1 h2
  · rw [List.eraseIdx_append_of_lt_length (by omega)]
  · subst h2
    rw [List.eraseIdx_append_of_length_le (by omega), hs, Nat.sub_self, List.eraseIdx_cons_zero]
  · rw [List.eraseIdx_append_of_length_le (by omega), hs]
    have hpos : j - p = (j - p - 1) + 1 := by omega
    conv_lhs => rw [hpos, List.eraseIdx_cons_succ, List.eraseIdx_map]

private lemma W_mapDomain_eraseIdx :
    ∀ (n p j : ℕ), p ≤ n → j ≤ p →
      (W n (p + 1)).mapDomain (fun l => l.eraseIdx j) = W n p := by
  intro n
  induction n with
  | zero =>
    intro p j hp hj
    have hp0 : p = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hp0; subst hj0
    simp [W, Finsupp.mapDomain_single]
  | succ n ih =>
    intro p j hp hj
    rcases p with _ | p
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [W, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
        Finset.Ico_self, Finset.sum_empty, sub_zero, mapDomain_bilinearMap]
      have h0 : W n 0 = Finsupp.single [] 1 := by
        cases n <;> rfl
      rw [h0]
      unfold bilinearMap
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp [joinMidList]
    · -- General case: `n + 1`, length `p + 2`, `p + 1 ≤ n + 1`, `j ≤ p + 1`.
      have hsub_map : ∀ (x y : List ℕ →₀ ℤ) (f : List ℕ → List ℕ),
          (x - y).mapDomain f = x.mapDomain f - y.mapDomain f := by
        intro x y f
        have := Finsupp.mapDomain_add (f := f) (v₁ := x - y) (v₂ := y)
        rw [sub_add_cancel] at this
        exact eq_sub_of_add_eq this.symm
      simp only [W, hsub_map, Finsupp.mapDomain_finsetSum]
      let termMid : ℕ → (List ℕ →₀ ℤ) :=
        fun q => bilinearMap (joinMidList n) (W n q) (W n (p - q))
      let termJoin : ℕ → (List ℕ →₀ ℤ) :=
        fun q => bilinearMap (joinList n) (W n q) (W n (p + 1 - q))
      -- Compute First sum after `mapDomain (fun l => l.eraseIdx j)`.
      have hsum1 :
          ∑ q ∈ Finset.range (p + 2),
            (bilinearMap (joinMidList n) (W n q) (W n (p + 1 - q))).mapDomain
              (fun l => l.eraseIdx j) =
          (∑ q ∈ Finset.range (p + 1), termMid q) + termJoin j := by
        have hsplit1 : Finset.range (p + 2) =
            (Finset.range j ∪ {j}) ∪ Finset.Ico (j + 1) (p + 2) := by
          ext q
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
          omega
        have hdisjA : Disjoint (Finset.range j) {j} := by
          simp
        have hdisjB : Disjoint (Finset.range j ∪ {j}) (Finset.Ico (j + 1) (p + 2)) := by
          rw [Finset.disjoint_iff_ne]
          intro a ha b hb
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at ha
          rw [Finset.mem_Ico] at hb
          omega
        rw [hsplit1, Finset.sum_union hdisjB, Finset.sum_union hdisjA, Finset.sum_singleton]
        have hA : ∑ q ∈ Finset.range j,
            (bilinearMap (joinMidList n) (W n q) (W n (p + 1 - q))).mapDomain
              (fun l => l.eraseIdx j) =
            ∑ q ∈ Finset.range j, termMid q := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.mem_range] at hq
          rw [mapDomain_bilinearMap]
          have hc : bilinearMap (fun a b => (joinMidList n a b).eraseIdx j)
              (W n q) (W n (p + 1 - q)) =
              bilinearMap (fun a b => joinMidList n a (b.eraseIdx (j - q - 1)))
                (W n q) (W n (p + 1 - q)) := by
            refine bilinearMap_congr_support fun s hs _ _ => ?_
            have hsl := (W_valid n q (by omega) s hs).1
            rw [eraseIdx_joinMidList hsl, if_neg (by omega), if_neg (by omega)]
          rw [hc, bilinearMap_mapDomain_right]
          have hsub : p + 1 - q = (p - q) + 1 := by omega
          rw [hsub, ih (p - q) (j - q - 1) (by omega) (by omega)]
        have hB : (bilinearMap (joinMidList n) (W n j) (W n (p + 1 - j))).mapDomain
            (fun l => l.eraseIdx j) = termJoin j := by
          rw [mapDomain_bilinearMap]
          refine bilinearMap_congr_support fun s hs _ _ => ?_
          have hsl := (W_valid n j (by omega) s hs).1
          rw [eraseIdx_joinMidList hsl, if_neg (by omega), if_pos rfl]
        have hC : ∑ q ∈ Finset.Ico (j + 1) (p + 2),
            (bilinearMap (joinMidList n) (W n q) (W n (p + 1 - q))).mapDomain
              (fun l => l.eraseIdx j) =
            ∑ q ∈ Finset.Ico j (p + 1), termMid q := by
          refine Finset.sum_nbij (fun q => q - 1) ?_ ?_ ?_ ?_
          · intro q hq; rw [Finset.mem_Ico] at hq ⊢; omega
          · intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at hab; omega
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_Ico] at hq
            exact ⟨q + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
              by dsimp⟩
          · intro q hq
            rw [Finset.mem_Ico] at hq
            rw [mapDomain_bilinearMap]
            have hc : bilinearMap (fun a b => (joinMidList n a b).eraseIdx j)
                (W n q) (W n (p + 1 - q)) =
                bilinearMap (fun a b => joinMidList n (a.eraseIdx j) b)
                  (W n q) (W n (p + 1 - q)) := by
              refine bilinearMap_congr_support fun s hs _ _ => ?_
              have hsl := (W_valid n q (by omega) s hs).1
              rw [eraseIdx_joinMidList hsl, if_pos (by omega)]
            rw [hc, bilinearMap_mapDomain_left]
            have hq1 : q = (q - 1) + 1 := by omega
            have hpq : p + 1 - q = p - (q - 1) := by omega
            have hq_ih : (W n q).mapDomain (fun l => l.eraseIdx j) = W n (q - 1) := by
              rw [hq1]; exact ih (q - 1) j (by omega) (by omega)
            rw [hq_ih, hpq]
        rw [hA, hB, hC]
        have hunion : Finset.range (p + 1) = Finset.range j ∪ Finset.Ico j (p + 1) := by
          ext q; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range j) (Finset.Ico j (p + 1)) := by
          rw [Finset.disjoint_iff_ne]
          intro a ha b hb
          rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb; omega
        rw [hunion, Finset.sum_union hdisj]
        abel
      -- Compute Second sum after `mapDomain (fun l => l.eraseIdx j)`.
      have hsum2 :
          ∑ q ∈ Finset.Ico 1 (p + 2),
            (bilinearMap (joinList n) (W n q) (W n (p + 2 - q))).mapDomain
              (fun l => l.eraseIdx j) =
          (∑ q ∈ Finset.Ico 1 (p + 1), termJoin q) + termJoin j := by
        have hsplit2 : Finset.Ico 1 (p + 2) =
            Finset.Ico 1 (j + 1) ∪ Finset.Ico (j + 1) (p + 2) := by
          ext q; simp only [Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj2 : Disjoint (Finset.Ico 1 (j + 1)) (Finset.Ico (j + 1) (p + 2)) := by
          rw [Finset.disjoint_iff_ne]
          intro a ha b hb
          rw [Finset.mem_Ico] at ha hb; omega
        rw [hsplit2, Finset.sum_union hdisj2]
        have hL : ∑ q ∈ Finset.Ico 1 (j + 1),
            (bilinearMap (joinList n) (W n q) (W n (p + 2 - q))).mapDomain
              (fun l => l.eraseIdx j) =
            ∑ q ∈ Finset.Ico 1 (j + 1), termJoin q := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.mem_Ico] at hq
          rw [mapDomain_bilinearMap]
          have hc : bilinearMap (fun a b => (joinList n a b).eraseIdx j)
              (W n q) (W n (p + 2 - q)) =
              bilinearMap (fun a b => joinList n a (b.eraseIdx (j - q)))
                (W n q) (W n (p + 2 - q)) := by
            refine bilinearMap_congr_support fun s hs _ _ => ?_
            have hsl := (W_valid n q (by omega) s hs).1
            rw [eraseIdx_joinList hsl, if_neg (by omega)]
          rw [hc, bilinearMap_mapDomain_right]
          have hsub : p + 2 - q = (p + 1 - q) + 1 := by omega
          rw [hsub, ih (p + 1 - q) (j - q) (by omega) (by omega)]
        have hR : ∑ q ∈ Finset.Ico (j + 1) (p + 2),
            (bilinearMap (joinList n) (W n q) (W n (p + 2 - q))).mapDomain
              (fun l => l.eraseIdx j) =
            ∑ q ∈ Finset.Ico j (p + 1), termJoin q := by
          refine Finset.sum_nbij (fun q => q - 1) ?_ ?_ ?_ ?_
          · intro q hq; rw [Finset.mem_Ico] at hq ⊢; omega
          · intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at hab; omega
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_Ico] at hq
            exact ⟨q + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
              by dsimp⟩
          · intro q hq
            rw [Finset.mem_Ico] at hq
            rw [mapDomain_bilinearMap]
            have hc : bilinearMap (fun a b => (joinList n a b).eraseIdx j)
                (W n q) (W n (p + 2 - q)) =
                bilinearMap (fun a b => joinList n (a.eraseIdx j) b)
                  (W n q) (W n (p + 2 - q)) := by
              refine bilinearMap_congr_support fun s hs _ _ => ?_
              have hsl := (W_valid n q (by omega) s hs).1
              rw [eraseIdx_joinList hsl, if_pos (by omega)]
            rw [hc, bilinearMap_mapDomain_left]
            have hq1 : q = (q - 1) + 1 := by omega
            have hpq : p + 2 - q = p + 1 - (q - 1) := by omega
            have hq_ih : (W n q).mapDomain (fun l => l.eraseIdx j) = W n (q - 1) := by
              rw [hq1]; exact ih (q - 1) j (by omega) (by omega)
            rw [hq_ih, hpq]
        rw [hL, hR]
        by_cases hj0 : j = 0
        · subst hj0
          have hI1 : Finset.Ico 1 1 = ∅ := Finset.Ico_self 1
          have hI2 : Finset.Ico 0 (p + 1) = {0} ∪ Finset.Ico 1 (p + 1) := by
            ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
          have hd : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 (p + 1)) := by
            simp
          rw [hI1, Finset.sum_empty, zero_add, hI2, Finset.sum_union hd, Finset.sum_singleton]
          abel
        · by_cases hjp : j = p + 1
          · subst hjp
            have hI1 : Finset.Ico (p + 1) (p + 1) = ∅ := Finset.Ico_self (p + 1)
            have hI2 : Finset.Ico 1 (p + 2) = Finset.Ico 1 (p + 1) ∪ {p + 1} := by
              ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
            have hd : Disjoint (Finset.Ico 1 (p + 1)) {p + 1} := by
              simp
            rw [hI1, Finset.sum_empty, add_zero, hI2, Finset.sum_union hd, Finset.sum_singleton]
          · have hI1 : Finset.Ico 1 (j + 1) = Finset.Ico 1 j ∪ {j} := by
              ext q; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
            have hd1 : Disjoint (Finset.Ico 1 j) {j} := by simp
            have hI2 : Finset.Ico 1 (p + 1) = Finset.Ico 1 j ∪ Finset.Ico j (p + 1) := by
              ext q; simp only [Finset.mem_union, Finset.mem_Ico]; omega
            have hd2 : Disjoint (Finset.Ico 1 j) (Finset.Ico j (p + 1)) := by
              rw [Finset.disjoint_iff_ne]
              intro a ha b hb; rw [Finset.mem_Ico] at ha hb; omega
            rw [hI1, Finset.sum_union hd1, Finset.sum_singleton, hI2, Finset.sum_union hd2]
            abel
      rw [hsum1, hsum2, add_sub_add_right_eq_sub]

/-- Subsequence of a list along an order embedding `u : Fin a ↪o Fin b`. -/
private def subseqList {a b : ℕ} (u : Fin a ↪o Fin b) (l : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin a => l.getD (u i).val 0

private lemma subseqList_refl {b : ℕ} {l : List ℕ} (hl : l.length = b) :
    subseqList (ordRefl b) l = l := by
  refine List.ext_getElem ?_ ?_
  · simp [subseqList, hl]
  · intro i h1 h2
    simp [subseqList, ordRefl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

private lemma subseqList_succAbove {b : ℕ} (j : Fin (b + 1)) {l : List ℕ} (hl : l.length = b + 1) :
    subseqList (Fin.succAboveOrderEmb j) l = l.eraseIdx j.val := by
  refine List.ext_getElem ?_ ?_
  · simp [subseqList, List.length_eraseIdx, hl, j.isLt]
  · intro i h1 h2
    simp only [subseqList, List.getElem_ofFn, Fin.succAboveOrderEmb_apply,
      List.getD_eq_getElem?_getD]
    have hlt : (j.succAbove ⟨i, by simp [subseqList] at h1; exact h1⟩).val < l.length := by
      rw [hl]; exact (j.succAbove _).isLt
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [List.getElem_eraseIdx]
    by_cases hij : i < j.val
    · rw [dif_pos hij]
      have hs : (j.succAbove ⟨i, by simp [subseqList] at h1; exact h1⟩).val = i := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨i, _⟩ : Fin b).castSucc < j from hij)]
        rfl
      simp [hs]
    · rw [dif_neg hij]
      have hs : (j.succAbove ⟨i, by simp [subseqList] at h1; exact h1⟩).val = i + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (show j ≤ (⟨i, _⟩ : Fin b).castSucc by
          change j.val ≤ i; omega)]
        rfl
      simp [hs]

private lemma subseqList_trans {a b c : ℕ} (u : Fin a ↪o Fin b) (v : Fin b ↪o Fin c)
    {l : List ℕ} (_hl : l.length = c) :
    subseqList (u.trans v) l = subseqList u (subseqList v l) := by
  refine List.ext_getElem ?_ ?_
  · simp [subseqList]
  · intro i h1 _
    simp only [subseqList, List.getElem_ofFn, RelEmbedding.trans_apply,
      List.getD_eq_getElem?_getD]
    have hlt : (u ⟨i, by simp [subseqList] at h1; exact h1⟩).val <
        (List.ofFn fun k : Fin b => l[(v k).val]?.getD 0).length := by
      simp
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_ofFn]

private lemma orderEmb_eq_refl {m : ℕ} (u : Fin m ↪o Fin m) : u = ordRefl m := by
  have hge : ∀ i : Fin m, i.val ≤ (u i).val := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h1 : i ≤ (u ⟨i, by omega⟩).val := ih (by omega)
      have h2 : (u ⟨i, by omega⟩).val < (u ⟨i + 1, hi⟩).val :=
        u.strictMono (show (⟨i, by omega⟩ : Fin m) < ⟨i + 1, hi⟩ by change i < i + 1; omega)
      change i + 1 ≤ (u ⟨i + 1, hi⟩).val
      omega
  have hle : ∀ i : Fin m, (u i).val ≤ i.val := by
    intro ⟨i, hi⟩
    have hrev : ∀ d : ℕ, d ≤ m - 1 - i → (u ⟨m - 1 - d, by omega⟩).val ≤ m - 1 - d := by
      intro d
      induction d with
      | zero =>
        intro _
        have := (u ⟨m - 1, by omega⟩).isLt
        omega
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 : (u ⟨m - 1 - (d + 1), by omega⟩).val < (u ⟨m - 1 - d, by omega⟩).val :=
          u.strictMono (show (⟨m - 1 - (d + 1), by omega⟩ : Fin m) < ⟨m - 1 - d, by omega⟩ by
            change m - 1 - (d + 1) < m - 1 - d; omega)
        omega
    have h := hrev (m - 1 - i) le_rfl
    have heq : (⟨m - 1 - (m - 1 - i), by omega⟩ : Fin m) = ⟨i, hi⟩ :=
      Fin.ext (show m - 1 - (m - 1 - i) = i by omega)
    rw [heq] at h
    change (u ⟨i, hi⟩).val ≤ i
    omega
  exact DFunLike.ext _ _ fun i => Fin.ext (le_antisymm (hle i) (hge i))

private lemma orderEmb_factor_succAbove {a b : ℕ} (hab : a < b + 1)
    (u : Fin a ↪o Fin (b + 1)) :
    ∃ (j : Fin (b + 1)) (u' : Fin a ↪o Fin b), u = u'.trans (Fin.succAboveOrderEmb j) := by
  have hcard : (Finset.image u Finset.univ).card < (Finset.univ : Finset (Fin (b + 1))).card := by
    rw [Finset.card_image_of_injective _ u.injective, Finset.card_fin, Finset.card_fin]
    exact hab
  have hne : (Finset.univ \ Finset.image u Finset.univ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (b + 1))) ⊆ Finset.image u Finset.univ :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard)
  obtain ⟨j, hj⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_image] at hj
  have hj_not : ∀ i : Fin a, u i ≠ j := fun i h => hj.2 ⟨i, Finset.mem_univ i, h⟩
  let u' : Fin a ↪o Fin b :=
    OrderEmbedding.ofStrictMono
      (fun i => ⟨if (u i).val < j.val then (u i).val else (u i).val - 1, by
        have hlt := (u i).isLt
        have hne : (u i).val ≠ j.val := fun h => hj_not i (Fin.ext h)
        split_ifs <;> omega⟩)
      (fun i₁ i₂ h => by
        have hlt : (u i₁).val < (u i₂).val := u.strictMono h
        have hne1 : (u i₁).val ≠ j.val := fun he => hj_not i₁ (Fin.ext he)
        have hne2 : (u i₂).val ≠ j.val := fun he => hj_not i₂ (Fin.ext he)
        change (if (u i₁).val < j.val then (u i₁).val else (u i₁).val - 1) <
          (if (u i₂).val < j.val then (u i₂).val else (u i₂).val - 1)
        split_ifs <;> omega)
  refine ⟨j, u', DFunLike.ext _ _ fun i => Fin.ext ?_⟩
  simp only [RelEmbedding.trans_apply, Fin.succAboveOrderEmb_apply]
  have hne : (u i).val ≠ j.val := fun he => hj_not i (Fin.ext he)
  by_cases hij : (u i).val < j.val
  · have hcast : (u' i).castSucc < j := by
      change (if (u i).val < j.val then (u i).val else (u i).val - 1) < j.val
      rw [if_pos hij]; exact hij
    rw [Fin.succAbove_of_castSucc_lt _ _ hcast]
    change (u i).val = if (u i).val < j.val then (u i).val else (u i).val - 1
    rw [if_pos hij]
  · have hcast : j ≤ (u' i).castSucc := by
      change j.val ≤ if (u i).val < j.val then (u i).val else (u i).val - 1
      rw [if_neg hij]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hcast]
    change (u i).val = (if (u i).val < j.val then (u i).val else (u i).val - 1) + 1
    rw [if_neg hij]; omega

private lemma mapDomain_congr_support {α β : Type*} {f g : α → β} {z : α →₀ ℤ}
    (h : ∀ a ∈ z.support, f a = g a) : z.mapDomain f = z.mapDomain g := by
  classical
  simp only [Finsupp.mapDomain, Finsupp.sum]
  exact Finset.sum_congr rfl fun a ha => by rw [h a ha]

private lemma W_mapDomain_subseqList {N : ℕ} :
    ∀ (b a : ℕ), b ≤ N + 1 → a ≤ b → ∀ (u : Fin a ↪o Fin b),
      (W N b).mapDomain (subseqList u) = W N a := by
  intro b
  induction b with
  | zero =>
    intro a _ hab u
    have ha : a = 0 := by omega
    subst ha
    have hu : u = ordRefl 0 := orderEmb_eq_refl u
    subst hu
    have hcongr : (W N 0).mapDomain (subseqList (ordRefl 0)) =
        (W N 0).mapDomain id :=
      mapDomain_congr_support fun l hl => subseqList_refl (W_valid N 0 (by omega) l hl).1
    rw [hcongr, Finsupp.mapDomain_id]
  | succ b ih =>
    intro a hb hab u
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hu : u = ordRefl (b + 1) := orderEmb_eq_refl u
      subst hu
      have hcongr : (W N (b + 1)).mapDomain (subseqList (ordRefl (b + 1))) =
          (W N (b + 1)).mapDomain id :=
        mapDomain_congr_support fun l hl => subseqList_refl (W_valid N (b + 1) hb l hl).1
      rw [hcongr, Finsupp.mapDomain_id]
    · obtain ⟨j, u', rfl⟩ := orderEmb_factor_succAbove hlt u
      have hcongr : (W N (b + 1)).mapDomain (subseqList (u'.trans (Fin.succAboveOrderEmb j))) =
          (W N (b + 1)).mapDomain (subseqList u' ∘ fun l => l.eraseIdx j.val) := by
        refine mapDomain_congr_support fun l hl => ?_
        have hlen := (W_valid N (b + 1) hb l hl).1
        rw [subseqList_trans u' (Fin.succAboveOrderEmb j) hlen,
          subseqList_succAbove j hlen]
        rfl
      rw [hcongr, Finsupp.mapDomain_comp,
        W_mapDomain_eraseIdx N b j.val (by omega) (by omega)]
      exact ih a (by omega) (by omega) u'

/-! ## Part 6: Universal `ℤ`-coequalizer `yN` and simplicial contracting homotopy -/

private lemma le_Kseq (n : ℕ) : n ≤ Kseq n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [Kseq]; omega

private def prefixHom (a b : ℕ) (h : a ≤ b) : DeltaInj.mk a ⟶ DeltaInj.mk b :=
  Fin.castLEOrderEmb (by omega : a + 1 ≤ b + 1)

private noncomputable def embOfList (K m : ℕ) (hmK : m ≤ K) (l : List ℕ) :
    DeltaInj.mk m ⟶ DeltaInj.mk K := by
  classical
  exact if h : ValidList K (m + 1) l then
    OrderEmbedding.ofStrictMono
      (fun i : Fin (m + 1) => ⟨l[i.val]'(by rw [h.1]; exact i.isLt),
        Nat.lt_succ_of_le (h.2.2 _ (List.getElem_mem _))⟩)
      (fun i j hij => List.pairwise_iff_getElem.mp h.2.1 i.val j.val
        (by rw [h.1]; exact i.isLt) (by rw [h.1]; exact j.isLt) hij)
  else
    prefixHom m K hmK

private lemma validList_subseqList {K a b : ℕ} (u : Fin a ↪o Fin b) {l : List ℕ}
    (hl : ValidList K b l) : ValidList K a (subseqList u l) := by
  rcases hl with ⟨hlen, hpair, hbd⟩
  refine ⟨by simp [subseqList], ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [subseqList, List.length_ofFn] at hi hj
    simp only [subseqList, List.getElem_ofFn, List.getD_eq_getElem?_getD]
    have h1 : (u ⟨i, hi⟩).val < l.length := by rw [hlen]; exact (u ⟨i, hi⟩).isLt
    have h2 : (u ⟨j, hj⟩).val < l.length := by rw [hlen]; exact (u ⟨j, hj⟩).isLt
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some,
      Option.getD_some]
    exact List.pairwise_iff_getElem.mp hpair _ _ h1 h2
      (u.strictMono (show (⟨i, hi⟩ : Fin a) < ⟨j, hj⟩ from hij))
  · intro x hx
    simp only [subseqList, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    simp only [List.getD_eq_getElem?_getD]
    have h1 : (u i).val < l.length := by rw [hlen]; exact (u i).isLt
    rw [List.getElem?_eq_getElem h1, Option.getD_some]
    exact hbd _ (List.getElem_mem h1)

private lemma embOfList_comp {K a N : ℕ} (haK : a ≤ K) (hNK : N ≤ K)
    (u : DeltaInj.mk a ⟶ DeltaInj.mk N) {l : List ℕ} (hl : ValidList K (N + 1) l) :
    u ≫ embOfList K N hNK l = embOfList K a haK (subseqList u l) := by
  have hsub : ValidList K (a + 1) (subseqList u l) := validList_subseqList u hl
  refine deltaInj_hom_ext fun i => Fin.ext ?_
  rw [deltaInj_comp_apply, embOfList, embOfList, dif_pos hl, dif_pos hsub]
  have h1 : (homEmb u i).val < l.length := by rw [hl.1]; exact (homEmb u i).isLt
  change l[(homEmb u i).val]'h1 = (subseqList u l)[i.val]'(by rw [hsub.1]; exact i.isLt)
  simp only [subseqList, List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, Option.getD_some]

private noncomputable def yN (N : ℕ) : (DeltaInj.mk N ⟶ DeltaInj.mk (Kseq N)) →₀ ℤ :=
  (W N (N + 1)).mapDomain (embOfList (Kseq N) N (le_Kseq N))

private lemma chainAug_mapDomain {α β : Type*} (f : α → β) (z : α →₀ ℤ) :
    chainAug (z.mapDomain f) = chainAug z := by
  unfold chainAug
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

private lemma chainAug_yN (N : ℕ) : chainAug (yN N) = 1 := by
  rw [yN, chainAug_mapDomain, chainAug_W N (N + 1) le_rfl]

private lemma yN_mapDomain_comp {N a : ℕ} (haN : a ≤ N)
    (u₁ u₂ : DeltaInj.mk a ⟶ DeltaInj.mk N) :
    (yN N).mapDomain (fun h => u₁ ≫ h) = (yN N).mapDomain (fun h => u₂ ≫ h) := by
  have haK : a ≤ Kseq N := le_trans haN (le_Kseq N)
  have hcalc : ∀ u : DeltaInj.mk a ⟶ DeltaInj.mk N,
      (yN N).mapDomain (fun h => u ≫ h) =
        (W N (a + 1)).mapDomain (embOfList (Kseq N) a haK) := by
    intro u
    rw [yN, ← Finsupp.mapDomain_comp]
    have hcongr :
        (W N (N + 1)).mapDomain ((fun h => u ≫ h) ∘ embOfList (Kseq N) N (le_Kseq N)) =
        (W N (N + 1)).mapDomain (embOfList (Kseq N) a haK ∘ subseqList u) :=
      mapDomain_congr_support fun l hl =>
        embOfList_comp haK (le_Kseq N) u (W_valid N (N + 1) le_rfl l hl)
    rw [hcongr, Finsupp.mapDomain_comp,
      W_mapDomain_subseqList (N + 1) (a + 1) le_rfl (by omega) u]
  rw [hcalc u₁, hcalc u₂]

private lemma sum_yN_comp {β : Type*} [AddCommGroup β]
    {N a : ℕ} (haN : a ≤ N) (u₁ u₂ : DeltaInj.mk a ⟶ DeltaInj.mk N)
    (Φ : (DeltaInj.mk a ⟶ DeltaInj.mk (Kseq N)) → β) :
    ((yN N).sum fun h c => c • Φ (u₁ ≫ h)) = ((yN N).sum fun h c => c • Φ (u₂ ≫ h)) := by
  have hL : ((yN N).mapDomain (fun h => u₁ ≫ h)).sum (fun g c => c • Φ g) =
      (yN N).sum (fun h c => c • Φ (u₁ ≫ h)) :=
    Finsupp.sum_mapDomain_index (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)
  have hR : ((yN N).mapDomain (fun h => u₂ ≫ h)).sum (fun g c => c • Φ g) =
      (yN N).sum (fun h c => c • Φ (u₂ ≫ h)) :=
    Finsupp.sum_mapDomain_index (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)
  rw [← hL, ← hR, yN_mapDomain_comp haN u₁ u₂]

private def coneApex (F : DeltaInj ⥤ Type) {m : ℕ} (σ : NerveSimplex F.Elements m)
    {K : DeltaInj} (g : (σ.obj (Fin.last m)).1 ⟶ K) : F.Elements :=
  ⟨K, F.map g (σ.obj (Fin.last m)).2⟩

private def coneObj (F : DeltaInj ⥤ Type) {m : ℕ} (σ : NerveSimplex F.Elements m)
    {K : DeltaInj} (g : (σ.obj (Fin.last m)).1 ⟶ K) (i : Fin (m + 2)) : F.Elements :=
  if hi : i.val < m + 1 then σ.obj ⟨i.val, hi⟩
  else coneApex F σ g

private lemma coneObj_lt (F : DeltaInj ⥤ Type) {m : ℕ} (σ : NerveSimplex F.Elements m)
    {K : DeltaInj} (g : (σ.obj (Fin.last m)).1 ⟶ K) {i : Fin (m + 2)} (hi : i.val < m + 1) :
    coneObj F σ g i = σ.obj ⟨i.val, hi⟩ := dif_pos hi

private lemma coneObj_ge (F : DeltaInj ⥤ Type) {m : ℕ} (σ : NerveSimplex F.Elements m)
    {K : DeltaInj} (g : (σ.obj (Fin.last m)).1 ⟶ K) {i : Fin (m + 2)} (hi : ¬ (i.val < m + 1)) :
    coneObj F σ g i = coneApex F σ g := dif_neg hi

private def coneSimplex (F : DeltaInj ⥤ Type) {m : ℕ} (σ : NerveSimplex F.Elements m)
    {K : DeltaInj} (g : (σ.obj (Fin.last m)).1 ⟶ K) : NerveSimplex F.Elements (m + 1) where
  obj := coneObj F σ g
  map {i j} hij :=
    if hj : j.val < m + 1 then
      have hi : i.val < m + 1 := lt_of_le_of_lt (leOfHom hij) hj
      eqToHom (coneObj_lt F σ g hi) ≫
        σ.map (homOfLE (show (⟨i.val, hi⟩ : Fin (m + 1)) ≤ ⟨j.val, hj⟩ from leOfHom hij)) ≫
        eqToHom (coneObj_lt F σ g hj).symm
    else if hi : i.val < m + 1 then
      eqToHom (coneObj_lt F σ g hi) ≫
        σ.map (homOfLE (Fin.le_last ⟨i.val, hi⟩)) ≫
        (⟨g, rfl⟩ : σ.obj (Fin.last m) ⟶ coneApex F σ g) ≫
        eqToHom (coneObj_ge F σ g hj).symm
    else
      eqToHom (coneObj_ge F σ g hi) ≫
        𝟙 (coneApex F σ g) ≫
        eqToHom (coneObj_ge F σ g hj).symm
  map_id i := by
    by_cases hi : i.val < m + 1
    · simp only [dif_pos hi]
      have h1 : homOfLE (show (⟨i.val, hi⟩ : Fin (m + 1)) ≤ ⟨i.val, hi⟩ from le_rfl) = 𝟙 _ := rfl
      rw [h1, σ.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    · simp only [dif_neg hi, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {i j l} f h := by
    by_cases hl : l.val < m + 1
    · have hj : j.val < m + 1 := lt_of_le_of_lt (leOfHom h) hl
      have hi : i.val < m + 1 := lt_of_le_of_lt (leOfHom f) hj
      simp only [dif_pos hl, dif_pos hj, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      rw [← σ.map_comp_assoc]
      rfl
    · by_cases hj : j.val < m + 1
      · have hi : i.val < m + 1 := lt_of_le_of_lt (leOfHom f) hj
        simp only [dif_neg hl, dif_pos hi, dif_pos hj, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        rw [← σ.map_comp_assoc]
        rfl
      · by_cases hi : i.val < m + 1
        · simp only [dif_neg hl, dif_pos hi, dif_neg hj, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
        · simp only [dif_neg hl, dif_neg hi, dif_neg hj, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]

private lemma coneSimplex_map_lt (F : DeltaInj ⥤ Type) {m : ℕ} (σ : NerveSimplex F.Elements m)
    {K : DeltaInj} (g : (σ.obj (Fin.last m)).1 ⟶ K) {i j : Fin (m + 2)} (hij : i ⟶ j)
    (hj : j.val < m + 1) :
    (coneSimplex F σ g).map hij =
      eqToHom (coneObj_lt F σ g (lt_of_le_of_lt (leOfHom hij) hj)) ≫
        σ.map (homOfLE (show (⟨i.val, lt_of_le_of_lt (leOfHom hij) hj⟩ : Fin (m + 1)) ≤ ⟨j.val, hj⟩
          from leOfHom hij)) ≫
        eqToHom (coneObj_lt F σ g hj).symm :=
  dif_pos hj

private lemma coneSimplex_map_lt_ge (F : DeltaInj ⥤ Type) {m : ℕ} (σ : NerveSimplex F.Elements m)
    {K : DeltaInj} (g : (σ.obj (Fin.last m)).1 ⟶ K) {i j : Fin (m + 2)} (hij : i ⟶ j)
    (hi : i.val < m + 1) (hj : ¬ (j.val < m + 1)) :
    (coneSimplex F σ g).map hij =
      eqToHom (coneObj_lt F σ g hi) ≫
        σ.map (homOfLE (Fin.le_last ⟨i.val, hi⟩)) ≫
        (⟨g, rfl⟩ : σ.obj (Fin.last m) ⟶ coneApex F σ g) ≫
        eqToHom (coneObj_ge F σ g hj).symm := by
  dsimp only [coneSimplex]
  rw [dif_neg hj, dif_pos hi]

private lemma coneSimplex_map_ge_ge (F : DeltaInj ⥤ Type) {m : ℕ} (σ : NerveSimplex F.Elements m)
    {K : DeltaInj} (g : (σ.obj (Fin.last m)).1 ⟶ K) {i j : Fin (m + 2)} (hij : i ⟶ j)
    (hi : ¬ (i.val < m + 1)) (hj : ¬ (j.val < m + 1)) :
    (coneSimplex F σ g).map hij =
      eqToHom (coneObj_ge F σ g hi) ≫
        𝟙 (coneApex F σ g) ≫
        eqToHom (coneObj_ge F σ g hj).symm := by
  dsimp only [coneSimplex]
  rw [dif_neg hj, dif_neg hi]

private lemma eqToHom_elements_val {F : DeltaInj ⥤ Type} {p q : F.Elements} (e : p = q) :
    (eqToHom e).val = eqToHom (congrArg Sigma.fst e) := by
  subst e; rfl

private lemma eqToHom_conj_eq {C : Type u} [Category.{v} C]
    {a b a' b' c d : C} (p : a = a') (q : b = b')
    (e₁ : a = c) (e₂ : b = d) (e₃ : a' = c) (e₄ : b' = d) (f : c ⟶ d) :
    eqToHom e₁ ≫ f ≫ eqToHom e₂.symm =
      eqToHom p ≫ (eqToHom e₃ ≫ f ≫ eqToHom e₄.symm) ≫ eqToHom q.symm := by
  subst p; subst q; subst e₁; subst e₂; simp

private lemma eqToHom_conj_id {C : Type u} [Category.{v} C]
    {a b a' b' c d : C} (p : a = a') (q : b = b') (hcd : c = d)
    (e₁ : a = c) (e₂ : b = c) (e₃ : a' = d) (e₄ : b' = d) :
    eqToHom e₁ ≫ 𝟙 c ≫ eqToHom e₂.symm =
      eqToHom p ≫ (eqToHom e₃ ≫ 𝟙 d ≫ eqToHom e₄.symm) ≫ eqToHom q.symm := by
  subst p; subst q; subst hcd; subst e₁; subst e₂; simp

private lemma eqToHom_conj_comp {C : Type u} [Category.{v} C]
    {a b a' b' c m d : C} (p : a = a') (q : b = b')
    (e₁ : a = c) (e₂ : b = d) (e₃ : a' = c) (e₄ : b' = d) (f : c ⟶ m) (g : m ⟶ d) :
    eqToHom e₁ ≫ f ≫ g ≫ eqToHom e₂.symm =
      eqToHom p ≫ (eqToHom e₃ ≫ f ≫ g ≫ eqToHom e₄.symm) ≫ eqToHom q.symm := by
  subst p; subst q; subst e₁; subst e₂; simp

private lemma eqToHom_conj_mid {C : Type u} [Category.{v} C]
    {a b a' b' c m₁ m₂ d₁ d₂ : C} (p : a = a') (q : b = b') (hd : d₁ = d₂)
    (e₁ : a = c) (e₂ : b = d₁) (e₃ : a' = c) (e₄ : b' = d₂)
    (f₁ : c ⟶ m₁) (f₂ : c ⟶ m₂) (k : m₂ ⟶ m₁) (g₁ : m₁ ⟶ d₁) (g₂ : m₂ ⟶ d₂)
    (hcomp : f₁ = f₂ ≫ k) (hmid : k ≫ g₁ ≫ eqToHom hd = g₂) :
    eqToHom e₁ ≫ f₁ ≫ g₁ ≫ eqToHom e₂.symm =
      eqToHom p ≫ (eqToHom e₃ ≫ f₂ ≫ g₂ ≫ eqToHom e₄.symm) ≫ eqToHom q.symm := by
  subst p; subst q; subst hd; subst e₁; subst e₂; subst hcomp; subst hmid; simp

private lemma succAbove_castSucc_castSucc {k : ℕ} (i : Fin (k + 2)) (y : Fin (k + 1)) :
    i.castSucc.succAbove y.castSucc = (i.succAbove y).castSucc := by
  by_cases h : y.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt i y h,
      Fin.succAbove_of_castSucc_lt i.castSucc y.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)]
  · have hle : i ≤ y.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc i y hle,
      Fin.succAbove_of_le_castSucc i.castSucc y.castSucc (Fin.castSucc_le_castSucc_iff.mpr hle),
      Fin.succ_castSucc]

private lemma nerveFace_last_coneSimplex (F : DeltaInj ⥤ Type) {m : ℕ}
    (σ : NerveSimplex F.Elements m) {K : DeltaInj} (g : (σ.obj (Fin.last m)).1 ⟶ K) :
    nerveFace (Fin.last (m + 1)) (coneSimplex F σ g) = σ := by
  have hobj : ∀ i : Fin (m + 1),
      (nerveFace (Fin.last (m + 1)) (coneSimplex F σ g)).obj i = σ.obj i := by
    intro i
    change coneObj F σ g ((Fin.last (m + 1)).succAbove i) = σ.obj i
    have hs : (Fin.last (m + 1)).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
    have hi : ((Fin.last (m + 1)).succAbove i).val < m + 1 := by rw [hs]; exact i.isLt
    rw [coneObj_lt F σ g hi]
    exact congrArg σ.obj
      (Fin.ext (show ((Fin.last (m + 1)).succAbove i).val = i.val by rw [hs]; rfl))
  refine CategoryTheory.Functor.ext hobj (fun i j hij => ?_)
  have hsi : (Fin.last (m + 1)).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
  have hsj : (Fin.last (m + 1)).succAbove j = j.castSucc := congrFun Fin.succAbove_last j
  have hi : ((Fin.last (m + 1)).succAbove i).val < m + 1 := by rw [hsi]; exact i.isLt
  have hj : ((Fin.last (m + 1)).succAbove j).val < m + 1 := by rw [hsj]; exact j.isLt
  have hj' : ((faceFunctor (Fin.last (m + 1))).obj j).val < m + 1 := hj
  change (coneSimplex F σ g).map ((faceFunctor (Fin.last (m + 1))).map hij) = _
  rw [coneSimplex_map_lt F σ g _ hj']
  have heqi : (⟨((Fin.last (m + 1)).succAbove i).val, hi⟩ : Fin (m + 1)) = i :=
    Fin.ext (show ((Fin.last (m + 1)).succAbove i).val = i.val by rw [hsi]; rfl)
  have heqj : (⟨((Fin.last (m + 1)).succAbove j).val, hj⟩ : Fin (m + 1)) = j :=
    Fin.ext (show ((Fin.last (m + 1)).succAbove j).val = j.val by rw [hsj]; rfl)
  have hmap : ∀ {a b : Fin (m + 1)} (ha : a = i) (hb : b = j) (f : a ⟶ b)
      (e₁ : coneObj F σ g ((faceFunctor (Fin.last (m + 1))).obj i) = σ.obj a)
      (e₂ : coneObj F σ g ((faceFunctor (Fin.last (m + 1))).obj j) = σ.obj b),
      eqToHom e₁ ≫ σ.map f ≫ eqToHom e₂.symm =
        eqToHom (hobj i) ≫ σ.map hij ≫ eqToHom (hobj j).symm := by
    intro a b ha hb f e₁ e₂
    subst ha; subst hb
    have : f = hij := Subsingleton.elim _ _
    subst this; rfl
  exact hmap heqi heqj _ _ (coneObj_lt F σ g hj')

private lemma nerveFace_castSucc_lt_coneSimplex (F : DeltaInj ⥤ Type) {k : ℕ}
    (σ : NerveSimplex F.Elements (k + 1)) (i : Fin (k + 2)) (hi_lt : i < Fin.last (k + 1))
    {N : ℕ} (hle : (σ.obj (Fin.last (k + 1))).1.len ≤ N)
    (hle' : ((nerveFace i σ).obj (Fin.last k)).1.len ≤ N)
    (h : DeltaInj.mk N ⟶ DeltaInj.mk (Kseq N)) :
    nerveFace i.castSucc (coneSimplex F σ (prefixHom _ N hle ≫ h)) =
      coneSimplex F (nerveFace i σ) (prefixHom _ N hle' ≫ h) := by
  have hlast_eq : i.succAbove (Fin.last k) = Fin.last (k + 1) := by
    rw [Fin.succAbove_of_le_castSucc]
    · rfl
    · refine Fin.le_def.mpr ?_
      have : i.val < k + 1 := hi_lt
      change i.val ≤ k; omega
  have hobj_last : (nerveFace i σ).obj (Fin.last k) = σ.obj (Fin.last (k + 1)) := by
    change σ.obj (i.succAbove (Fin.last k)) = σ.obj (Fin.last (k + 1))
    rw [hlast_eq]
  have hsucc_lt : ∀ (x : Fin (k + 2)) (hx : x.val < k + 1),
      i.castSucc.succAbove x = (i.succAbove ⟨x.val, hx⟩).castSucc := by
    intro x hx
    have hxeq : x = (⟨x.val, hx⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
    conv_lhs => rw [hxeq]
    exact succAbove_castSucc_castSucc i ⟨x.val, hx⟩
  have hsucc_last : i.castSucc.succAbove (Fin.last (k + 1)) = Fin.last (k + 2) := by
    rw [Fin.succAbove_of_le_castSucc]
    · rfl
    · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)
  have hapex :
      coneApex F σ (prefixHom _ N hle ≫ h) =
        coneApex F (nerveFace i σ) (prefixHom _ N hle' ≫ h) := by
    have haux : ∀ (p q : F.Elements) (epq : p = q) (hp : p.1.len ≤ N) (hq : q.1.len ≤ N),
        (⟨⟨Kseq N⟩, F.map (prefixHom p.1.len N hp ≫ h) p.2⟩ : F.Elements) =
        ⟨⟨Kseq N⟩, F.map (prefixHom q.1.len N hq ≫ h) q.2⟩ := by
      intro p q epq hp hq; subst epq; rfl
    exact haux _ _ hobj_last.symm hle hle'
  have hobj : ∀ x : Fin (k + 2),
      (nerveFace i.castSucc (coneSimplex F σ (prefixHom _ N hle ≫ h))).obj x =
        (coneSimplex F (nerveFace i σ) (prefixHom _ N hle' ≫ h)).obj x := by
    intro x
    change coneObj F σ _ (i.castSucc.succAbove x) = coneObj F (nerveFace i σ) _ x
    by_cases hx : x.val < k + 1
    · have hs := hsucc_lt x hx
      have hlt2 : (i.castSucc.succAbove x).val < k + 2 := by rw [hs]; exact (i.succAbove _).isLt
      rw [coneObj_lt F σ _ hlt2, coneObj_lt F (nerveFace i σ) _ hx]
      exact congrArg σ.obj (Fin.ext
        (show (i.castSucc.succAbove x).val = (i.succAbove ⟨x.val, hx⟩).val by rw [hs]; rfl))
    · have hxeq : x = Fin.last (k + 1) := Fin.ext (by have := x.isLt; simp [Fin.last]; omega)
      have hnot2 : ¬ ((i.castSucc.succAbove x).val < k + 2) := by
        rw [hxeq, hsucc_last]; simp [Fin.last]
      rw [coneObj_ge F σ _ hnot2, coneObj_ge F (nerveFace i σ) _ hx]
      exact hapex
  refine CategoryTheory.Functor.ext hobj (fun x y hxy => ?_)
  change (coneSimplex F σ _).map ((faceFunctor i.castSucc).map hxy) =
    eqToHom (hobj x) ≫ (coneSimplex F (nerveFace i σ) _).map hxy ≫ eqToHom (hobj y).symm
  by_cases hy : y.val < k + 1
  · have hx : x.val < k + 1 := lt_of_le_of_lt (leOfHom hxy) hy
    have hsx := hsucc_lt x hx
    have hsy := hsucc_lt y hy
    have hlt_x : (i.castSucc.succAbove x).val < k + 2 := by rw [hsx]; exact (i.succAbove _).isLt
    have hlt_y : (i.castSucc.succAbove y).val < k + 2 := by rw [hsy]; exact (i.succAbove _).isLt
    have hlt_y' : ((faceFunctor i.castSucc).obj y).val < (k + 1) + 1 := hlt_y
    rw [coneSimplex_map_lt F σ _ _ hlt_y', coneSimplex_map_lt F (nerveFace i σ) _ _ hy]
    have heqx : (⟨(i.castSucc.succAbove x).val, hlt_x⟩ : Fin (k + 2)) = i.succAbove ⟨x.val, hx⟩ :=
      Fin.ext (show (i.castSucc.succAbove x).val = (i.succAbove ⟨x.val, hx⟩).val by rw [hsx]; rfl)
    have heqy : (⟨(i.castSucc.succAbove y).val, hlt_y⟩ : Fin (k + 2)) = i.succAbove ⟨y.val, hy⟩ :=
      Fin.ext (show (i.castSucc.succAbove y).val = (i.succAbove ⟨y.val, hy⟩).val by rw [hsy]; rfl)
    have hstep : ∀ {a₁ a₂ b₁ b₂ : Fin (k + 2)} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂)
        (e₁ : coneObj F σ _ ((faceFunctor i.castSucc).obj x) = σ.obj a₁)
        (e₂ : coneObj F σ _ ((faceFunctor i.castSucc).obj y) = σ.obj b₁)
        (e₃ : coneObj F (nerveFace i σ) _ x = σ.obj a₂)
        (e₄ : coneObj F (nerveFace i σ) _ y = σ.obj b₂),
        eqToHom e₁ ≫ σ.map f₁ ≫ eqToHom e₂.symm =
          eqToHom (hobj x) ≫ (eqToHom e₃ ≫ σ.map f₂ ≫ eqToHom e₄.symm) ≫
            eqToHom (hobj y).symm := by
      intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ e₁ e₂ e₃ e₄
      subst ha; subst hb
      have : f₁ = f₂ := Subsingleton.elim _ _
      subst this
      exact eqToHom_conj_eq (hobj x) (hobj y) e₁ e₂ e₃ e₄ (σ.map f₁)
    exact hstep heqx heqy _ _ _ (coneObj_lt F σ _ hlt_y') _ (coneObj_lt F (nerveFace i σ) _ hy)
  · have hyeq : y = Fin.last (k + 1) := Fin.ext (by have := y.isLt; simp [Fin.last]; omega)
    have hnot_y : ¬ ((i.castSucc.succAbove y).val < k + 2) := by
      rw [hyeq, hsucc_last]; simp [Fin.last]
    have hnot_y' : ¬ (((faceFunctor i.castSucc).obj y).val < (k + 1) + 1) := hnot_y
    by_cases hx : x.val < k + 1
    · have hsx := hsucc_lt x hx
      have hlt_x : (i.castSucc.succAbove x).val < k + 2 := by rw [hsx]; exact (i.succAbove _).isLt
      have hlt_x' : ((faceFunctor i.castSucc).obj x).val < (k + 1) + 1 := hlt_x
      rw [coneSimplex_map_lt_ge F σ _ _ hlt_x' hnot_y',
        coneSimplex_map_lt_ge F (nerveFace i σ) _ _ hx hy]
      have heqx : (⟨(i.castSucc.succAbove x).val, hlt_x⟩ : Fin (k + 2)) = i.succAbove ⟨x.val, hx⟩ :=
        Fin.ext (show (i.castSucc.succAbove x).val = (i.succAbove ⟨x.val, hx⟩).val by rw [hsx]; rfl)
      have hstep : ∀ {a₁ a₂ b₁ b₂ : Fin (k + 2)} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂)
          (hb1 : (σ.obj b₁).1.len ≤ N) (hb2 : (σ.obj b₂).1.len ≤ N)
          (e₁ : coneObj F σ _ ((faceFunctor i.castSucc).obj x) = σ.obj a₁)
          (e₂ : coneObj F σ _ ((faceFunctor i.castSucc).obj y) =
            ⟨⟨Kseq N⟩, F.map (prefixHom _ N hb1 ≫ h) (σ.obj b₁).2⟩)
          (e₃ : coneObj F (nerveFace i σ) _ x = σ.obj a₂)
          (e₄ : coneObj F (nerveFace i σ) _ y =
            ⟨⟨Kseq N⟩, F.map (prefixHom _ N hb2 ≫ h) (σ.obj b₂).2⟩),
          eqToHom e₁ ≫ σ.map f₁ ≫
            (⟨prefixHom _ N hb1 ≫ h, rfl⟩ : σ.obj b₁ ⟶ _) ≫ eqToHom e₂.symm =
          eqToHom (hobj x) ≫
            (eqToHom e₃ ≫ σ.map f₂ ≫
              (⟨prefixHom _ N hb2 ≫ h, rfl⟩ : σ.obj b₂ ⟶ _) ≫ eqToHom e₄.symm) ≫
            eqToHom (hobj y).symm := by
        intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hb1 hb2 e₁ e₂ e₃ e₄
        subst ha; subst hb
        have : f₁ = f₂ := Subsingleton.elim _ _
        subst this
        exact eqToHom_conj_comp (hobj x) (hobj y) e₁ e₂ e₃ e₄ (σ.map f₁) _
      exact hstep heqx hlast_eq.symm _ _ hle hle' _ (coneObj_ge F σ _ hnot_y') _
        (coneObj_ge F (nerveFace i σ) _ hy)
    · have hxeq : x = Fin.last (k + 1) := Fin.ext (by have := x.isLt; simp [Fin.last]; omega)
      have hnot_x : ¬ ((i.castSucc.succAbove x).val < k + 2) := by
        rw [hxeq, hsucc_last]; simp [Fin.last]
      have hnot_x' : ¬ (((faceFunctor i.castSucc).obj x).val < (k + 1) + 1) := hnot_x
      rw [coneSimplex_map_ge_ge F σ _ _ hnot_x' hnot_y',
        coneSimplex_map_ge_ge F (nerveFace i σ) _ _ hx hy]
      exact eqToHom_conj_id (hobj x) (hobj y) hapex _ (coneObj_ge F σ _ hnot_y') _
        (coneObj_ge F (nerveFace i σ) _ hy)

private def lastEdgeVal (F : DeltaInj ⥤ Type) {k : ℕ} (σ : NerveSimplex F.Elements (k + 1)) :
    ((nerveFace (Fin.last (k + 1)) σ).obj (Fin.last k)).1 ⟶ (σ.obj (Fin.last (k + 1))).1 :=
  (σ.map (homOfLE (Fin.le_last ((Fin.last (k + 1)).succAbove (Fin.last k))))).val

private lemma nerveFace_last_castSucc_coneSimplex (F : DeltaInj ⥤ Type) {k : ℕ}
    (σ : NerveSimplex F.Elements (k + 1)) {K : DeltaInj}
    (g : (σ.obj (Fin.last (k + 1))).1 ⟶ K) :
    nerveFace (Fin.last (k + 1)).castSucc (coneSimplex F σ g) =
      coneSimplex F (nerveFace (Fin.last (k + 1)) σ) (lastEdgeVal F σ ≫ g) := by
  let uLast := lastEdgeVal F σ
  have hsucc_lt : ∀ (x : Fin (k + 2)) (hx : x.val < k + 1),
      (Fin.last (k + 1)).castSucc.succAbove x =
        ((Fin.last (k + 1)).succAbove ⟨x.val, hx⟩).castSucc := by
    intro x hx
    have hxeq : x = (⟨x.val, hx⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
    conv_lhs => rw [hxeq]
    exact succAbove_castSucc_castSucc (Fin.last (k + 1)) ⟨x.val, hx⟩
  have hsucc_last :
      (Fin.last (k + 1)).castSucc.succAbove (Fin.last (k + 1)) = Fin.last (k + 2) := by
    rw [Fin.succAbove_of_le_castSucc]
    · rfl
    · exact le_rfl
  have hobj_apex :
      coneApex F σ g = coneApex F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) := by
    have hprop : F.map uLast ((nerveFace (Fin.last (k + 1)) σ).obj (Fin.last k)).2 =
        (σ.obj (Fin.last (k + 1))).2 :=
      (σ.map (homOfLE (Fin.le_last ((Fin.last (k + 1)).succAbove (Fin.last k))))).property
    have hcomp : F.map (uLast ≫ g) ((nerveFace (Fin.last (k + 1)) σ).obj (Fin.last k)).2 =
        F.map g (F.map uLast ((nerveFace (Fin.last (k + 1)) σ).obj (Fin.last k)).2) := by
      simp [F.map_comp]
    change (⟨K, F.map g (σ.obj (Fin.last (k + 1))).2⟩ : F.Elements) =
      ⟨K, F.map (uLast ≫ g) ((nerveFace (Fin.last (k + 1)) σ).obj (Fin.last k)).2⟩
    rw [hcomp, hprop]
  have hobj : ∀ x : Fin (k + 2),
      (nerveFace (Fin.last (k + 1)).castSucc (coneSimplex F σ g)).obj x =
        (coneSimplex F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g)).obj x := by
    intro x
    change coneObj F σ g ((Fin.last (k + 1)).castSucc.succAbove x) =
      coneObj F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) x
    by_cases hx : x.val < k + 1
    · have hs := hsucc_lt x hx
      have hlt2 : ((Fin.last (k + 1)).castSucc.succAbove x).val < k + 2 := by
        rw [hs]; exact ((Fin.last (k + 1)).succAbove _).isLt
      rw [coneObj_lt F σ g hlt2, coneObj_lt F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) hx]
      exact congrArg σ.obj (Fin.ext (show ((Fin.last (k + 1)).castSucc.succAbove x).val =
        ((Fin.last (k + 1)).succAbove ⟨x.val, hx⟩).val by rw [hs]; rfl))
    · have hxeq : x = Fin.last (k + 1) := Fin.ext (by have := x.isLt; simp [Fin.last]; omega)
      have hnot2 : ¬ (((Fin.last (k + 1)).castSucc.succAbove x).val < k + 2) := by
        rw [hxeq, hsucc_last]; simp [Fin.last]
      rw [coneObj_ge F σ g hnot2, coneObj_ge F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) hx]
      exact hobj_apex
  refine CategoryTheory.Functor.ext hobj (fun x y hxy => ?_)
  change (coneSimplex F σ g).map ((faceFunctor (Fin.last (k + 1)).castSucc).map hxy) =
    eqToHom (hobj x) ≫
      (coneSimplex F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g)).map hxy ≫
      eqToHom (hobj y).symm
  by_cases hy : y.val < k + 1
  · have hx : x.val < k + 1 := lt_of_le_of_lt (leOfHom hxy) hy
    have hsx := hsucc_lt x hx
    have hsy := hsucc_lt y hy
    have hlt_x : ((Fin.last (k + 1)).castSucc.succAbove x).val < k + 2 := by
      rw [hsx]; exact ((Fin.last (k + 1)).succAbove _).isLt
    have hlt_y : ((Fin.last (k + 1)).castSucc.succAbove y).val < k + 2 := by
      rw [hsy]; exact ((Fin.last (k + 1)).succAbove _).isLt
    have hlt_y' : ((faceFunctor (Fin.last (k + 1)).castSucc).obj y).val < (k + 1) + 1 := hlt_y
    rw [coneSimplex_map_lt F σ g _ hlt_y',
      coneSimplex_map_lt F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) _ hy]
    have heqx : (⟨((Fin.last (k + 1)).castSucc.succAbove x).val, hlt_x⟩ : Fin (k + 2)) =
        (Fin.last (k + 1)).succAbove ⟨x.val, hx⟩ :=
      Fin.ext (show ((Fin.last (k + 1)).castSucc.succAbove x).val =
        ((Fin.last (k + 1)).succAbove ⟨x.val, hx⟩).val by rw [hsx]; rfl)
    have heqy : (⟨((Fin.last (k + 1)).castSucc.succAbove y).val, hlt_y⟩ : Fin (k + 2)) =
        (Fin.last (k + 1)).succAbove ⟨y.val, hy⟩ :=
      Fin.ext (show ((Fin.last (k + 1)).castSucc.succAbove y).val =
        ((Fin.last (k + 1)).succAbove ⟨y.val, hy⟩).val by rw [hsy]; rfl)
    have hstep : ∀ {a₁ a₂ b₁ b₂ : Fin (k + 2)} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂)
        (e₁ : coneObj F σ g ((faceFunctor (Fin.last (k + 1)).castSucc).obj x) = σ.obj a₁)
        (e₂ : coneObj F σ g ((faceFunctor (Fin.last (k + 1)).castSucc).obj y) = σ.obj b₁)
        (e₃ : coneObj F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) x = σ.obj a₂)
        (e₄ : coneObj F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) y = σ.obj b₂),
        eqToHom e₁ ≫ σ.map f₁ ≫ eqToHom e₂.symm =
          eqToHom (hobj x) ≫ (eqToHom e₃ ≫ σ.map f₂ ≫ eqToHom e₄.symm) ≫
            eqToHom (hobj y).symm := by
      intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ e₁ e₂ e₃ e₄
      subst ha; subst hb
      have : f₁ = f₂ := Subsingleton.elim _ _
      subst this
      exact eqToHom_conj_eq (hobj x) (hobj y) e₁ e₂ e₃ e₄ (σ.map f₁)
    exact hstep heqx heqy _ _ _ (coneObj_lt F σ g hlt_y') _
      (coneObj_lt F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) hy)
  · have hyeq : y = Fin.last (k + 1) := Fin.ext (by have := y.isLt; simp [Fin.last]; omega)
    have hnot_y : ¬ (((Fin.last (k + 1)).castSucc.succAbove y).val < k + 2) := by
      rw [hyeq, hsucc_last]; simp [Fin.last]
    have hnot_y' : ¬ (((faceFunctor (Fin.last (k + 1)).castSucc).obj y).val < (k + 1) + 1) := hnot_y
    by_cases hx : x.val < k + 1
    · have hsx := hsucc_lt x hx
      have hlt_x : ((Fin.last (k + 1)).castSucc.succAbove x).val < k + 2 := by
        rw [hsx]; exact ((Fin.last (k + 1)).succAbove _).isLt
      have hlt_x' : ((faceFunctor (Fin.last (k + 1)).castSucc).obj x).val < (k + 1) + 1 := hlt_x
      rw [coneSimplex_map_lt_ge F σ g _ hlt_x' hnot_y',
        coneSimplex_map_lt_ge F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) _ hx hy]
      have heqx : (⟨((Fin.last (k + 1)).castSucc.succAbove x).val, hlt_x⟩ : Fin (k + 2)) =
          (Fin.last (k + 1)).succAbove ⟨x.val, hx⟩ :=
        Fin.ext (show ((Fin.last (k + 1)).castSucc.succAbove x).val =
          ((Fin.last (k + 1)).succAbove ⟨x.val, hx⟩).val by rw [hsx]; rfl)
      have hstep : ∀ {a₁ a₂ : Fin (k + 2)} (ha : a₁ = a₂)
          (f₁ : a₁ ⟶ Fin.last (k + 1))
          (f₂ : a₂ ⟶ (Fin.last (k + 1)).succAbove (Fin.last k))
          (e₁ : coneObj F σ g ((faceFunctor (Fin.last (k + 1)).castSucc).obj x) = σ.obj a₁)
          (e₂ : coneObj F σ g ((faceFunctor (Fin.last (k + 1)).castSucc).obj y) = coneApex F σ g)
          (e₃ : coneObj F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) x = σ.obj a₂)
          (e₄ : coneObj F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) y =
            coneApex F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g)),
          eqToHom e₁ ≫ σ.map f₁ ≫
            (⟨g, rfl⟩ : σ.obj (Fin.last (k + 1)) ⟶ coneApex F σ g) ≫ eqToHom e₂.symm =
          eqToHom (hobj x) ≫
            (eqToHom e₃ ≫ σ.map f₂ ≫
              (⟨uLast ≫ g, rfl⟩ : (nerveFace (Fin.last (k + 1)) σ).obj (Fin.last k) ⟶
                coneApex F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g)) ≫
              eqToHom e₄.symm) ≫
            eqToHom (hobj y).symm := by
        intro a₁ a₂ ha f₁ f₂ e₁ e₂ e₃ e₄
        subst ha
        have hcomp : σ.map f₁ =
            σ.map f₂ ≫
              σ.map (homOfLE (Fin.le_last ((Fin.last (k + 1)).succAbove (Fin.last k)))) := by
          rw [← σ.map_comp]; congr 1
        have hmid :
            σ.map (homOfLE (Fin.le_last ((Fin.last (k + 1)).succAbove (Fin.last k)))) ≫
              (⟨g, rfl⟩ : σ.obj (Fin.last (k + 1)) ⟶ coneApex F σ g) ≫ eqToHom hobj_apex =
            (⟨uLast ≫ g, rfl⟩ : (nerveFace (Fin.last (k + 1)) σ).obj (Fin.last k) ⟶
              coneApex F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g)) := by
          refine Subtype.ext ?_
          change uLast ≫ g ≫ (eqToHom hobj_apex).val = uLast ≫ g
          have heqK : (eqToHom hobj_apex).val = 𝟙 K := by
            rw [eqToHom_elements_val]
            exact eqToHom_refl K rfl
          rw [heqK]
          exact congrArg (uLast ≫ ·) (Category.comp_id g)
        exact eqToHom_conj_mid (hobj x) (hobj y) hobj_apex e₁ e₂ e₃ e₄
          (σ.map f₁) (σ.map f₂) _ _ _ hcomp hmid
      exact hstep heqx _ _ _ (coneObj_ge F σ g hnot_y') _
        (coneObj_ge F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) hy)
    · have hxeq : x = Fin.last (k + 1) := Fin.ext (by have := x.isLt; simp [Fin.last]; omega)
      have hnot_x : ¬ (((Fin.last (k + 1)).castSucc.succAbove x).val < k + 2) := by
        rw [hxeq, hsucc_last]; simp [Fin.last]
      have hnot_x' : ¬ (((faceFunctor (Fin.last (k + 1)).castSucc).obj x).val < (k + 1) + 1) :=
        hnot_x
      rw [coneSimplex_map_ge_ge F σ g _ hnot_x' hnot_y',
        coneSimplex_map_ge_ge F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) _ hx hy]
      exact eqToHom_conj_id (hobj x) (hobj y) hobj_apex _ (coneObj_ge F σ g hnot_y') _
        (coneObj_ge F (nerveFace (Fin.last (k + 1)) σ) (uLast ≫ g) hy)

private noncomputable def HSimplex (F : DeltaInj ⥤ Type) (N : ℕ) {m : ℕ}
    (σ : NerveSimplex F.Elements m) : NerveChain F.Elements (m + 1) :=
  if hle : (σ.obj (Fin.last m)).1.len ≤ N then
    (yN N).sum fun h c =>
      c • Finsupp.single (coneSimplex F σ (prefixHom (σ.obj (Fin.last m)).1.len N hle ≫ h)) (1 : ℤ)
  else
    0

private noncomputable def HChain (F : DeltaInj ⥤ Type) (N : ℕ) {m : ℕ}
    (z : NerveChain F.Elements m) : NerveChain F.Elements (m + 1) :=
  z.sum fun σ c => c • HSimplex F N σ

private lemma nerveBoundary_add {C : Type u} [Category.{v} C] (k : ℕ)
    (x y : NerveChain C (k + 1)) :
    nerveBoundary C k (x + y) = nerveBoundary C k x + nerveBoundary C k y := by
  unfold nerveBoundary
  exact Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)

private lemma nerveBoundary_smul {C : Type u} [Category.{v} C] (k : ℕ) (a : ℤ)
    (x : NerveChain C (k + 1)) :
    nerveBoundary C k (a • x) = a • nerveBoundary C k x := by
  classical
  unfold nerveBoundary
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  simp only [Finsupp.sum, Finset.smul_sum, smul_assoc]

private lemma nerveBoundary_finset_sum {C : Type u} [Category.{v} C] {ι : Type*} (k : ℕ)
    (s : Finset ι) (f : ι → NerveChain C (k + 1)) :
    nerveBoundary C k (∑ i ∈ s, f i) = ∑ i ∈ s, nerveBoundary C k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nerveBoundary]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, nerveBoundary_add, ih]

private lemma nerveBoundary_single {C : Type u} [Category.{v} C] (k : ℕ)
    (σ : NerveSimplex C (k + 1)) :
    nerveBoundary C k (Finsupp.single σ (1 : ℤ)) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (nerveFace i σ) (1 : ℤ) := by
  unfold nerveBoundary
  rw [Finsupp.sum_single_index (by simp), one_smul]

private lemma HChain_add (F : DeltaInj ⥤ Type) (N : ℕ) {m : ℕ}
    (x y : NerveChain F.Elements m) :
    HChain F N (x + y) = HChain F N x + HChain F N y := by
  unfold HChain
  exact Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)

private lemma HChain_smul (F : DeltaInj ⥤ Type) (N : ℕ) {m : ℕ} (a : ℤ)
    (x : NerveChain F.Elements m) :
    HChain F N (a • x) = a • HChain F N x := by
  classical
  unfold HChain
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  simp only [Finsupp.sum, Finset.smul_sum, smul_assoc]

private lemma HChain_finset_sum (F : DeltaInj ⥤ Type) (N : ℕ) {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → NerveChain F.Elements m) :
    HChain F N (∑ i ∈ s, f i) = ∑ i ∈ s, HChain F N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HChain]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HChain_add, ih]

private lemma HChain_single (F : DeltaInj ⥤ Type) (N : ℕ) {m : ℕ}
    (σ : NerveSimplex F.Elements m) :
    HChain F N (Finsupp.single σ (1 : ℤ)) = HSimplex F N σ := by
  unfold HChain
  rw [Finsupp.sum_single_index (by simp), one_smul]

private lemma nerveBoundary_HSimplex (F : DeltaInj ⥤ Type) (N k : ℕ)
    (σ : NerveSimplex F.Elements (k + 1)) (hbd : ∀ j : Fin (k + 2), (σ.obj j).1.len ≤ N) :
    nerveBoundary F.Elements (k + 1) (HSimplex F N σ) =
      HChain F N (nerveBoundary F.Elements k (Finsupp.single σ (1 : ℤ))) +
        ((-1 : ℤ) ^ (k + 2)) • Finsupp.single σ (1 : ℤ) := by
  classical
  have hle : (σ.obj (Fin.last (k + 1))).1.len ≤ N := hbd (Fin.last (k + 1))
  simp only [HSimplex, dif_pos hle, Finsupp.sum]
  rw [nerveBoundary_finset_sum]
  simp_rw [nerveBoundary_smul, nerveBoundary_single]
  have hsplit : ∀ h : DeltaInj.mk N ⟶ DeltaInj.mk (Kseq N),
      (∑ j : Fin (k + 3), ((-1 : ℤ) ^ (j : ℕ)) •
        Finsupp.single (nerveFace j
          (coneSimplex F σ (prefixHom (σ.obj (Fin.last (k + 1))).1.len N hle ≫ h))) (1 : ℤ)) =
      (∑ i : Fin (k + 2), ((-1 : ℤ) ^ ((i.castSucc : Fin (k + 3)) : ℕ)) •
        Finsupp.single (nerveFace i.castSucc
          (coneSimplex F σ (prefixHom (σ.obj (Fin.last (k + 1))).1.len N hle ≫ h))) (1 : ℤ)) +
      ((-1 : ℤ) ^ ((Fin.last (k + 2) : Fin (k + 3)) : ℕ)) •
        Finsupp.single (nerveFace (Fin.last (k + 2))
          (coneSimplex F σ (prefixHom (σ.obj (Fin.last (k + 1))).1.len N hle ≫ h))) (1 : ℤ) :=
    fun _ => Fin.sum_univ_castSucc _
  simp_rw [hsplit, smul_add, Finset.sum_add_distrib]
  -- Second part (`Fin.last (k + 2)`): collapses to `(-1)^(k + 2) • single σ 1`.
  have hpart2 :
      (∑ h ∈ (yN N).support,
        (yN N) h • ((-1 : ℤ) ^ ((Fin.last (k + 2) : Fin (k + 3)) : ℕ)) •
          Finsupp.single (nerveFace (Fin.last (k + 2))
            (coneSimplex F σ (prefixHom (σ.obj (Fin.last (k + 1))).1.len N hle ≫ h))) (1 : ℤ)) =
      ((-1 : ℤ) ^ (k + 2)) • Finsupp.single σ (1 : ℤ) := by
    simp_rw [nerveFace_last_coneSimplex, Fin.val_last, ← Finset.sum_smul]
    have haug : ∑ h ∈ (yN N).support, (yN N) h = 1 := chainAug_yN N
    rw [haug, one_smul]
  -- First part (`i.castSucc` for `i : Fin (k + 2)`): equals `HChain (∂ σ)`.
  have hpart1 :
      (∑ h ∈ (yN N).support,
        (yN N) h • ∑ i : Fin (k + 2),
          ((-1 : ℤ) ^ ((i.castSucc : Fin (k + 3)) : ℕ)) •
            Finsupp.single (nerveFace i.castSucc
              (coneSimplex F σ (prefixHom (σ.obj (Fin.last (k + 1))).1.len N hle ≫ h))) (1 : ℤ)) =
      HChain F N (nerveBoundary F.Elements k (Finsupp.single σ (1 : ℤ))) := by
    rw [nerveBoundary_single, HChain_finset_sum]
    simp_rw [HChain_smul, HChain_single, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc]
    have hpull : ∀ f : (DeltaInj.mk N ⟶ DeltaInj.mk (Kseq N)) → NerveChain F.Elements (k + 1),
        (∑ h ∈ (yN N).support, (yN N) h • ((-1 : ℤ) ^ (i : ℕ)) • f h) =
          ((-1 : ℤ) ^ (i : ℕ)) • ((yN N).sum fun h c => c • f h) := by
      intro f
      simp only [Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [smul_comm]
    rw [hpull]
    congr 1
    have hle_i : ((nerveFace i σ).obj (Fin.last k)).1.len ≤ N := hbd (i.succAbove (Fin.last k))
    rw [HSimplex, dif_pos hle_i]
    rcases lt_or_eq_of_le (Fin.le_last i) with hilt | rfl
    · refine Finsupp.sum_congr fun h _ => ?_
      rw [nerveFace_castSucc_lt_coneSimplex F σ i hilt hle hle_i h]
    · simp_rw [nerveFace_last_castSucc_coneSimplex]
      have hassoc : ∀ h : DeltaInj.mk N ⟶ DeltaInj.mk (Kseq N),
          lastEdgeVal F σ ≫ (prefixHom (σ.obj (Fin.last (k + 1))).1.len N hle ≫ h) =
            (lastEdgeVal F σ ≫ prefixHom (σ.obj (Fin.last (k + 1))).1.len N hle) ≫ h :=
        fun _ => (Category.assoc _ _ _).symm
      simp_rw [hassoc]
      exact sum_yN_comp hle_i
        (lastEdgeVal F σ ≫ prefixHom (σ.obj (Fin.last (k + 1))).1.len N hle)
        (prefixHom ((nerveFace (Fin.last (k + 1)) σ).obj (Fin.last k)).1.len N hle_i)
        (fun g => Finsupp.single (coneSimplex F (nerveFace (Fin.last (k + 1)) σ) g) (1 : ℤ))
  rw [hpart1, hpart2, nerveBoundary_single]

theorem vanishingNerveHomology_deltaInj (F : DeltaInj ⥤ Type) :
    VanishingNerveHomology F.Elements := by
  classical
  intro k z hz
  let N : ℕ := z.support.sup fun σ => Finset.univ.sup fun j : Fin (k + 2) => (σ.obj j).1.len
  have hbd : ∀ σ ∈ z.support, ∀ j : Fin (k + 2), (σ.obj j).1.len ≤ N := by
    intro σ hσ j
    exact le_trans (Finset.le_sup (f := fun j : Fin (k + 2) => (σ.obj j).1.len) (Finset.mem_univ j))
      (Finset.le_sup (f := fun σ => Finset.univ.sup fun j : Fin (k + 2) => (σ.obj j).1.len) hσ)
  let sgn : ℤ := (-1 : ℤ) ^ (k + 2)
  refine ⟨sgn • HChain F N z, ?_⟩
  have hhom : nerveBoundary F.Elements (k + 1) (HChain F N z) =
      HChain F N (nerveBoundary F.Elements k z) + sgn • z := by
    conv_lhs => rw [HChain, Finsupp.sum]
    rw [nerveBoundary_finset_sum]
    have hterm : ∀ σ ∈ z.support,
        nerveBoundary F.Elements (k + 1) (z σ • HSimplex F N σ) =
          z σ • HChain F N (nerveBoundary F.Elements k (Finsupp.single σ (1 : ℤ))) +
            sgn • Finsupp.single σ (z σ) := by
      intro σ hσ
      rw [nerveBoundary_smul, nerveBoundary_HSimplex F N k σ (hbd σ hσ), smul_add]
      congr 1
      rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [nerveBoundary, Finsupp.sum]
      rw [HChain_finset_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [HChain_smul, nerveBoundary_single]
    · rw [← Finset.smul_sum]
      exact congrArg (sgn • ·) (Finsupp.sum_single z)
  rw [nerveBoundary_smul, hhom, hz, show HChain F N (0 : NerveChain F.Elements k) = 0 by
      simp [HChain], zero_add, smul_smul]
  have hsgn : sgn * sgn = 1 := by
    dsimp [sgn]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hsgn, one_smul]

theorem preservesSetColimSpaces_deltaInj : PreservesSetColimSpaces DeltaInj :=
  fun F => ⟨preservesSetColimGrpd_deltaInj F, vanishingNerveHomology_deltaInj F⟩

theorem main_proof :
    ∃ (I : Type) (_ : SmallCategory I),
      ¬ IsCoproductOfFiltered I ∧
      PreservesSetColimGrpd I ∧
      PreservesSetColimSpaces I :=
  ⟨DeltaInj, inferInstance,
    not_isCoproductOfFiltered_deltaInj,
    preservesSetColimGrpd_deltaInj,
    preservesSetColimSpaces_deltaInj⟩
end OMA.Mo510578Proof

theorem OMA.solution : type_of% @OMA.S_mo_510578.main :=
  OMA.Mo510578Proof.main_proof
