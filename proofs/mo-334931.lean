import OMAStatements.S_mo_334931
import Mathlib

namespace OMA.W210

def T (x y z : ℕ) : Prop :=
  (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (z = 0 ∧ x = y) ∨
  (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y ≠ z ∧ x + z ≠ y ∧ y + z ≠ x)

lemma T_comm {x y z : ℕ} : T x y z ↔ T y x z := by unfold T; omega
lemma T_swap {x y z : ℕ} : T x y z ↔ T x z y := by unfold T; omega

lemma assoc_fwd {x y w v : ℕ} (h : ∃ u, T x y u ∧ T u w v) : ∃ t, T y w t ∧ T x t v := by
  obtain ⟨u, h1, h2⟩ := h
  unfold T at *
  by_cases hy : y = 0
  · exact ⟨w, by omega, by omega⟩
  by_cases hw : w = 0
  · exact ⟨y, by omega, by omega⟩
  by_cases hx : x = 0
  · exact ⟨v, by omega, by omega⟩
  by_cases hv : v = 0
  · exact ⟨x, by omega, by omega⟩
  exact ⟨x + y + w + v + 1, by omega, by omega⟩

lemma assoc_bwd {x y w v : ℕ} (h : ∃ t, T y w t ∧ T x t v) : ∃ u, T x y u ∧ T u w v := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨s, h3, h4⟩ := assoc_fwd (x := w) (y := y) (w := x) (v := v)
    ⟨t, T_comm.1 h1, T_comm.1 h2⟩
  exact ⟨s, T_comm.1 h3, T_comm.1 h4⟩

def sm (X Y : Set ℕ) : Set ℕ := {z | ∃ x ∈ X, ∃ y ∈ Y, T x y z}

lemma sm_comm (X Y : Set ℕ) : sm X Y = sm Y X := by
  ext z; constructor
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, T_comm.1 h⟩
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, T_comm.1 h⟩

lemma one_sm (X : Set ℕ) : sm {0} X = X := by
  ext z; constructor
  · rintro ⟨x, hx, y, hy, h⟩
    rw [Set.mem_singleton_iff] at hx; subst hx
    have : z = y := by unfold T at h; omega
    rw [this]; exact hy
  · intro hz; exact ⟨0, rfl, z, hz, by unfold T; omega⟩

lemma sm_one (X : Set ℕ) : sm X {0} = X := by rw [sm_comm, one_sm]

lemma sm_assoc (X Y W : Set ℕ) : sm (sm X Y) W = sm X (sm Y W) := by
  ext v; constructor
  · rintro ⟨u, ⟨x, hx, y, hy, h1⟩, w, hw, h2⟩
    obtain ⟨t, h3, h4⟩ := assoc_fwd ⟨u, h1, h2⟩
    exact ⟨x, hx, t, ⟨y, hy, w, hw, h3⟩, h4⟩
  · rintro ⟨x, hx, t, ⟨y, hy, w, hw, h3⟩, h4⟩
    obtain ⟨u, h1, h2⟩ := assoc_bwd ⟨t, h3, h4⟩
    exact ⟨u, ⟨x, hx, y, hy, h1⟩, w, hw, h2⟩

lemma sm_union (X Y Z : Set ℕ) : sm (X ∪ Y) Z = sm X Z ∪ sm Y Z := by
  ext v; constructor
  · rintro ⟨x, hx | hx, y, hy, h⟩
    · exact Or.inl ⟨x, hx, y, hy, h⟩
    · exact Or.inr ⟨x, hx, y, hy, h⟩
  · rintro (⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩)
    · exact ⟨x, Or.inl hx, y, hy, h⟩
    · exact ⟨x, Or.inr hx, y, hy, h⟩

lemma tarski (p q : Set ℕ) : sm p (sm p q)ᶜ ∪ qᶜ = qᶜ := by
  apply Set.union_eq_right.2
  rintro z ⟨x, hx, y, hy, h⟩ hz
  exact hy ⟨x, hx, z, hz, T_swap.1 h⟩

lemma sm_empty (X : Set ℕ) : sm X ∅ = ∅ := by
  ext z; simp [sm]

lemma big {X : Set ℕ} {a : ℕ} (ha : a ∈ X) (ha0 : a ≠ 0) : sm (sm X X) X = Set.univ := by
  ext z; simp only [Set.mem_univ, iff_true]
  by_cases hz : z = 0
  · exact ⟨a, ⟨a, ha, a, ha, by unfold T; omega⟩, a, ha, by unfold T; omega⟩
  · exact ⟨2 * a + z + 1, ⟨a, ha, a, ha, by unfold T; omega⟩, a, ha, by unfold T; omega⟩

lemma univ_sm {X : Set ℕ} {a : ℕ} (ha : a ∈ X) : sm Set.univ X = Set.univ := by
  ext z; simp only [Set.mem_univ, iff_true]
  by_cases hz : z = 0
  · exact ⟨a, trivial, a, ha, by unfold T; omega⟩
  · by_cases ha0 : a = 0
    · exact ⟨z, trivial, a, ha, by unfold T; omega⟩
    · exact ⟨z + 2 * a + 1, trivial, a, ha, by unfold T; omega⟩

lemma four (X : Set ℕ) : sm (sm (sm X X) X) X = sm (sm X X) X := by
  by_cases h : ∃ a ∈ X, a ≠ 0
  · obtain ⟨a, ha, ha0⟩ := h
    rw [big ha ha0, univ_sm ha]
  · push Not at h
    have hs : X ⊆ {0} := fun x hx => h x hx
    rcases Set.subset_singleton_iff_eq.1 hs with h0 | h0
    · subst h0; simp [sm_empty]
    · subst h0; simp [sm_one]

def L : BooleanSubalgebra (Set ℕ) where
  carrier := {s | s.Finite ∨ sᶜ.Finite}
  supClosed' := by
    rintro a (ha | ha) b (hb | hb)
    · exact Or.inl (ha.union hb)
    · exact Or.inr (hb.subset (by intro x; simp only [Set.sup_eq_union, Set.inf_eq_inter, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto))
    · exact Or.inr (ha.subset (by intro x; simp only [Set.sup_eq_union, Set.inf_eq_inter, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto))
    · exact Or.inr (ha.subset (by intro x; simp only [Set.sup_eq_union, Set.inf_eq_inter, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto))
  infClosed' := by
    rintro a (ha | ha) b (hb | hb)
    · exact Or.inl (ha.subset (by intro x; simp only [Set.sup_eq_union, Set.inf_eq_inter, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto))
    · exact Or.inl (ha.subset (by intro x; simp only [Set.sup_eq_union, Set.inf_eq_inter, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto))
    · exact Or.inl (hb.subset (by intro x; simp only [Set.sup_eq_union, Set.inf_eq_inter, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto))
    · exact Or.inr ((ha.union hb).subset (by intro x; simp only [Set.sup_eq_union, Set.inf_eq_inter, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto))
  compl_mem' := by
    rintro a (ha | ha)
    · exact Or.inr (by simpa using ha)
    · exact Or.inl ha
  bot_mem' := Or.inl Set.finite_empty

lemma memL {s : Set ℕ} : s ∈ L ↔ s.Finite ∨ sᶜ.Finite := Iff.rfl

lemma sm_mem {X Y : Set ℕ} (hX : X ∈ L) (hY : Y ∈ L) : sm X Y ∈ L := by
  by_cases h : ∃ a ∈ X, a ≠ 0
  · obtain ⟨a, ha, ha0⟩ := h
    by_cases h' : ∃ b ∈ Y, b ≠ 0
    · obtain ⟨b, hb, hb0⟩ := h'
      refine Or.inr ((Set.finite_Iic (a + b)).subset ?_)
      intro z hz
      simp only [Set.mem_Iic]
      by_contra hc
      exact hz ⟨a, ha, b, hb, by unfold T; omega⟩
    · push Not at h'
      rcases Set.subset_singleton_iff_eq.1 (fun x hx => h' x hx) with h0 | h0
      · rw [h0, sm_empty]; exact Or.inl Set.finite_empty
      · rw [h0, sm_one]; exact hX
  · push Not at h
    rcases Set.subset_singleton_iff_eq.1 (fun x hx => h x hx) with h0 | h0
    · rw [h0, sm_comm, sm_empty]; exact Or.inl Set.finite_empty
    · rw [h0, one_sm]; exact hY

instance instMonoid : Monoid L where
  mul a b := ⟨sm a b, sm_mem a.2 b.2⟩
  one := ⟨{0}, Or.inl (Set.finite_singleton 0)⟩
  mul_assoc a b c := Subtype.ext (sm_assoc a b c)
  one_mul a := Subtype.ext (one_sm a)
  mul_one a := Subtype.ext (sm_one a)

lemma val_mul (a b : L) : ((a * b : L) : Set ℕ) = sm a b := rfl

def sing (n : ℕ) : L := ⟨{n}, Or.inl (Set.finite_singleton n)⟩

lemma one_eq : (1 : L) = sing 0 := rfl

theorem gen : ∀ S : Set L, (∀ x ∈ ({sing 1} : Finset L), x ∈ S) → (1 : L) ∈ S →
    (∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) →
    (∀ x ∈ S, xᶜ ∈ S) →
    (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) →
    (∀ x ∈ S, x ∈ S) → S = Set.univ := by
  intro S hg h1 hsup hcompl hmul _
  have hs1 : sing 1 ∈ S := hg _ (Finset.mem_singleton_self _)
  have hsing : ∀ n, sing n ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => exact h1
      | 1, _ => exact hs1
      | m + 2, ih =>
        have e : sing (m + 2) = ((sing 1 * sing (m + 1) ⊔ sing 0) ⊔ sing m)ᶜ := by
          apply Subtype.ext
          ext z
          change z = m + 2 ↔ ¬ ((sm {1} {m + 1} ∪ {0}) ∪ {m} : Set ℕ) z
          simp only [sm, Set.mem_singleton_iff, exists_eq_left]
          change z = m + 2 ↔ ¬ ((T 1 (m + 1) z ∨ z = 0) ∨ z = m)
          unfold T; omega
        rw [e]
        exact hcompl _ (hsup _ (hsup _ (hmul _ hs1 _ (ih _ (by omega))) _ (ih _ (by omega)))
          _ (ih _ (by omega)))
  have hbot : (⊥ : L) ∈ S := by
    have : (⊥ : L) = ((1 : L) ⊔ (1 : L)ᶜ)ᶜ := by simp
    rw [this]; exact hcompl _ (hsup _ h1 _ (hcompl _ h1))
  have hfin : ∀ t : Finset ℕ, ∀ h : (t : Set ℕ) ∈ L, (⟨t, h⟩ : L) ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro h; convert hbot; simp
    | insert a t _ ih =>
      intro h
      have e : (⟨(insert a t : Finset ℕ), h⟩ : L) = sing a ⊔ ⟨t, Or.inl t.finite_toSet⟩ := by
        apply Subtype.ext; simp [sing]
      rw [e]; exact hsup _ (hsing a) _ (ih _)
  apply Set.eq_univ_of_forall
  rintro ⟨s, hs⟩
  rcases hs with hs | hs
  · have := hfin hs.toFinset (by simp [memL, hs])
    simpa using this
  · have := hcompl _ (hfin hs.toFinset (by simp [memL, hs]))
    convert this using 1
    apply Subtype.ext; simp

lemma inf_L : Infinite L :=
  Infinite.of_injective sing (fun a b h => by
    have := congrArg Subtype.val h
    simpa [sing] using this)

lemma cyc (p : L) : (Set.range fun k : ℕ ↦ p ^ k).Finite := by
  have h4 : p ^ 4 = p ^ 3 := by
    apply Subtype.ext
    simp only [pow_succ, pow_zero, one_mul, val_mul]
    exact four _
  have hk : ∀ k, p ^ (k + 3) = p ^ 3 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ, ih, ← pow_succ, h4]
  apply ((Finset.range 4).finite_toSet.image (fun k => p ^ k)).subset
  rintro _ ⟨k, rfl⟩
  by_cases hk3 : k < 4
  · exact ⟨k, by simpa using hk3, rfl⟩
  · refine ⟨3, by simp, ?_⟩
    show p ^ 3 = p ^ k
    rw [show k = (k - 3) + 3 by omega]
    exact (hk _).symm

end OMA.W210

theorem OMA.solution : type_of% @OMA.S_mo_334931.main :=
  ⟨OMA.W210.L, inferInstance, inferInstance, id, {OMA.W210.sing 1}, OMA.W210.inf_L,
    OMA.W210.gen, fun _ => rfl,
    fun _ _ => Subtype.ext (OMA.W210.sm_comm _ _), fun _ _ => rfl,
    fun _ _ _ => Subtype.ext (OMA.W210.sm_union _ _ _),
    fun _ _ => Subtype.ext (OMA.W210.tarski _ _), OMA.W210.cyc⟩

