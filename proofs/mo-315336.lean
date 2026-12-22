import OMAStatements.S_mo_315336
import Mathlib

-- Problem: Does there exist a continuous path between two sets of oriented basis for a vector space out of a collection of subspaces?
-- Statement: statements/mo-315336.lean (declaration OMA.S_mo_315336.main)
-- Credit: @mjkang-estrella

open Module

namespace OMA.S_mo_315336

section Rado
variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [DecidableEq ι]

/-- The vectors `x i`, `i ∈ s`, are linearly independent modulo `U`. -/
def IndepMod (U : Submodule K E) (s : Finset ι) (x : ι → E) : Prop :=
  ∀ c : ι → K, (∑ i ∈ s, c i • x i) ∈ U → ∀ i ∈ s, c i = 0

theorem rado_aux (W : ι → Submodule K E) (N : ℕ) : ∀ (s : Finset ι), s.card ≤ N →
    ∀ U : Submodule K E,
    (∀ t ⊆ s, t.card + finrank K U ≤ finrank K ↥(U ⊔ t.sup W)) →
    ∃ x : ι → E, (∀ i ∈ s, x i ∈ W i) ∧ IndepMod U s x := by
  induction N with
  | zero =>
    intro s hs U _
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨0, by simp, by intro c _ i hi; simp at hi⟩
  | succ N ih =>
    intro s hs U hU
    by_cases htight : ∃ t ⊆ s, t.Nonempty ∧ t ≠ s ∧
        t.card + finrank K U = finrank K ↥(U ⊔ t.sup W)
    · obtain ⟨t, hts, htne, hts', heq⟩ := htight
      have htcard : t.card < s.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hts, hts'⟩)
      obtain ⟨x, hxW, hxI⟩ := ih t (by omega) U (fun t' ht' => hU t' (ht'.trans hts))
      set U' := U ⊔ t.sup W with hU'
      have hsd : (s \ t).card ≤ N := by
        rw [Finset.card_sdiff_of_subset hts]
        have := htne.card_pos; omega
      obtain ⟨x', hx'W, hx'I⟩ := ih (s \ t) hsd U' (by
        intro t' ht'
        have hdisj : Disjoint t t' := by
          rw [Finset.disjoint_left]; intro a hat hat'
          have := ht' hat'; rw [Finset.mem_sdiff] at this; exact this.2 hat
        have h1 := hU (t ∪ t') (Finset.union_subset hts (ht'.trans Finset.sdiff_subset))
        rw [Finset.card_union_of_disjoint hdisj, Finset.sup_union] at h1
        have : U ⊔ (t.sup W ⊔ t'.sup W) = U' ⊔ t'.sup W := by rw [hU', sup_assoc]
        rw [this] at h1
        rw [← heq]; omega)
      refine ⟨fun i => if i ∈ t then x i else x' i, ?_, ?_⟩
      · intro i hi
        by_cases hit : i ∈ t
        · simp only [hit, if_true]; exact hxW i hit
        · simp only [hit, if_false]; exact hx'W i (Finset.mem_sdiff.mpr ⟨hi, hit⟩)
      · intro c hc
        have hsplit : ∑ i ∈ s, c i • (if i ∈ t then x i else x' i) =
            (∑ i ∈ s \ t, c i • x' i) + ∑ i ∈ t, c i • x i := by
          rw [← Finset.sum_sdiff hts]
          congr 1
          · apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_sdiff] at hi; simp [hi.2]
          · apply Finset.sum_congr rfl; intro i hi; simp [hi]
        rw [hsplit] at hc
        have hxt : (∑ i ∈ t, c i • x i) ∈ U' := by
          apply Submodule.sum_mem; intro i hi
          apply Submodule.smul_mem
          exact Submodule.mem_sup_right (Finset.le_sup (f := W) hi (hxW i hi))
        have hx't : (∑ i ∈ s \ t, c i • x' i) ∈ U' := by
          have := Submodule.sub_mem _ (Submodule.mem_sup_left hc : _ ∈ U') hxt
          simpa using this
        have hc1 := hx'I c hx't
        have hzero : (∑ i ∈ s \ t, c i • x' i) = 0 :=
          Finset.sum_eq_zero (fun i hi => by simp [hc1 i hi])
        rw [hzero, zero_add] at hc
        have hc2 := hxI c hc
        intro i hi
        by_cases hit : i ∈ t
        · exact hc2 i hit
        · exact hc1 i (Finset.mem_sdiff.mpr ⟨hi, hit⟩)
    · push Not at htight
      rcases s.eq_empty_or_nonempty with hs0 | ⟨i0, hi0⟩
      · subst hs0; exact ⟨0, by simp, by intro c _ i hi; simp at hi⟩
      · have h1 := hU {i0} (by simpa using hi0)
        rw [Finset.card_singleton, Finset.sup_singleton] at h1
        obtain ⟨v, hvW, hvU⟩ : ∃ v ∈ W i0, v ∉ U := by
          by_contra hcon; push Not at hcon
          have : U ⊔ W i0 = U := sup_eq_left.mpr hcon
          rw [this] at h1; omega
        have hv0 : v ≠ 0 := by rintro rfl; exact hvU U.zero_mem
        set U' := U ⊔ Submodule.span K {v} with hU'def
        have hU'le : finrank K U' ≤ finrank K U + 1 := by
          calc finrank K U' ≤ finrank K U + finrank K (Submodule.span K {v}) :=
                Submodule.finrank_add_le_finrank_add_finrank _ _
            _ = finrank K U + 1 := by rw [finrank_span_singleton hv0]
        obtain ⟨x', hx'W, hx'I⟩ := ih (s.erase i0)
          (by rw [Finset.card_erase_of_mem hi0]; omega) U' (by
          intro t' ht'
          rcases t'.eq_empty_or_nonempty with h0 | hne
          · subst h0; rw [Finset.sup_empty, sup_bot_eq, Finset.card_empty, zero_add]
          · have hsub : t' ⊆ s := ht'.trans (Finset.erase_subset _ _)
            have hne' : t' ≠ s := by
              intro h; rw [h] at ht'; exact (Finset.notMem_erase i0 s) (ht' hi0)
            have h2 := hU t' hsub
            have h3 := htight t' hsub hne hne'
            have hmono : finrank K ↥(U ⊔ t'.sup W) ≤ finrank K ↥(U' ⊔ t'.sup W) :=
              Submodule.finrank_mono (sup_le_sup_right le_sup_left _)
            omega)
        refine ⟨Function.update x' i0 v, ?_, ?_⟩
        · intro i hi
          by_cases h : i = i0
          · subst h; simpa using hvW
          · rw [Function.update_of_ne h]; exact hx'W i (Finset.mem_erase.mpr ⟨h, hi⟩)
        · intro c hc
          rw [← Finset.add_sum_erase s _ hi0] at hc
          simp only [Function.update_self] at hc
          have hrest : ∑ i ∈ s.erase i0, c i • Function.update x' i0 v i =
              ∑ i ∈ s.erase i0, c i • x' i :=
            Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
          rw [hrest] at hc
          have hvU' : c i0 • v ∈ U' :=
            Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
          have h2 : (∑ i ∈ s.erase i0, c i • x' i) ∈ U' := by
            have := Submodule.sub_mem _ (Submodule.mem_sup_left hc : _ ∈ U') hvU'
            simpa using this
          have hc1 := hx'I c h2
          have hzero : (∑ i ∈ s.erase i0, c i • x' i) = 0 :=
            Finset.sum_eq_zero (fun i hi => by simp [hc1 i hi])
          rw [hzero, add_zero] at hc
          have hci0 : c i0 = 0 := by
            by_contra hne
            exact hvU ((Submodule.smul_mem_iff U hne).mp hc)
          intro i hi
          by_cases h : i = i0
          · subst h; exact hci0
          · exact hc1 i (Finset.mem_erase.mpr ⟨h, hi⟩)

/-- Rado's theorem for subspaces: Hall's condition gives a linearly independent transversal. -/
theorem rado [Fintype ι] (W : ι → Submodule K E)
    (h : ∀ t : Finset ι, t.card ≤ finrank K ↥(t.sup W)) :
    ∃ x : ι → E, (∀ i, x i ∈ W i) ∧ LinearIndependent K x := by
  obtain ⟨x, hxW, hxI⟩ := rado_aux W (Finset.univ : Finset ι).card Finset.univ le_rfl ⊥
    (by intro t _; rw [bot_sup_eq, finrank_bot, add_zero]; exact h t)
  refine ⟨x, fun i => hxW i (Finset.mem_univ i), ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  exact hxI g (by simpa using hg) i (Finset.mem_univ i)

end Rado

section Step1

theorem finrank_sup_le {n m : ℕ} (V : Fin n → Submodule ℝ (Fin n → ℝ))
    (hdim : ∀ j, finrank ℝ (V j) = m) (r : Finset (Fin n)) :
    finrank ℝ ↥(r.sup V) ≤ m * r.card := by
  induction r using Finset.induction_on with
  | empty => simp
  | insert a r har ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem har]
    calc finrank ℝ ↥(V a ⊔ r.sup V) ≤ finrank ℝ (V a) + finrank ℝ ↥(r.sup V) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ m + m * r.card := by rw [hdim a]; omega
      _ = m * (r.card + 1) := by ring

theorem step1 {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) (V : Fin n → Submodule ℝ (Fin n → ℝ))
    (hdim : ∀ j, finrank ℝ (V j) = m)
    (hspan : ∀ S : Finset (Fin n), S.card = ⌈(n : ℝ) / m⌉₊ → ⨆ j ∈ S, V j = ⊤)
    (t : Finset (Fin n)) (htne : t.Nonempty) (htn : t.card < n) :
    t.card + 1 ≤ finrank ℝ ↥(t.sup V) := by
  set k := ⌈(n : ℝ) / m⌉₊ with hk
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk1 : m * k < n + m := by
    have h1 : (k : ℝ) < (n : ℝ) / m + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (m : ℝ) * k < n + m := by
      have := (lt_div_iff₀ hmpos).mp (by linarith : (k : ℝ) - 1 < (n : ℝ) / m)
      nlinarith
    exact_mod_cast h2
  have hkn : k ≤ n := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hmpos]
    have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hspan' : ∀ S : Finset (Fin n), S.card = k → S.sup V = ⊤ := by
    intro S hS; rw [Finset.sup_eq_iSup]; exact hspan S hS
  have htop : finrank ℝ ↥(⊤ : Submodule ℝ (Fin n → ℝ)) = n := by
    rw [finrank_top]; simp
  obtain ⟨j0, hj0⟩ := htne
  have hX_m : m ≤ finrank ℝ ↥(t.sup V) := by
    rw [← hdim j0]
    exact Submodule.finrank_mono (Finset.le_sup (f := V) hj0)
  by_cases hck : k ≤ t.card
  · obtain ⟨S, hSt, hScard⟩ := Finset.exists_subset_card_eq hck
    have : t.sup V = ⊤ := by
      apply eq_top_iff.mpr
      rw [← hspan' S hScard]
      exact Finset.sup_mono hSt
    rw [this, htop]; omega
  · push Not at hck
    obtain ⟨S, htS, -, hScard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ t)
      hck.le (by simpa using hkn)
    have hSeq : S = t ∪ (S \ t) := (Finset.union_sdiff_of_subset htS).symm
    have htop' : (t ∪ (S \ t)).sup V = ⊤ := by rw [← hSeq]; exact hspan' S hScard
    rw [Finset.sup_union] at htop'
    have hle : n ≤ finrank ℝ ↥(t.sup V) + m * (S \ t).card := by
      have := Submodule.finrank_add_le_finrank_add_finrank (t.sup V) ((S \ t).sup V)
      rw [htop', htop] at this
      have := finrank_sup_le V hdim (S \ t)
      omega
    have hcard : (S \ t).card + t.card = k := by
      rw [Finset.card_sdiff_of_subset htS]; omega
    set X := finrank ℝ ↥(t.sup V)
    set c := t.card
    set d := (S \ t).card
    have hc1 : 1 ≤ c := Finset.card_pos.mpr ⟨j0, hj0⟩
    rcases Nat.eq_or_lt_of_le hc1 with h | h
    · omega
    · have e1 : m * k = m * c + m * d := by rw [← hcard]; ring
      have e2 : 2 * (c - 1) ≤ m * (c - 1) := Nat.mul_le_mul_right _ hm
      have e3 : m * (c - 1) + m = m * c := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega

theorem card_lt_of_notMem {n : ℕ} (t : Finset (Fin n)) (a : Fin n) (ha : a ∉ t) : t.card < n := by
  have : t ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => ha (h ▸ Finset.mem_univ a))
  simpa using Finset.card_lt_card this

theorem witness {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) (V : Fin n → Submodule ℝ (Fin n → ℝ))
    (hdim : ∀ j, finrank ℝ (V j) = m)
    (hspan : ∀ S : Finset (Fin n), S.card = ⌈(n : ℝ) / m⌉₊ → ⨆ j ∈ S, V j = ⊤)
    (a b : Fin n) (hab : a ≠ b) :
    ∃ y : Fin n → (Fin n → ℝ), (∀ j, y j ∈ Function.update V a (V b) j) ∧
      LinearIndependent ℝ y := by
  apply rado
  intro t
  rcases t.eq_empty_or_nonempty with h0 | hne
  · subst h0; simp
  by_cases hat : a ∈ t
  · set t'' := insert b (t.erase a) with ht''
    have heq : t.sup (Function.update V a (V b)) = t''.sup V := by
      conv_lhs => rw [← Finset.insert_erase hat]
      rw [Finset.sup_insert, Function.update_self, ht'', Finset.sup_insert]
      congr 1
      apply Finset.sup_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hnot : a ∉ t'' := by
      rw [ht'', Finset.mem_insert, not_or]
      exact ⟨hab, Finset.notMem_erase a t⟩
    have h1 := step1 hm hmn V hdim hspan t'' (Finset.insert_nonempty _ _)
      (card_lt_of_notMem t'' a hnot)
    have h2 : (t.erase a).card ≤ t''.card := Finset.card_le_card (Finset.subset_insert _ _)
    have h3 := Finset.card_erase_of_mem hat
    have h4 := hne.card_pos
    rw [heq]; omega
  · have heq : t.sup (Function.update V a (V b)) = t.sup V := by
      apply Finset.sup_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ a from fun h => hat (h ▸ hj))]
    have h1 := step1 hm hmn V hdim hspan t hne (card_lt_of_notMem t a hat)
    rw [heq]; omega

end Step1

end OMA.S_mo_315336

namespace OMA.S_mo_315336

section Det

variable {n : ℕ}

/-- Tuples of `n` vectors of `ℝⁿ`. -/
abbrev Tup (n : ℕ) := Fin n → (Fin n → ℝ)

/-- Determinant of the matrix whose rows are the vectors of the tuple. -/
noncomputable def D (x : Tup n) : ℝ := (Matrix.of x).det

/-- The determinant as a linear function of the `i`-th vector. -/
noncomputable def rowLin (x : Tup n) (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap.toLinearMap x i

theorem rowLin_apply (x : Tup n) (i : Fin n) (v : Fin n → ℝ) :
    rowLin x i v = D (Function.update x i v) := rfl

theorem D_eq_zero_of_eq (x : Tup n) {i j : Fin n} (hij : i ≠ j) (h : x i = x j) : D x = 0 :=
  Matrix.det_zero_of_row_eq hij h

theorem D_ne_zero_iff (x : Tup n) : D x ≠ 0 ↔ LinearIndependent ℝ x := by
  have := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of x))
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at this
  exact this.symm

theorem span_top_of_D_ne_zero (x : Tup n) (h : D x ≠ 0) :
    Submodule.span ℝ (Set.range x) = ⊤ := by
  have hli := (D_ne_zero_iff x).mp h
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

theorem continuous_D : Continuous (fun x : Tup n => D x) := by
  unfold D
  exact Continuous.matrix_det continuous_id

/-- `β x i q a b` : the determinant of `x` with `a` in slot `i` and `b` in slot `q`. -/
noncomputable def β (x : Tup n) (i q : Fin n) (a b : Fin n → ℝ) : ℝ :=
  D (Function.update (Function.update x i a) q b)

variable (x : Tup n) {i q : Fin n}

theorem β_eq_rowLin_left (hiq : i ≠ q) (a b : Fin n → ℝ) :
    β x i q a b = rowLin (Function.update x q b) i a := by
  rw [rowLin_apply, β, Function.update_comm hiq]

theorem β_linL (hiq : i ≠ q) (s t : ℝ) (a a' b : Fin n → ℝ) :
    β x i q (s • a + t • a') b = s * β x i q a b + t * β x i q a' b := by
  simp only [β_eq_rowLin_left x hiq, map_add, map_smul, smul_eq_mul]

theorem β_linR (hiq : i ≠ q) (s t : ℝ) (a b b' : Fin n → ℝ) :
    β x i q a (s • b + t • b') = s * β x i q a b + t * β x i q a b' := by
  simp only [β, ← rowLin_apply, map_add, map_smul, smul_eq_mul]

theorem β_addR (hiq : i ≠ q) (a b b' : Fin n → ℝ) :
    β x i q a (b + b') = β x i q a b + β x i q a b' := by
  simpa using β_linR x hiq 1 1 a b b'

theorem β_self (hiq : i ≠ q) (a : Fin n → ℝ) : β x i q a a = 0 := by
  apply D_eq_zero_of_eq _ hiq
  rw [Function.update_of_ne hiq, Function.update_self, Function.update_self]

theorem β_swap (hiq : i ≠ q) (a b : Fin n → ℝ) : β x i q a b = - β x i q b a := by
  have h := β_self x hiq (a + b)
  have e1 : β x i q (a + b) (a + b) =
      β x i q a a + β x i q a b + (β x i q b a + β x i q b b) := by
    have := β_linL x hiq 1 1 a b (a + b)
    simp only [one_smul, one_mul] at this
    rw [this, β_addR x hiq, β_addR x hiq]
  rw [e1, β_self x hiq, β_self x hiq] at h
  linarith

theorem β_other (hiq : i ≠ q) {j : Fin n} (hji : j ≠ i) (hjq : j ≠ q) (b : Fin n → ℝ) :
    β x i q (x j) b = 0 := by
  apply D_eq_zero_of_eq _ (Ne.symm hji)
  rw [Function.update_of_ne hiq, Function.update_self, Function.update_of_ne hjq,
    Function.update_of_ne hji]

/-- Plücker-type identity for the rank-two form `β`. -/
theorem plucker (hiq : i ≠ q) {r r' : Fin n → ℝ} (hrr : β x i q r r' ≠ 0) (a b : Fin n → ℝ) :
    β x i q r r' * β x i q a b = β x i q a r' * β x i q r b - β x i q a r * β x i q r' b := by
  set Y := Function.update (Function.update x i r) q r' with hY
  have hspan := span_top_of_D_ne_zero Y hrr
  let L : (Fin n → ℝ) → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun c => rowLin (Function.update x q c) i
  have hL : ∀ c a, L c a = β x i q a c := fun c a => (β_eq_rowLin_left x hiq a c).symm
  let F : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (β x i q r r') • L b - (β x i q r b) • L r' + (β x i q r' b) • L r
  have hF : F = 0 := by
    apply LinearMap.ext_on_range hspan
    intro j
    simp only [F, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, hL,
      smul_eq_mul, LinearMap.zero_apply]
    by_cases hjq : j = q
    · subst hjq
      rw [hY, Function.update_self, β_self x hiq r', β_swap x hiq r' r]; ring
    by_cases hji : j = i
    · subst hji
      rw [hY, Function.update_of_ne hiq, Function.update_self, β_self x hiq r]; ring
    · rw [hY, Function.update_of_ne hjq, Function.update_of_ne hji,
        β_other x hiq hji hjq, β_other x hiq hji hjq, β_other x hiq hji hjq]; ring
  have := congrArg (fun f => f a) hF
  simp only [F, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, hL,
    smul_eq_mul, LinearMap.zero_apply] at this
  linarith

end Det

section Slot

variable {n : ℕ}

/-- Partial tuples (slot `q` ignored) that can be completed to a basis by a vector of `V q`. -/
def Gset (V : Fin n → Submodule ℝ (Fin n → ℝ)) (q : Fin n) : Set (Tup n) :=
  {x | (∀ j, j ≠ q → x j ∈ V j) ∧ ∃ v ∈ V q, D (Function.update x q v) ≠ 0}

theorem Gset_congr (V : Fin n → Submodule ℝ (Fin n → ℝ)) (q : Fin n) {x y : Tup n}
    (hxy : ∀ j, j ≠ q → x j = y j) (hx : x ∈ Gset V q) : y ∈ Gset V q := by
  obtain ⟨h1, v, hv, hD⟩ := hx
  have e : Function.update x q v = Function.update y q v := by
    funext j
    by_cases hj : j = q
    · subst hj; simp
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, hxy j hj]
  refine ⟨fun j hj => hxy j hj ▸ h1 j hj, v, hv, e ▸ hD⟩

theorem segment_apply_eq {X : Type*} {x y z : X → (Fin n → ℝ)} (h : z ∈ segment ℝ x y) (j : X)
    (hj : x j = y j) : z j = x j := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := h
  simp only [Pi.add_apply, Pi.smul_apply, hj]
  rw [← add_smul, hst, one_smul]

theorem joined_q (V : Fin n → Submodule ℝ (Fin n → ℝ)) (q : Fin n) {x y : Tup n}
    (hx : x ∈ Gset V q) (hxy : ∀ j, j ≠ q → x j = y j) : JoinedIn (Gset V q) x y := by
  apply JoinedIn.of_segment_subset
  intro z hz
  exact Gset_congr V q (fun j hj => (segment_apply_eq hz j (hxy j hj)).symm) hx

theorem update_segment (x : Tup n) (i : Fin n) (c0 c1 : Fin n → ℝ) (s t : ℝ) (hst : s + t = 1) :
    s • Function.update x i c0 + t • Function.update x i c1 =
      Function.update x i (s • c0 + t • c1) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hj]
    rw [← add_smul, hst, one_smul]

theorem slot_change (V : Fin n → Submodule ℝ (Fin n → ℝ)) {q i : Fin n} (hiq : i ≠ q)
    (x : Tup n) (hx : ∀ j, j ≠ q → j ≠ i → x j ∈ V j)
    {a0 a1 : Fin n → ℝ} (ha0 : a0 ∈ V i) (ha1 : a1 ∈ V i)
    (hg0 : Function.update x i a0 ∈ Gset V q) (hg1 : Function.update x i a1 ∈ Gset V q)
    {p p' : Fin n → ℝ} (hp : p ∈ V i) (hp' : p' ∈ V i) (hpp : β x i q p p' ≠ 0)
    {r r' : Fin n → ℝ} (hr : r ∈ V q) (hr' : r' ∈ V q) (hrr : β x i q r r' ≠ 0) :
    JoinedIn (Gset V q) (Function.update x i a0) (Function.update x i a1) := by
  -- a vector `c ∈ V i` with `β c ≠ 0` gives a point of `G`
  have good : ∀ c ∈ V i, ∀ b, β x i q c b ≠ 0 → Function.update x i c ∈ Gset V q := by
    intro c hc b hb
    refine ⟨fun j hj => ?_, ?_⟩
    · by_cases hji : j = i
      · subst hji; rw [Function.update_self]; exact hc
      · rw [Function.update_of_ne hji]; exact hx j hj hji
    · by_cases h1 : β x i q c r = 0
      · by_cases h2 : β x i q c r' = 0
        · exfalso
          have := plucker x hiq hrr c b
          rw [h1, h2] at this
          simp only [zero_mul, sub_zero] at this
          exact hb ((mul_eq_zero.mp this).resolve_left hrr)
        · exact ⟨r', hr', h2⟩
      · exact ⟨r, hr, h1⟩
  have inv : ∀ c, Function.update x i c ∈ Gset V q → ∃ b, β x i q c b ≠ 0 := by
    rintro c ⟨-, v, -, hv⟩
    exact ⟨v, hv⟩
  have seg : ∀ c0 c1, c0 ∈ V i → c1 ∈ V i → β x i q c0 c1 ≠ 0 →
      JoinedIn (Gset V q) (Function.update x i c0) (Function.update x i c1) := by
    intro c0 c1 hc0 hc1 h01
    apply JoinedIn.of_segment_subset
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    rw [update_segment x i c0 c1 s t hst]
    have hmem : s • c0 + t • c1 ∈ V i := (V i).add_mem ((V i).smul_mem s hc0) ((V i).smul_mem t hc1)
    by_cases hs0 : s = 0
    · have ht1 : t = 1 := by linarith
      apply good _ hmem c0
      rw [β_linL x hiq, β_self x hiq, β_swap x hiq c1 c0, hs0, ht1]
      simpa using h01
    · apply good _ hmem c1
      rw [β_linL x hiq, β_self x hiq]
      simpa [hs0] using h01
  have side : ∀ c, Function.update x i c ∈ Gset V q →
      β x i q c p ≠ 0 ∨ β x i q c p' ≠ 0 := by
    intro c hc
    obtain ⟨b, hb⟩ := inv c hc
    by_contra hcon
    push Not at hcon
    have := plucker x hiq hpp c b
    rw [hcon.1, hcon.2] at this
    simp only [zero_mul, sub_zero] at this
    exact hb ((mul_eq_zero.mp this).resolve_left hpp)
  by_cases h01 : β x i q a0 a1 ≠ 0
  · exact seg a0 a1 ha0 ha1 h01
  have key : ∃ c ∈ V i, β x i q a0 c ≠ 0 ∧ β x i q a1 c ≠ 0 := by
    have s0 := side a0 hg0
    have s1 := side a1 hg1
    by_cases e1 : β x i q a0 p ≠ 0 ∧ β x i q a1 p ≠ 0
    · exact ⟨p, hp, e1⟩
    by_cases e2 : β x i q a0 p' ≠ 0 ∧ β x i q a1 p' ≠ 0
    · exact ⟨p', hp', e2⟩
    refine ⟨p + p', (V i).add_mem hp hp', ?_⟩
    rw [β_addR x hiq, β_addR x hiq]
    by_cases hA : β x i q a0 p = 0
    · have hB0 : β x i q a0 p' ≠ 0 := s0.resolve_left (not_not.mpr hA)
      have hB1 : β x i q a1 p' = 0 := by by_contra h; exact e2 ⟨hB0, h⟩
      have hA1 : β x i q a1 p ≠ 0 := s1.resolve_right (not_not.mpr hB1)
      rw [hA, hB1]; simp [hB0, hA1]
    · have hA1 : β x i q a1 p = 0 := by by_contra h; exact e1 ⟨hA, h⟩
      have hB1 : β x i q a1 p' ≠ 0 := s1.resolve_left (not_not.mpr hA1)
      have hB0 : β x i q a0 p' = 0 := by by_contra h; exact e2 ⟨h, hB1⟩
      rw [hA1, hB0]; simp [hA, hB1]
  obtain ⟨c, hc, hc0, hc1⟩ := key
  refine (seg a0 c ha0 hc hc0).trans (seg c a1 hc ha1 ?_)
  rw [β_swap x hiq]; exact neg_ne_zero.mpr hc1

end Slot

end OMA.S_mo_315336

namespace OMA.S_mo_315336

section Poly

variable {n : ℕ}

theorem det_affine_poly (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, P.eval t = (A + t • B).det := by
  refine ⟨(A.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C).det,
    fun t => ?_⟩
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  ring

theorem det_affine_finite (A B : Matrix (Fin n) (Fin n) ℝ) (t0 : ℝ)
    (h : (A + t0 • B).det ≠ 0) : {t : ℝ | (A + t • B).det = 0}.Finite := by
  obtain ⟨P, hP⟩ := det_affine_poly A B
  have hP0 : P ≠ 0 := by
    rintro rfl; apply h; rw [← hP]; simp
  have := Polynomial.finite_setOfPred_isRoot hP0
  convert this using 2 with t
  simp [Polynomial.IsRoot, hP]

theorem exists_good_t {ι : Type*} (s : Finset ι) (A B : ι → Matrix (Fin n) (Fin n) ℝ)
    (t0 : ι → ℝ) (h : ∀ i ∈ s, (A i + t0 i • B i).det ≠ 0) (T : Set ℝ) (hT : T.Infinite) :
    ∃ t ∈ T, ∀ i ∈ s, (A i + t • B i).det ≠ 0 := by
  have hfin : (⋃ i ∈ (s : Set ι), {t : ℝ | (A i + t • B i).det = 0}).Finite :=
    Set.Finite.biUnion s.finite_toSet
      (fun i hi => det_affine_finite (A i) (B i) (t0 i) (h i (Finset.mem_coe.mp hi)))
  obtain ⟨t, htT, htn⟩ := (hT.sdiff hfin).nonempty
  refine ⟨t, htT, fun i hi hdet => htn ?_⟩
  exact Set.mem_biUnion (Finset.mem_coe.mpr hi) hdet

/-- Replace the slots in `S` by those of `c`. -/
def repl (S : Finset (Fin n)) (c x : Tup n) : Tup n := fun j => if j ∈ S then c j else x j

theorem repl_affine (S : Finset (Fin n)) (c X Y : Tup n) (t : ℝ) :
    repl S c (X + t • Y) = repl S c X + t • repl S 0 Y := by
  funext j; by_cases hj : j ∈ S <;> simp [repl, hj]

theorem det_repl_affine (S : Finset (Fin n)) (c X Y : Tup n) (t : ℝ) :
    (Matrix.of (repl S c X) + t • Matrix.of (repl S 0 Y)).det = D (repl S c (X + t • Y)) := by
  rw [repl_affine]; rfl

theorem repl_repl_zero (S : Finset (Fin n)) (c y : Tup n) : repl S c (repl S 0 y) = repl S c y := by
  funext j; by_cases hj : j ∈ S <;> simp [repl, hj]

theorem repl_self (S : Finset (Fin n)) (y : Tup n) : repl S y y = y := by
  funext j; by_cases hj : j ∈ S <;> simp [repl, hj]

theorem repl_empty (c x : Tup n) : repl ∅ c x = x := by
  funext j; simp [repl]

theorem repl_single (q : Fin n) (c x : Tup n) : repl {q} c x = Function.update x q (c q) := by
  funext j; by_cases hj : j = q
  · subst hj; simp [repl]
  · simp [repl, hj]

theorem repl_pair {k q : Fin n} (hkq : k ≠ q) (c x : Tup n) :
    repl {k, q} c x = Function.update (Function.update x k (c k)) q (c q) := by
  funext j
  by_cases hjq : j = q
  · subst hjq; simp [repl]
  by_cases hjk : j = k
  · subst hjk; simp [repl, Function.update_of_ne hjq]
  · simp [repl, hjq, hjk]

theorem generic_point {ι : Type*} [DecidableEq ι] (A : Set (Tup n))
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ t : ℝ, x + t • (y - x) ∈ A) (hne : A.Nonempty)
    (S : ι → Finset (Fin n)) (c : ι → Tup n) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ y ∈ A, D (repl (S i) (c i) y) ≠ 0) :
    ∃ z ∈ A, ∀ i ∈ s, D (repl (S i) (c i) z) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨z, hz⟩ := hne; exact ⟨z, hz, by simp⟩
  | insert i0 s hi0 ih =>
    obtain ⟨z, hz, hzs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨y, hy, hyi⟩ := h i0 (Finset.mem_insert_self _ _)
    obtain ⟨t, -, ht⟩ := exists_good_t (insert i0 s)
      (fun i => Matrix.of (repl (S i) (c i) z)) (fun i => Matrix.of (repl (S i) 0 (y - z)))
      (fun i => if i = i0 then 1 else 0) (by
        intro i hi
        rw [det_repl_affine]
        by_cases hii : i = i0
        · subst hii
          simp only [if_true, one_smul, add_sub_cancel]
          exact hyi
        · simp only [hii, if_false, zero_smul, add_zero]
          exact hzs i ((Finset.mem_insert.mp hi).resolve_left hii))
      Set.univ Set.infinite_univ
    refine ⟨z + t • (y - z), hA z hz y hy t, fun i hi => ?_⟩
    rw [← det_repl_affine]; exact ht i hi

end Poly

section Lift

variable {n : ℕ} (V : Fin n → Submodule ℝ (Fin n → ℝ)) (q : Fin n) (σ : ℝ)

/-- The completing vector in slot `q`. -/
noncomputable def liftVec (x : Tup n) : Fin n → ℝ :=
  σ • ∑ a, D (Function.update x q ((Module.finBasis ℝ (V q) a : V q) : Fin n → ℝ)) •
    ((Module.finBasis ℝ (V q) a : V q) : Fin n → ℝ)

noncomputable def lift (x : Tup n) : Tup n := Function.update x q (liftVec V q σ x)

theorem continuous_lift : Continuous (lift V q σ) := by
  unfold lift liftVec
  apply continuous_id.update q
  have hc : ∀ a, Continuous (fun x : Tup n =>
      D (Function.update x q ((Module.finBasis ℝ (V q) a : V q) : Fin n → ℝ))) :=
    fun a => continuous_D.comp (continuous_id.update q continuous_const)
  have hc2 : ∀ a, Continuous (fun x : Tup n =>
      D (Function.update x q ((Module.finBasis ℝ (V q) a : V q) : Fin n → ℝ)) •
        ((Module.finBasis ℝ (V q) a : V q) : Fin n → ℝ)) :=
    fun a => (hc a).smul continuous_const
  exact (continuous_const : Continuous fun _ : Tup n => σ).smul
    (continuous_finsetSum _ (fun a _ => hc2 a))

theorem liftVec_mem (x : Tup n) : liftVec V q σ x ∈ V q := by
  unfold liftVec
  apply (V q).smul_mem
  apply Submodule.sum_mem; intro a _
  apply (V q).smul_mem
  exact (Module.finBasis ℝ (V q) a).2

theorem D_lift (x : Tup n) : D (lift V q σ x) =
    σ * ∑ a, D (Function.update x q ((Module.finBasis ℝ (V q) a : V q) : Fin n → ℝ)) ^ 2 := by
  rw [lift, ← rowLin_apply, liftVec, map_smul, map_sum, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  rw [map_smul, smul_eq_mul, rowLin_apply, sq]

theorem lift_pos (hσ : σ ≠ 0) (x : Tup n) (hx : x ∈ Gset V q) : 0 < σ * D (lift V q σ x) := by
  obtain ⟨-, v, hv, hD⟩ := hx
  obtain ⟨w, rfl⟩ : ∃ w : V q, (w : Fin n → ℝ) = v := ⟨⟨v, hv⟩, rfl⟩
  set b := Module.finBasis ℝ (V q)
  have hv' : (w : Fin n → ℝ) = ∑ a, b.repr w a • ((b a : V q) : Fin n → ℝ) := by
    have h2 := congrArg Subtype.val (b.sum_repr w)
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul] at h2
    exact h2.symm
  have hsum : D (Function.update x q (w : Fin n → ℝ)) =
      ∑ a, b.repr w a * D (Function.update x q ((b a : V q) : Fin n → ℝ)) := by
    rw [← rowLin_apply, hv', map_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [map_smul, smul_eq_mul, rowLin_apply]
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hD)
  have ha' : D (Function.update x q ((b a : V q) : Fin n → ℝ)) ≠ 0 := by
    intro h0; apply ha; rw [h0, mul_zero]
  have hpos : 0 < ∑ a, D (Function.update x q ((b a : V q) : Fin n → ℝ)) ^ 2 := by
    apply lt_of_lt_of_le (pow_pos (abs_pos.mpr ha') 2 |>.trans_eq (sq_abs _))
    exact Finset.single_le_sum (f := fun a => D (Function.update x q ((b a : V q) : Fin n → ℝ)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ a)
  rw [D_lift]
  have : 0 < σ * σ := mul_self_pos.mpr hσ
  nlinarith

theorem lift_mem (x : Tup n) (hx : x ∈ Gset V q) (j : Fin n) : lift V q σ x j ∈ V j := by
  by_cases hj : j = q
  · subst hj; rw [lift, Function.update_self]; exact liftVec_mem V j σ x
  · rw [lift, Function.update_of_ne hj]; exact hx.1 j hj

end Lift

end OMA.S_mo_315336

namespace OMA.S_mo_315336

section Assembly

variable {n : ℕ}

def H0 (u w : Tup n) (k : ℕ) : Tup n := fun j => if j.val < k then w j else u j

def H1 (u w z : Tup n) (k : ℕ) : Tup n := fun j => if j.val < k then z j - w j else z j - u j

/-- Hybrid tuple: the first `k` slots come from the perturbed `w`, the others from the perturbed `u`. -/
def hyb (u w z : Tup n) (k : ℕ) (t : ℝ) : Tup n := H0 u w k + t • H1 u w z k

theorem H0_add_H1 (u w z : Tup n) (k : ℕ) : H0 u w k + H1 u w z k = z := by
  funext j; simp only [H0, H1, Pi.add_apply]; split_ifs <;> abel

theorem hyb_zero (u w z : Tup n) (t : ℝ) : hyb u w z 0 t = u + t • (z - u) := by
  funext j; simp [hyb, H0, H1]

theorem hyb_n (u w z : Tup n) (t : ℝ) : hyb u w z n t = w + t • (z - w) := by
  funext j; simp [hyb, H0, H1, j.isLt]

theorem hyb_succ (u w z : Tup n) (t : ℝ) (k : Fin n) :
    hyb u w z (k.val + 1) t = Function.update (hyb u w z k.val t) k (w k + t • (z k - w k)) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [hyb, H0, H1]
  · rw [Function.update_of_ne hj]
    have : (j.val < k.val + 1) ↔ (j.val < k.val) := by
      have := Fin.val_ne_of_ne hj; omega
    simp only [hyb, H0, H1, Pi.add_apply, Pi.smul_apply, this]

theorem hyb_self (u w z : Tup n) (t : ℝ) (k : Fin n) :
    hyb u w z k.val t k = u k + t • (z k - u k) := by
  simp [hyb, H0, H1]

theorem hyb_mem (V : Fin n → Submodule ℝ (Fin n → ℝ)) (u w z : Tup n) (hu : ∀ j, u j ∈ V j)
    (hw : ∀ j, w j ∈ V j) (hz : ∀ j, z j ∈ V j) (k : ℕ) (t : ℝ) (j : Fin n) :
    hyb u w z k t j ∈ V j := by
  simp only [hyb, H0, H1, Pi.add_apply, Pi.smul_apply]
  split_ifs
  · exact (V j).add_mem (hw j) ((V j).smul_mem t ((V j).sub_mem (hz j) (hw j)))
  · exact (V j).add_mem (hu j) ((V j).smul_mem t ((V j).sub_mem (hz j) (hu j)))

/-- Admissible bases whose determinant has the sign of `d`. -/
def Fset (V : Fin n → Submodule ℝ (Fin n → ℝ)) (d : ℝ) : Set (Tup n) :=
  {x | (∀ j, x j ∈ V j) ∧ 0 < d * D x}

theorem joined_radial (V : Fin n → Submodule ℝ (Fin n → ℝ)) (d : ℝ) (x y : Tup n)
    (hx : ∀ j, x j ∈ V j) (hy : ∀ j, y j ∈ V j)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < d * D (x + s • (y - x))) : JoinedIn (Fset V d) x y := by
  apply JoinedIn.of_segment_subset
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  have e : a • x + b • y = x + b • (y - x) := by
    have ha' : a = 1 - b := by linarith
    subst ha'
    funext j k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  refine ⟨fun j => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply]
    exact (V j).add_mem ((V j).smul_mem a (hx j)) ((V j).smul_mem b (hy j))
  · rw [e]; exact h b hb (by linarith)

theorem joined_slot (V : Fin n → Submodule ℝ (Fin n → ℝ)) (d : ℝ) (q : Fin n) (x : Tup n)
    (hx : ∀ j, j ≠ q → x j ∈ V j) {v0 v1 : Fin n → ℝ} (hv0 : v0 ∈ V q) (hv1 : v1 ∈ V q)
    (h0 : 0 < d * D (Function.update x q v0)) (h1 : 0 < d * D (Function.update x q v1)) :
    JoinedIn (Fset V d) (Function.update x q v0) (Function.update x q v1) := by
  apply JoinedIn.of_segment_subset
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  rw [update_segment x q v0 v1 a b hab]
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hj : j = q
    · subst hj; rw [Function.update_self]
      exact (V j).add_mem ((V j).smul_mem a hv0) ((V j).smul_mem b hv1)
    · rw [Function.update_of_ne hj]; exact hx j hj
  · rw [← rowLin_apply, map_add, map_smul, map_smul, rowLin_apply, rowLin_apply,
      smul_eq_mul, smul_eq_mul]
    have e : d * (a * D (Function.update x q v0) + b * D (Function.update x q v1)) =
        a * (d * D (Function.update x q v0)) + b * (d * D (Function.update x q v1)) := by ring
    rw [e]
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · have hb1 : b = 1 := by rw [← ha0] at hab; linarith
      rw [← ha0, hb1]; simpa using h1
    · have := mul_pos ha0 h0
      have := mul_nonneg hb h1.le
      linarith

theorem pos_trans {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) : 0 < a * c := by
  have hb : b ≠ 0 := by rintro rfl; simp at h1
  have hbb : 0 < b * b := mul_self_pos.mpr hb
  have h3 := mul_pos h1 h2
  have e : (a * b) * (b * c) = (a * c) * (b * b) := by ring
  rw [e] at h3
  exact lt_of_mul_lt_mul_right (by simpa using h3) hbb.le

theorem main_proof :
    ∀ (n m : ℕ), 2 ≤ m → m < n →
    ∀ (V : Fin n → Submodule ℝ (Fin n → ℝ)),
    (∀ j, Module.finrank ℝ (V j) = m) →
    (∀ S : Finset (Fin n), S.card = ⌈(n : ℝ) / m⌉₊ → ⨆ j ∈ S, V j = ⊤) →
    ∀ (U W : Module.Basis (Fin n) ℝ (Fin n → ℝ)),
    (∀ j, U j ∈ V j) → (∀ j, W j ∈ V j) →
    U.orientation = W.orientation →
    ∃ γ : Path (⇑U) (⇑W), ∀ t, (∀ j, γ t j ∈ V j) ∧
      ∃ B : Module.Basis (Fin n) ℝ (Fin n → ℝ), ⇑B = γ t := by
  intro n m hm hmn V hdim hspan U W hU hW horient
  classical
  set u : Tup n := ⇑U with hu_def
  set w : Tup n := ⇑W with hw_def
  have hDu : D u ≠ 0 := (D_ne_zero_iff u).mpr U.linearIndependent
  have hDw : D w ≠ 0 := (D_ne_zero_iff w).mpr W.linearIndependent
  have huw : 0 < D u * D w := by
    have h1 := (Module.Basis.orientation_eq_iff_det_pos U W).mp horient
    have h2 := Module.Basis.det_mul_det (Pi.basisFun ℝ (Fin n)) U W
    rw [Pi.basisFun_det] at h2
    have e1 : Matrix.detRowAlternating (⇑U) = D u := rfl
    have e2 : Matrix.detRowAlternating (⇑W) = D w := rfl
    rw [e1, e2] at h2
    rw [← h2]
    have : 0 < D u * D u := mul_self_pos.mpr hDu
    have e3 : D u * (D u * U.det ⇑W) = (D u * D u) * U.det ⇑W := by ring
    rw [e3]; exact mul_pos this h1
  set q : Fin n := ⟨0, by omega⟩ with hq
  -- witnesses (two vectors of `V k`, resp. of `V q`, completing the other slots to a basis)
  have hwA : ∀ k : Fin n, ∃ y : Tup n, k ≠ q →
      (∀ j, y j ∈ Function.update V q (V k) j) ∧ D y ≠ 0 := by
    intro k
    by_cases hk : k = q
    · exact ⟨0, fun h => absurd hk h⟩
    · obtain ⟨y, hy1, hy2⟩ := witness hm hmn V hdim hspan q k (Ne.symm hk)
      exact ⟨y, fun _ => ⟨hy1, (D_ne_zero_iff y).mpr hy2⟩⟩
  choose yA hyA using hwA
  have hwB : ∀ k : Fin n, ∃ y : Tup n, k ≠ q →
      (∀ j, y j ∈ Function.update V k (V q) j) ∧ D y ≠ 0 := by
    intro k
    by_cases hk : k = q
    · exact ⟨0, fun h => absurd hk h⟩
    · obtain ⟨y, hy1, hy2⟩ := witness hm hmn V hdim hspan k q hk
      exact ⟨y, fun _ => ⟨hy1, (D_ne_zero_iff y).mpr hy2⟩⟩
  choose yB hyB using hwB
  have yA_k : ∀ k, k ≠ q → yA k k ∈ V k := fun k hk => by
    have := (hyA k hk).1 k; rwa [Function.update_of_ne hk] at this
  have yA_q : ∀ k, k ≠ q → yA k q ∈ V k := fun k hk => by
    have := (hyA k hk).1 q; rwa [Function.update_self] at this
  have yA_j : ∀ k, k ≠ q → ∀ j, j ≠ q → yA k j ∈ V j := fun k hk j hj => by
    have := (hyA k hk).1 j; rwa [Function.update_of_ne hj] at this
  have yB_k : ∀ k, k ≠ q → yB k k ∈ V q := fun k hk => by
    have := (hyB k hk).1 k; rwa [Function.update_self] at this
  have yB_q : ∀ k, k ≠ q → yB k q ∈ V q := fun k hk => by
    have := (hyB k hk).1 q; rwa [Function.update_of_ne (Ne.symm hk)] at this
  have yB_j : ∀ k, k ≠ q → ∀ j, j ≠ k → yB k j ∈ V j := fun k hk j hj => by
    have := (hyB k hk).1 j; rwa [Function.update_of_ne hj] at this
  -- a generic admissible tuple `z`
  set A : Set (Tup n) := {x | ∀ j, x j ∈ V j} with hA_def
  have hAconv : ∀ x ∈ A, ∀ y ∈ A, ∀ t : ℝ, x + t • (y - x) ∈ A := by
    intro x hx y hy t j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
    exact (V j).add_mem (hx j) ((V j).smul_mem t ((V j).sub_mem (hy j) (hx j)))
  set tS : Fin n × Bool → Finset (Fin n) := fun p => if p.1 = q then ∅ else {p.1, q} with htS
  set tc : Fin n × Bool → Tup n := fun p => if p.2 then yA p.1 else yB p.1 with htc
  have tc_mem : ∀ p : Fin n × Bool, p.1 ≠ q → ∀ j, j ≠ p.1 → j ≠ q → tc p j ∈ V j := by
    rintro ⟨k, b⟩ hk j hjk hjq
    cases b
    · exact yB_j k hk j hjk
    · exact yA_j k hk j hjq
  have tc_D : ∀ p : Fin n × Bool, p.1 ≠ q → D (tc p) ≠ 0 := by
    rintro ⟨k, b⟩ hk
    cases b
    · exact (hyB k hk).2
    · exact (hyA k hk).2
  obtain ⟨z, hzA, hz⟩ := generic_point A hAconv ⟨u, hU⟩ tS tc Finset.univ (by
    rintro ⟨k, b⟩ -
    by_cases hk : k = q
    · refine ⟨u, hU, ?_⟩
      simp only [htS, hk, if_true, repl_empty]; exact hDu
    · refine ⟨repl {k, q} 0 (tc (k, b)), fun j => ?_, ?_⟩
      · by_cases hj : j ∈ ({k, q} : Finset (Fin n))
        · simp only [repl, hj, if_true, Pi.zero_apply]; exact (V j).zero_mem
        · simp only [repl, hj, if_false]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          exact tc_mem (k, b) hk j hj.1 hj.2
      · simp only [htS, hk, if_false]
        rw [repl_repl_zero, repl_self]; exact tc_D (k, b) hk)
  have hzD : D z ≠ 0 := by
    have := hz (q, true) (Finset.mem_univ _)
    simpa [htS, repl_empty] using this
  -- a small perturbation parameter
  have hcont : ∀ x : Tup n, Continuous (fun s : ℝ => D x * D (x + s • (z - x))) := fun x =>
    continuous_const.mul (continuous_D.comp (continuous_const.add
      ((continuous_id (X := ℝ)).smul continuous_const)))
  have hev : ∀ x : Tup n, D x ≠ 0 → ∀ᶠ s in nhds (0 : ℝ), 0 < D x * D (x + s • (z - x)) := by
    intro x hx
    have h0 : (fun _ : ℝ => (0 : ℝ)) 0 < (fun s : ℝ => D x * D (x + s • (z - x))) 0 := by
      simp only [zero_smul, add_zero]; exact mul_self_pos.mpr hx
    exact continuousAt_const.eventually_lt (hcont x).continuousAt h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ((hev u hDu).and (hev w hDw))
  set S' : Fin (n + 1) × (Fin n × Bool) → Finset (Fin n) :=
    fun i => if i.2.1 = q then {q} else {i.2.1, q} with hS'
  set c' : Fin (n + 1) × (Fin n × Bool) → Tup n :=
    fun i => if i.2.1 = q then z else tc i.2 with hc'
  obtain ⟨t, ⟨ht0, htε⟩, ht⟩ := exists_good_t Finset.univ
    (fun i => Matrix.of (repl (S' i) (c' i) (H0 u w i.1.val)))
    (fun i => Matrix.of (repl (S' i) 0 (H1 u w z i.1.val))) (fun _ => 1) (by
      rintro ⟨k', k, b⟩ -
      rw [det_repl_affine, one_smul, H0_add_H1]
      by_cases hk : k = q
      · simp only [hS', hc', hk, if_true, repl_single]
        rw [Function.update_eq_self]; exact hzD
      · have := hz (k, b) (Finset.mem_univ _)
        simpa [hS', hc', htS, hk] using this)
    (Set.Ioo 0 ε) (Set.Ioo_infinite hε)
  have ht' : ∀ i, D (repl (S' i) (c' i) (hyb u w z i.1.val t)) ≠ 0 := by
    intro i
    have := ht i (Finset.mem_univ _)
    rw [det_repl_affine] at this
    exact this
  have hybA : ∀ k j, hyb u w z k t j ∈ V j := fun k j => hyb_mem V u w z hU hW hzA k t j
  have hybG : ∀ k : ℕ, k ≤ n → hyb u w z k t ∈ Gset V q := by
    intro k hk
    refine ⟨fun j _ => hybA k j, z q, hzA q, ?_⟩
    have := ht' (⟨k, by omega⟩, (q, true))
    simpa [hS', hc', repl_single] using this
  have hybβA : ∀ k : Fin n, k ≠ q →
      β (hyb u w z k.val t) k q (yA k k) (yA k q) ≠ 0 := by
    intro k hk
    have := ht' (⟨k.val, by omega⟩, (k, true))
    simp only [hS', hc', htc, hk, if_false, if_true] at this
    rw [repl_pair hk] at this
    exact this
  have hybβB : ∀ k : Fin n, k ≠ q →
      β (hyb u w z k.val t) k q (yB k k) (yB k q) ≠ 0 := by
    intro k hk
    have := ht' (⟨k.val, by omega⟩, (k, false))
    simp only [hS', hc', htc, hk, if_false] at this
    rw [repl_pair hk] at this
    exact this
  -- the chain of single-slot moves
  have chain : ∀ k : ℕ, k ≤ n → JoinedIn (Gset V q) (hyb u w z 0 t) (hyb u w z k t) := by
    intro k
    induction k with
    | zero => intro _; exact JoinedIn.refl (hybG 0 (Nat.zero_le _))
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      have hs := hyb_succ u w z t ⟨k, by omega⟩
      simp only at hs
      rw [hs]
      set kk : Fin n := ⟨k, by omega⟩ with hkk
      have hkkv : kk.val = k := rfl
      by_cases hkq : kk = q
      · apply joined_q V q (hybG k (by omega))
        intro j hj
        rw [Function.update_of_ne (show j ≠ kk from hkq ▸ hj)]
      · have hx0 : hyb u w z k t = Function.update (hyb u w z k t) kk (hyb u w z k t kk) :=
          (Function.update_eq_self kk _).symm
        conv_lhs => rw [hx0]
        have hmem1 : w kk + t • (z kk - w kk) ∈ V kk :=
          (V kk).add_mem (hW kk) ((V kk).smul_mem t ((V kk).sub_mem (hzA kk) (hW kk)))
        have hg1 : Function.update (hyb u w z k t) kk (w kk + t • (z kk - w kk)) ∈ Gset V q := by
          rw [← hs]; exact hybG (k + 1) hk
        exact slot_change V hkq (hyb u w z k t) (fun j _ _ => hybA k j) (hybA k kk) hmem1
          (by rw [← hx0]; exact hybG k (by omega)) hg1
          (yA_k kk hkq) (yA_q kk hkq) (hybβA kk hkq)
          (yB_k kk hkq) (yB_q kk hkq) (hybβB kk hkq)
  have hG : JoinedIn (Gset V q) (u + t • (z - u)) (w + t • (z - w)) := by
    have := chain n le_rfl
    rwa [hyb_zero, hyb_n] at this
  -- membership facts for the perturbed endpoints
  set u' := u + t • (z - u) with hu'
  set w' := w + t • (z - w) with hw'
  have hu'A : ∀ j, u' j ∈ V j := hAconv u hU z hzA t
  have hw'A : ∀ j, w' j ∈ V j := hAconv w hW z hzA t
  have hu'G : u' ∈ Gset V q := by rw [hu', ← hyb_zero u w z t]; exact hybG 0 (Nat.zero_le _)
  have hw'G : w' ∈ Gset V q := by rw [hw', ← hyb_n u w z t]; exact hybG n le_rfl
  have hsmall : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      0 < D u * D (u + (s * t) • (z - u)) ∧ 0 < D w * D (w + (s * t) • (z - w)) := by
    intro s hs0 hs1
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hs0 ht0.le)]
    calc s * t ≤ 1 * t := mul_le_mul_of_nonneg_right hs1 ht0.le
      _ = t := one_mul t
      _ < ε := htε
  have hDu' : 0 < D u * D u' := by simpa using (hsmall 1 zero_le_one le_rfl).1
  have hDw' : 0 < D u * D w' := pos_trans huw (by simpa using (hsmall 1 zero_le_one le_rfl).2)
  have hseg : ∀ (x : Tup n) (s : ℝ), x + s • ((x + t • (z - x)) - x) = x + (s * t) • (z - x) := by
    intro x s
    rw [add_sub_cancel_left, smul_smul]
  -- the five pieces
  have p1 : JoinedIn (Fset V (D u)) u u' := by
    apply joined_radial V (D u) u u' hU hu'A
    intro s hs0 hs1
    rw [hu', hseg]; exact (hsmall s hs0 hs1).1
  have p2 : JoinedIn (Fset V (D u)) u' (lift V q (D u) u') := by
    have h := joined_slot V (D u) q u' (fun j _ => hu'A j) (hu'A q)
      (liftVec_mem V q (D u) u') (by rw [Function.update_eq_self]; exact hDu')
      (lift_pos V q (D u) hDu u' hu'G)
    rwa [Function.update_eq_self] at h
  have p3 : JoinedIn (Fset V (D u)) (lift V q (D u) u') (lift V q (D u) w') := by
    refine (hG.map (continuous_lift V q (D u))).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨lift_mem V q (D u) x hx, lift_pos V q (D u) hDu x hx⟩
  have p4 : JoinedIn (Fset V (D u)) (lift V q (D u) w') w' := by
    have h := joined_slot V (D u) q w' (fun j _ => hw'A j) (hw'A q)
      (liftVec_mem V q (D u) w') (by rw [Function.update_eq_self]; exact hDw')
      (lift_pos V q (D u) hDu w' hw'G)
    rw [Function.update_eq_self] at h
    exact h.symm
  have p5 : JoinedIn (Fset V (D u)) w' w := by
    refine (joined_radial V (D u) w w' hW hw'A ?_).symm
    intro s hs0 hs1
    rw [hw', hseg]; exact pos_trans huw (hsmall s hs0 hs1).2
  have hall : JoinedIn (Fset V (D u)) u w := ((((p1.trans p2).trans p3).trans p4).trans p5)
  refine ⟨hall.somePath, fun s => ⟨(hall.somePath_mem s).1, ?_⟩⟩
  have hD : D (hall.somePath s) ≠ 0 := by
    intro h
    have := (hall.somePath_mem s).2
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  have hli := (D_ne_zero_iff _).mp hD
  haveI : Nonempty (Fin n) := ⟨q⟩
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp),
    coe_basisOfLinearIndependentOfCardEqFinrank _ _⟩

end Assembly

end OMA.S_mo_315336

theorem OMA.solution : type_of% @OMA.S_mo_315336.main := OMA.S_mo_315336.main_proof
