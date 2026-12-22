import OMAStatements.S_mo_121018

open OMA.S_mo_121018

lemma irr_aux (k E : Type) [Field k] [Field E] [Algebra k E] (W : Submodule k E)
    (h : ∀ x : Eˣ, ∀ w ∈ W, (x : E) * w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
    rw [eq_top_iff]
    intro e _
    by_cases he : e = 0
    · rw [he]; exact W.zero_mem
    · have := h (Units.mk0 (e * w⁻¹) (mul_ne_zero he (inv_ne_zero hw0))) w hw
      simpa [inv_mul_cancel_right₀ hw0] using this

lemma stable_aux (k E : Type) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    (V : Submodule k E) (x : E) (hx : ∀ v ∈ V, x * v ∈ V) (y : E)
    (hy : y ∈ IntermediateField.adjoin k {x}) : ∀ v ∈ V, y * v ∈ V := by
  have hint : IsAlgebraic k x := Algebra.IsAlgebraic.isAlgebraic x
  have h1 : (IntermediateField.adjoin k {x}).toSubalgebra = Algebra.adjoin k {x} :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint
  have hy' : y ∈ Algebra.adjoin k {x} := by
    rw [← h1]; exact hy
  clear hy h1 hint
  induction hy' using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff] at hz
    rw [hz]; exact hx
  | algebraMap r =>
    intro v hv
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact V.smul_mem r hv
  | add a b _ _ ha hb =>
    intro v hv
    rw [add_mul]
    exact V.add_mem (ha v hv) (hb v hv)
  | mul a b _ _ ha hb =>
    intro v hv
    rw [mul_assoc]
    exact ha _ (hb v hv)

lemma dvd_aux (k E : Type) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    (K : IntermediateField k E) (V : Submodule k E) (h : ∀ y ∈ K, ∀ v ∈ V, y * v ∈ V) :
    Module.finrank k K ∣ Module.finrank k V := by
  let V' : Submodule K E :=
    { carrier := V
      add_mem' := fun ha hb => V.add_mem ha hb
      zero_mem' := V.zero_mem
      smul_mem' := fun c v hv => h c c.2 v hv }
  let e2 : V' ≃ₗ[k] V :=
    { toFun := fun v => ⟨v.1, v.2⟩
      invFun := fun v => ⟨v.1, v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← LinearEquiv.finrank_eq e2, ← Module.finrank_mul_finrank k K V']
  exact dvd_mul_right _ _

lemma split_aux (k E : Type) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    (K : IntermediateField k E) (hK1 : K ≠ ⊥) (hK2 : K ≠ ⊤) :
    ∃ V1 V2 : Submodule k E, IsCompl V1 V2 ∧ V1 ≠ ⊥ ∧ V2 ≠ ⊥ ∧
        ∃ x : Eˣ, (x : E) ∉ Set.range (algebraMap k E) ∧
          (∀ v ∈ V1, (x : E) * v ∈ V1) ∧ (∀ v ∈ V2, (x : E) * v ∈ V2) := by
  have hnle : ¬ K ≤ ⊥ := fun h => hK1 (le_bot_iff.mp h)
  rw [SetLike.le_def] at hnle
  push Not at hnle
  obtain ⟨x0, hx0K, hx0⟩ := hnle
  have hx0ne : x0 ≠ 0 := by
    rintro rfl
    exact hx0 (zero_mem _)
  have hx0r : x0 ∉ Set.range (algebraMap k E) := by
    intro hr
    exact hx0 (IntermediateField.mem_bot.mpr hr)
  let V1' : Submodule K E := Submodule.span K {(1 : E)}
  have h1 : V1' ≠ ⊤ := by
    intro htop
    apply hK2
    rw [eq_top_iff]
    intro e _
    have he : e ∈ V1' := by rw [htop]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
    have : (a : E) = e := by rw [← ha, Algebra.smul_def]; simp
    rw [← this]
    exact a.2
  have h2 : V1' ≠ ⊥ := by
    intro hb
    have : (1 : E) ∈ V1' := Submodule.subset_span rfl
    rw [hb] at this
    simp at this
  obtain ⟨V2', hc⟩ := Submodule.exists_isCompl V1'
  have h3 : V2' ≠ ⊥ := by
    intro hb
    apply h1
    have := hc.sup_eq_top
    rwa [hb, sup_bot_eq] at this
  refine ⟨V1'.restrictScalars k, V2'.restrictScalars k, ?_, ?_, ?_, Units.mk0 x0 hx0ne, hx0r,
    ?_, ?_⟩
  · refine IsCompl.of_eq ?_ ?_
    · rw [← Submodule.restrictScalars_inf, hc.inf_eq_bot]; rfl
    · rw [← Submodule.restrictScalars_sup, hc.sup_eq_top]; rfl
  · intro hb
    apply h2
    ext v
    have := congrArg (fun S : Submodule k E => v ∈ S) hb
    simpa using this
  · intro hb
    apply h3
    ext v
    have := congrArg (fun S : Submodule k E => v ∈ S) hb
    simpa using this
  · intro v hv
    have := V1'.smul_mem (⟨x0, hx0K⟩ : K) hv
    exact this
  · intro v hv
    have := V2'.smul_mem (⟨x0, hx0K⟩ : K) hv
    exact this

lemma forward_aux (k E : Type) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    (n : ℕ) (hn : Module.finrank k E = n)
    (V1 V2 : Submodule k E) (hc : IsCompl V1 V2) (h1 : V1 ≠ ⊥) (h2 : V2 ≠ ⊥)
    (x : Eˣ) (hx : (x : E) ∉ Set.range (algebraMap k E))
    (hx1 : ∀ v ∈ V1, (x : E) * v ∈ V1) (hx2 : ∀ v ∈ V2, (x : E) * v ∈ V2) :
    ¬ n.Prime := by
  intro hp
  set K : IntermediateField k E := IntermediateField.adjoin k {(x : E)} with hK
  have hxK : (x : E) ∈ K := IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have hKbot : K ≠ ⊥ := by
    intro hb
    rw [hb] at hxK
    exact hx (IntermediateField.mem_bot.mp hxK)
  have hd1 : Module.finrank k K ≠ 1 := fun h => hKbot (IntermediateField.finrank_eq_one_iff.mp h)
  have hd0 : 0 < Module.finrank k K := Module.finrank_pos
  have hd2 : 2 ≤ Module.finrank k K := by omega
  have hdv1 : Module.finrank k K ∣ Module.finrank k V1 :=
    dvd_aux k E K V1 (fun y hy v hv => stable_aux k E V1 x hx1 y hy v hv)
  have hdv2 : Module.finrank k K ∣ Module.finrank k V2 :=
    dvd_aux k E K V2 (fun y hy v hv => stable_aux k E V2 x hx2 y hy v hv)
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  have hp1 : 1 ≤ Module.finrank k V1 := Submodule.one_le_finrank_iff.mpr h1
  have hp2 : 1 ≤ Module.finrank k V2 := Submodule.one_le_finrank_iff.mpr h2
  have hdn : Module.finrank k K ∣ n := by
    rw [← hn, ← hsum]
    exact dvd_add hdv1 hdv2
  have heq : Module.finrank k K = n := by
    rcases hp.eq_one_or_self_of_dvd _ hdn with h | h
    · omega
    · exact h
  have hle := Nat.le_of_dvd (by omega) hdv1
  omega

lemma backward_aux (k E : Type) [Field k] [Finite k] [Field E] [Algebra k E]
    (n : ℕ) (hn : Module.finrank k E = n) (h2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    ∃ V1 V2 : Submodule k E, IsCompl V1 V2 ∧ V1 ≠ ⊥ ∧ V2 ≠ ⊥ ∧
        ∃ x : Eˣ, (x : E) ∉ Set.range (algebraMap k E) ∧
          (∀ v ∈ V1, (x : E) * v ∈ V1) ∧ (∀ v ∈ V2, (x : E) * v ∈ V2) := by
  have hfin : FiniteDimensional k E := Module.finite_of_finrank_pos (by omega)
  have : Finite E := Module.finite_of_finite k
  obtain ⟨d, hdn, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 h2 hnp
  have hp : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : CharP k (ringChar k) := ringChar.charP k
  have : NeZero d := ⟨by omega⟩
  have hK0 : Module.finrank k (FiniteField.Extension k (ringChar k) d) = d :=
    FiniteField.finrank_extension k (ringChar k) d
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := k) (K := FiniteField.Extension k (ringChar k) d) (L := E)
    (by rw [hK0, hn]; exact hdn)
  have hrank : Module.finrank k φ.fieldRange = d :=
    ((LinearEquiv.finrank_eq (AlgEquiv.ofInjectiveField φ).toLinearEquiv).symm).trans hK0
  apply split_aux k E φ.fieldRange
  · intro hb
    rw [hb] at hrank
    simp at hrank
    omega
  · intro ht
    rw [ht] at hrank
    simp at hrank
    omega

theorem OMA.solution : type_of% @OMA.S_mo_121018.main := by
  intro k E _ _ _ _ n hn h2
  have hfin : FiniteDimensional k E := Module.finite_of_finrank_pos (by omega)
  refine ⟨fun W hW => irr_aux k E W hW, ?_⟩
  constructor
  · rintro ⟨V1, V2, hc, h1, h2', x, hx, hx1, hx2⟩
    exact forward_aux k E n hn V1 V2 hc h1 h2' x hx hx1 hx2
  · intro hnp
    exact backward_aux k E n hn h2 hnp
