import OMAReductions.R_Green52_green_52_R1

/-!
# Proof of Green52.green_52.R1.H1

Proves Green's Open Problem 52 for all additive complements `S` of cardinality `K ≤ 3`
with the sharp codimension bound `1`:

1. **Coset density bound**: Whenever `A + S = Set.univ` with `|S| ≤ 3`, we prove
   `2 ^ n ≤ 2 * |A|`. For `|S| = 3`, letting `S = {s₀, s₁, s₂}`, `d₁ = s₁ + s₀`,
   `d₂ = s₂ + s₀`, and `W = {0, d₁, d₂, d₁ + d₂}`, every translate `x + W` meets `A` in
   at least two points; double-counting `{(x, w) ∈ 𝔽₂^n × W | x + w ∈ A}` gives
   `2 * 2^n ≤ 4 * |A|`.
2. **Half-density sumset hyperplane theorem**: Whenever `2 ^ n ≤ 2 * |A|`, either
   `A + A = Set.univ` (codimension `0`) or there exists `d ∉ A + A`, in which case
   every `x ∉ A + A` satisfies `A + x = Aᶜ` and hence `x + d` lies in the stabilizer
   subspace `H = {v | ∀ y, y + v ∈ A ↔ y ∈ A}` with `d ∉ H`. Choosing a codimension-1
   subspace `V₀ ≥ H` not containing `d` yields `V₀ ⊆ A + A` with `finrank V₀ + 1 = n`.

Credit: @IvanWest33
-/

namespace OMA

open scoped Pointwise Classical

private lemma add_self_f2 {n : ℕ} (x : 𝔽₂ n) : x + x = 0 := by
  ext i
  change x i + x i = 0
  have h : x i = 0 ∨ x i = 1 := by
    generalize x i = z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with h | h <;> rw [h]
  · exact zero_add 0
  · exact CharTwo.add_self_eq_zero 1

private lemma add_cancel_f2 {n : ℕ} (x y : 𝔽₂ n) : x + y + y = x := by
  rw [add_assoc, add_self_f2, add_zero]

private lemma card_f2 (n : ℕ) : Fintype.card (𝔽₂ n) = 2 ^ n := by
  simp [𝔽₂, 𝔽, Fintype.card_pi, ZMod.card]

private lemma half_density_of_card_le_three {n : ℕ} (A : Set (𝔽₂ n)) (S : Finset (𝔽₂ n))
    (hS : S.card ≤ 3) (hcov : A + (S : Set (𝔽₂ n)) = Set.univ) :
    2 ^ n ≤ 2 * A.toFinset.card := by
  have hcov_mem : ∀ x : 𝔽₂ n, ∃ s ∈ S, x + s ∈ A := by
    intro x
    have hx : x ∈ A + (S : Set (𝔽₂ n)) := by rw [hcov]; trivial
    rcases Set.mem_add.mp hx with ⟨a, ha, s, hs, has⟩
    refine ⟨s, hs, ?_⟩
    have : x + s = a := by rw [← has, add_cancel_f2]
    rwa [this]
  have hne : S.Nonempty := by
    obtain ⟨s, hs, _⟩ := hcov_mem 0
    exact ⟨s, hs⟩
  rcases Nat.lt_or_eq_of_le hS with hlt | h3
  · -- S.card ≤ 2
    have hsub : (Finset.univ : Finset (𝔽₂ n)) ⊆ S.biUnion (fun s => A.toFinset.image (· + s)) := by
      intro x _
      obtain ⟨s, hs, hxs⟩ := hcov_mem x
      refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨x + s, ?_, add_cancel_f2 x s⟩⟩
      exact Set.mem_toFinset.mpr hxs
    have h1 : 2 ^ n ≤ (S.biUnion (fun s => A.toFinset.image (· + s))).card := by
      rw [← card_f2 n]
      exact Finset.card_le_card hsub
    have h2 : (S.biUnion (fun s => A.toFinset.image (· + s))).card ≤
        ∑ s ∈ S, (A.toFinset.image (· + s)).card := Finset.card_biUnion_le
    have h3' : ∀ s ∈ S, (A.toFinset.image (· + s)).card = A.toFinset.card := fun s _ =>
      Finset.card_image_of_injective _ (add_left_injective s)
    rw [Finset.sum_congr rfl h3', Finset.sum_const, smul_eq_mul] at h2
    have hle2 : S.card ≤ 2 := by omega
    calc 2 ^ n ≤ S.card * A.toFinset.card := le_trans h1 h2
      _ ≤ 2 * A.toFinset.card := Nat.mul_le_mul_right _ hle2
  · -- S.card = 3: double-count over the 4-element subspace W = {0, d1, d2, d1 + d2}
    obtain ⟨s₀, s₁, s₂, h01, h02, h12, hSeq⟩ := Finset.card_eq_three.mp h3
    set d₁ : 𝔽₂ n := s₁ + s₀
    set d₂ : 𝔽₂ n := s₂ + s₀
    have hd1 : d₁ ≠ 0 := by
      intro h
      apply h01
      have := congrArg (· + s₀) h
      simpa [d₁, add_cancel_f2] using this.symm
    have hd2 : d₂ ≠ 0 := by
      intro h
      apply h02
      have := congrArg (· + s₀) h
      simpa [d₂, add_cancel_f2] using this.symm
    have hd12 : d₁ ≠ d₂ := by
      intro h
      apply h12
      have := congrArg (· + s₀) h
      simpa [d₁, d₂, add_cancel_f2] using this
    set W : Finset (𝔽₂ n) := {0, d₁, d₂, d₁ + d₂}
    have hWcard : W.card = 4 := by
      have h0d1 : (0 : 𝔽₂ n) ≠ d₁ := hd1.symm
      have h0d2 : (0 : 𝔽₂ n) ≠ d₂ := hd2.symm
      have h0d12 : (0 : 𝔽₂ n) ≠ d₁ + d₂ := by
        intro h
        apply hd12
        have := congrArg (· + d₂) h
        simpa [add_cancel_f2] using this.symm
      have hd1_12 : d₁ ≠ d₁ + d₂ := by
        intro h
        apply hd2
        have := congrArg (d₁ + ·) h
        simpa [← add_assoc, add_self_f2] using this.symm
      have hd2_12 : d₂ ≠ d₁ + d₂ := by
        intro h
        apply hd1
        have := congrArg (· + d₂) h
        simpa [add_cancel_f2, add_self_f2] using this.symm
      have hm1 : (0 : 𝔽₂ n) ∉ ({d₁, d₂, d₁ + d₂} : Finset (𝔽₂ n)) := by
        simp [h0d1, h0d2, h0d12]
      have hm2 : d₁ ∉ ({d₂, d₁ + d₂} : Finset (𝔽₂ n)) := by
        simp [hd12, hd1_12]
      have hm3 : d₂ ∉ ({d₁ + d₂} : Finset (𝔽₂ n)) := by
        simp [hd2_12]
      rw [show W = insert 0 (insert d₁ (insert d₂ {d₁ + d₂})) from rfl]
      rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
        Finset.card_insert_of_notMem hm3, Finset.card_singleton]
    have hW_add : ∀ u ∈ W, ∀ v ∈ W, u + v ∈ W := by
      intro u hu v hv
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Or.inl (by simp)))
      · exact Or.inr (Or.inr (Or.inr (by simp)))
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inl (add_self_f2 d₁)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (by rw [← add_assoc, add_self_f2, zero_add])))
      · exact Or.inr (Or.inr (Or.inl (by simp)))
      · exact Or.inr (Or.inr (Or.inr (add_comm d₂ d₁)))
      · exact Or.inl (add_self_f2 d₂)
      · exact Or.inr (Or.inl (by rw [add_comm d₁ d₂, ← add_assoc, add_self_f2, zero_add]))
      · exact Or.inr (Or.inr (Or.inr (by simp)))
      · exact Or.inr (Or.inr (Or.inl (by rw [add_comm d₁ d₂, add_cancel_f2])))
      · exact Or.inr (Or.inl (add_cancel_f2 d₁ d₂))
      · exact Or.inl (add_self_f2 (d₁ + d₂))
    have hFx : ∀ x : 𝔽₂ n, 2 ≤ (W.filter (fun w => x + w ∈ A.toFinset)).card := by
      intro x
      obtain ⟨s, hs, hxs⟩ := hcov_mem (x + s₀)
      have hw0_mem : s + s₀ ∈ W := by
        rw [hSeq] at hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        simp only [W, Finset.mem_insert, Finset.mem_singleton]
        rcases hs with h | h | h <;> rw [h]
        · exact Or.inl (add_self_f2 s₀)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      have hw0_in : x + (s + s₀) ∈ A.toFinset := by
        rw [Set.mem_toFinset]
        have heq : x + (s + s₀) = (x + s₀) + s := by abel
        rwa [heq]
      set w₀ := s + s₀
      obtain ⟨t, ht, hyt⟩ := hcov_mem (x + w₀ + (d₁ + d₂) + s₀)
      set w₁ := w₀ + (d₁ + d₂) + (t + s₀)
      have hts_mem : t + s₀ ∈ W := by
        rw [hSeq] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [W, Finset.mem_insert, Finset.mem_singleton]
        rcases ht with h | h | h <;> rw [h]
        · exact Or.inl (add_self_f2 s₀)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      have hw1_mem : w₁ ∈ W :=
        hW_add _ (hW_add w₀ hw0_mem (d₁ + d₂) (by simp [W])) (t + s₀) hts_mem
      have hw1_in : x + w₁ ∈ A.toFinset := by
        rw [Set.mem_toFinset]
        have heq : x + w₁ = x + w₀ + (d₁ + d₂) + s₀ + t := by
          simp only [w₁]
          abel
        rwa [heq]
      have hw_ne : w₀ ≠ w₁ := by
        intro heq
        have hzero : (d₁ + d₂) + (t + s₀) = 0 := by
          have hadd := congrArg (w₀ + ·) heq
          dsimp [w₁] at hadd
          have h1 : w₀ + (w₀ + (d₁ + d₂) + (t + s₀)) = (d₁ + d₂) + (t + s₀) := by
            rw [← add_assoc w₀ (w₀ + (d₁ + d₂)), ← add_assoc w₀ w₀,
              add_self_f2, zero_add]
          rw [add_self_f2, h1] at hadd
          exact hadd.symm
        rw [hSeq] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with h | h | h <;> rw [h] at hzero
        · rw [add_self_f2, add_zero] at hzero
          exact hd12 (by have := congrArg (· + d₂) hzero; simpa [add_cancel_f2] using this)
        · have : d₂ = 0 := by
            have heq' : d₁ + d₂ + d₁ = d₂ := by rw [add_comm d₁ d₂, add_cancel_f2]
            simpa [d₁, heq'] using hzero
          exact hd2 this
        · have : d₁ = 0 := by
            simpa [d₂, add_cancel_f2] using hzero
          exact hd1 this
      have hsub2 : ({w₀, w₁} : Finset (𝔽₂ n)) ⊆ W.filter (fun w => x + w ∈ A.toFinset) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [Finset.mem_filter]
        rcases hw with rfl | rfl
        · exact ⟨hw0_mem, hw0_in⟩
        · exact ⟨hw1_mem, hw1_in⟩
      calc 2 = ({w₀, w₁} : Finset (𝔽₂ n)).card := (Finset.card_pair hw_ne).symm
        _ ≤ (W.filter (fun w => x + w ∈ A.toFinset)).card := Finset.card_le_card hsub2
    -- Double-counting sum
    have hsum_le : ∑ _x : 𝔽₂ n, 2 ≤ ∑ x : 𝔽₂ n, (W.filter (fun w => x + w ∈ A.toFinset)).card :=
      Finset.sum_le_sum fun x _ => hFx x
    have hsum_lhs : ∑ _x : 𝔽₂ n, 2 = 2 * 2 ^ n := by
      rw [Finset.sum_const, Finset.card_univ, card_f2, smul_eq_mul, mul_comm]
    have hsum_rhs : ∑ x : 𝔽₂ n, (W.filter (fun w => x + w ∈ A.toFinset)).card = 4 * A.toFinset.card := by
      have h1 : ∀ x : 𝔽₂ n, (W.filter (fun w => x + w ∈ A.toFinset)).card =
          ∑ w ∈ W, if x + w ∈ A.toFinset then 1 else 0 := fun x => by
        rw [Finset.card_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ w ∈ W, (∑ x : 𝔽₂ n, if x + w ∈ A.toFinset then 1 else 0) = A.toFinset.card := by
        intro w _
        rw [← Finset.card_filter]
        have hbij : (Finset.univ.filter fun x : 𝔽₂ n => x + w ∈ A.toFinset) =
            A.toFinset.image (· + w) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hx
            exact ⟨x + w, hx, add_cancel_f2 x w⟩
          · rintro ⟨a, ha, rfl⟩
            rwa [add_cancel_f2]
        rw [hbij, Finset.card_image_of_injective _ (add_left_injective w)]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, hWcard, smul_eq_mul]
    omega

private lemma subspace_of_half_density {n : ℕ} (A : Set (𝔽₂ n))
    (hdens : 2 ^ n ≤ 2 * A.toFinset.card) :
    ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
      n ≤ Module.finrank (ZMod 2) V.direction + 1 := by
  by_cases hall : A + A = Set.univ
  · refine ⟨⊤, ?_, ?_⟩
    · rw [hall]
      exact Set.subset_univ _
    · have hdir : (⊤ : AffineSubspace (ZMod 2) (𝔽₂ n)).direction = ⊤ :=
        AffineSubspace.direction_top (ZMod 2) (𝔽₂ n) (𝔽₂ n)
      rw [hdir, finrank_top, show Module.finrank (ZMod 2) (Fin n → ZMod 2) = n from
        Module.finrank_fin_fun (ZMod 2)]
      omega
  · have hne_compl : ∃ d : 𝔽₂ n, d ∉ A + A := by
      by_contra h
      push Not at h
      apply hall
      ext x
      exact ⟨fun _ => trivial, fun _ => h x⟩
    obtain ⟨d, hd⟩ := hne_compl
    have hA_nonempty : A.toFinset.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty, mul_zero] at hdens
      have hpos : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
      omega
    -- Every x ∉ A + A satisfies A + x = Aᶜ
    have hcompl : ∀ x : 𝔽₂ n, x ∉ A + A → ∀ y : 𝔽₂ n, y + x ∈ A ↔ y ∉ A := by
      intro x hx
      have hdisj : Disjoint A.toFinset (A.toFinset.image (· + x)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨a, ha, rfl⟩
        apply hx
        refine Set.mem_add.mpr ⟨a, Set.mem_toFinset.mp ha, a + x, Set.mem_toFinset.mp hy1, ?_⟩
        rw [← add_assoc, add_self_f2, zero_add]
      have himg_card : (A.toFinset.image (· + x)).card = A.toFinset.card :=
        Finset.card_image_of_injective _ (add_left_injective x)
      have hunion_card : (A.toFinset ∪ A.toFinset.image (· + x)).card = 2 ^ n := by
        have hle : (A.toFinset ∪ A.toFinset.image (· + x)).card ≤ 2 ^ n := by
          rw [← card_f2 n]
          exact Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj, himg_card] at hle ⊢
        omega
      have hunion_univ : A.toFinset ∪ A.toFinset.image (· + x) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hunion_card, card_f2])
      intro y
      constructor
      · intro hyx hy
        have h1 : y + x ∈ A.toFinset := Set.mem_toFinset.mpr hyx
        have h2 : y + x ∈ A.toFinset.image (· + x) :=
          Finset.mem_image.mpr ⟨y, Set.mem_toFinset.mpr hy, rfl⟩
        exact Finset.disjoint_left.mp hdisj h1 h2
      · intro hy
        have hmem : y + x ∈ A.toFinset ∪ A.toFinset.image (· + x) := by
          rw [hunion_univ]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact Set.mem_toFinset.mp h1
        · exfalso
          rcases Finset.mem_image.mp h2 with ⟨a, ha, hae⟩
          have : y = a := add_right_cancel hae.symm
          exact hy (this ▸ Set.mem_toFinset.mp ha)
    -- Stabilizer subspace H = {v | ∀ y, y + v ∈ A ↔ y ∈ A}
    let H : Submodule (ZMod 2) (𝔽₂ n) :=
      { carrier := {v | ∀ y : 𝔽₂ n, y + v ∈ A ↔ y ∈ A}
        add_mem' := fun {u v} hu hv y => by
          rw [← add_assoc, hv (y + u), hu y]
        zero_mem' := fun y => by simp
        smul_mem' := fun r {u} hu y => by
          have hr : r = 0 ∨ r = 1 := by
            fin_cases r
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hr with rfl | rfl
          · simp
          · simpa using hu y }
    have hd_not_H : d ∉ H := by
      intro hdH
      obtain ⟨a, ha⟩ := hA_nonempty
      have haA : a ∈ A := Set.mem_toFinset.mp ha
      have hadA : a + d ∈ A := (hdH a).mpr haA
      apply hd
      exact Set.mem_add.mpr ⟨a, haA, a + d, hadA, by rw [← add_assoc, add_self_f2, zero_add]⟩
    have hxd_H : ∀ x : 𝔽₂ n, x ∉ A + A → x + d ∈ H := by
      intro x hx y
      show y + (x + d) ∈ A ↔ y ∈ A
      rw [← add_assoc, hcompl d hd (y + x), hcompl x hx y, not_not]
    -- Choose a codimension-1 subspace V₀ ≥ H not containing d
    let q : (𝔽₂ n) ⧸ H := Submodule.Quotient.mk d
    have hq_ne : q ≠ 0 := by
      intro hq0
      exact hd_not_H ((Submodule.Quotient.mk_eq_zero H).mp hq0)
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) {q})
    let V₀ : Submodule (ZMod 2) (𝔽₂ n) := W.comap (Submodule.mkQ H)
    have hHV₀ : H ≤ V₀ := by
      intro v hv
      show Submodule.mkQ H v ∈ W
      have : Submodule.mkQ H v = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hv
      rw [this]
      exact W.zero_mem
    have hd_not_V₀ : d ∉ V₀ := by
      intro hdV
      have hqW : q ∈ W := hdV
      have hqS : q ∈ Submodule.span (ZMod 2) {q} := Submodule.subset_span (Set.mem_singleton q)
      have hq0 : q ∈ (⊥ : Submodule (ZMod 2) ((𝔽₂ n) ⧸ H)) := by
        rw [← hW.inf_eq_bot]
        exact ⟨hqS, hqW⟩
      exact hq_ne ((Submodule.mem_bot (ZMod 2)).mp hq0)
    have hV₀_sub : (V₀ : Set (𝔽₂ n)) ⊆ A + A := by
      intro x hxV
      by_contra hx
      have hxdV : x + d ∈ V₀ := hHV₀ (hxd_H x hx)
      have hdV : d ∈ V₀ := by
        have heq : d = x + (x + d) := by rw [← add_assoc, add_self_f2, zero_add]
        rw [heq]
        exact V₀.add_mem hxV hxdV
      exact hd_not_V₀ hdV
    have hfin_V₀ : Module.finrank (ZMod 2) V₀ + 1 = n := by
      have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {q}) = 1 :=
        finrank_span_singleton hq_ne
      have hQ_eq : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {q}) +
          Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) ((𝔽₂ n) ⧸ H) :=
        Submodule.finrank_add_eq_of_isCompl hW
      have hV₀_dim : Module.finrank (ZMod 2) V₀ =
          Module.finrank (ZMod 2) H + Module.finrank (ZMod 2) W := by
        have hf := LinearMap.finrank_range_add_finrank_ker ((Submodule.mkQ H).domRestrict V₀)
        have hker' : LinearMap.ker ((Submodule.mkQ H).domRestrict V₀) =
            H.comap V₀.subtype := by
          ext ⟨x, hx⟩
          simp [Submodule.Quotient.mk_eq_zero]
        have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ((Submodule.mkQ H).domRestrict V₀)) =
            Module.finrank (ZMod 2) H := by
          rw [hker']
          exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hHV₀)
        have hrange' : LinearMap.range ((Submodule.mkQ H).domRestrict V₀) = W := by
          ext y
          constructor
          · rintro ⟨⟨x, hx⟩, rfl⟩
            exact hx
          · intro hy
            obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective H y
            exact ⟨⟨x, hy⟩, rfl⟩
        rw [hker_dim, hrange'] at hf
        omega
      have htot := Submodule.finrank_quotient_add_finrank H
      have hfin_f2 : Module.finrank (ZMod 2) (𝔽₂ n) = n := Module.finrank_fin_fun (ZMod 2)
      omega
    refine ⟨V₀.toAffineSubspace, hV₀_sub, ?_⟩
    have hdir : V₀.toAffineSubspace.direction = V₀ := V₀.toAffineSubspace_direction
    rw [hdir]
    exact le_of_eq hfin_V₀.symm

end OMA

theorem OMA.solution : OMA.R_Green52_green_52_R1.H1 := by
  intro n K A S hK hcard hcov
  have hS : S.card ≤ 3 := hcard.symm ▸ hK
  exact OMA.subspace_of_half_density A (OMA.half_density_of_card_le_three A S hS hcov)
