import OMAReductions.R_Green53_green_53_R1

/-!
# Half-Density Hyperplane Elimination for Green's Open Problem 53 (`R1.H2`)

Unconditionally proves the Stabilizer-Coset Hyperplane Theorem in `𝔽₂^n`:
if `A : Finset (𝔽₂ n)` satisfies `2 * A.card ≥ 2 ^ n`, then either `A + A = univ`, or the missing
set `(A + A)ᶜ` is a single coset `d + S` of the translation stabilizer `S ≤ 𝔽₂^n` of `A` with
`d ∉ S`. Choosing a linear functional `r : 𝔽₂^n →ₗ[ZMod 2] ZMod 2` vanishing on `S` with
`r d = 1` yields `ker r ⊆ A + A`, i.e. a codimension-1 linear subspace inside `A + A`.

This unconditionally closes:
- all colorings with `K ≤ 2` colors (with explicit codimension `c(K) = 1`),
- all `n = 0` instances, and
- all colorings in which some color class has density at least `1/2`.

The surviving open cases (`1 ≤ n`, every color class of density strictly below `1/2`, so `K ≥ 3`)
are split cleanly into:
- `H1`: the 3-coloring case (`K = 3`), and
- `H2`: the general multi-coloring case (`K ≥ 4`).
-/

namespace OMA.R_Green53_green_53_R1_H2_R1

open scoped Pointwise Classical

/-- Three-coloring open subcase (`K = 3`, `1 ≤ n`, every color class strictly below half density). -/
def H1 : Prop :=
  ∃ c3 : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (χ : 𝔽₂ n → Fin 3),
    (∀ i : Fin 3, 2 * (Finset.univ.filter fun x => χ x = i).card < 2 ^ n) →
    ∃ (i : Fin 3) (v : 𝔽₂ n) (r : Fin c3 → 𝔽₂ n),
      ∀ w : 𝔽₂ n, (∀ j : Fin c3, ∑ t : Fin n, r j t * w t = 0) →
        v + w ∈ {x | χ x = i} + {x | χ x = i}

/-- Multi-coloring open subcase (`K ≥ 4`, `1 ≤ n`, every color class strictly below half density). -/
def H2 : Prop :=
  ∃ c : ℕ → ℕ, ∀ (n K : ℕ), 1 ≤ n → 4 ≤ K → ∀ (χ : 𝔽₂ n → Fin K),
    (∀ i : Fin K, 2 * (Finset.univ.filter fun x => χ x = i).card < 2 ^ n) →
    ∃ (i : Fin K) (v : 𝔽₂ n) (r : Fin (c K) → 𝔽₂ n),
      ∀ w : 𝔽₂ n, (∀ j : Fin (c K), ∑ t : Fin n, r j t * w t = 0) →
        v + w ∈ {x | χ x = i} + {x | χ x = i}

lemma add_self_f2 {n : ℕ} (x : 𝔽₂ n) : x + x = 0 := by
  ext t
  change (x t + x t : ZMod 2) = 0
  generalize x t = z
  fin_cases z
  · rfl
  · rfl

lemma card_f2 (n : ℕ) : Fintype.card (𝔽₂ n) = 2 ^ n := by
  simp [Fintype.card_pi]

lemma half_density_complement_eq {n : ℕ} (A : Finset (𝔽₂ n))
    (hA : 2 ^ n ≤ 2 * A.card) {d : 𝔽₂ n} (hd : d ∉ (A : Set (𝔽₂ n)) + (A : Set (𝔽₂ n))) :
    ∀ x : 𝔽₂ n, x ∈ A ↔ d + x ∉ A := by
  have hdisj : Disjoint A (A.image (fun a => d + a)) := by
    rw [Finset.disjoint_left]
    intro x hxA hxImg
    rcases Finset.mem_image.mp hxImg with ⟨a, haA, rfl⟩
    apply hd
    refine ⟨d + a, hxA, a, haA, ?_⟩
    dsimp only
    rw [add_assoc, add_self_f2, add_zero]
  have hinj : Function.Injective (fun a : 𝔽₂ n => d + a) := add_right_injective d
  have hcard_img : (A.image (fun a => d + a)).card = A.card :=
    Finset.card_image_of_injective A hinj
  have hcard_union : (A ∪ A.image (fun a => d + a)).card = 2 * A.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_img, two_mul]
  have huniv_le : (A ∪ A.image (fun a => d + a)).card ≤ Fintype.card (𝔽₂ n) :=
    Finset.card_le_univ _
  have hcard_eq : (A ∪ A.image (fun a => d + a)).card = Fintype.card (𝔽₂ n) := by
    have hc := card_f2 n
    omega
  have hunion_univ : A ∪ A.image (fun a => d + a) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard_eq
  intro x
  constructor
  · intro hxA hdxA
    have hmem : d + x ∈ A.image (fun a => d + a) := Finset.mem_image_of_mem _ hxA
    exact Finset.disjoint_left.mp hdisj hdxA hmem
  · intro hdxNotA
    have hmem : d + x ∈ A ∪ A.image (fun a => d + a) := by
      rw [hunion_univ]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact False.elim (hdxNotA h1)
    · rcases Finset.mem_image.mp h2 with ⟨a, haA, haeq⟩
      have : a = x := hinj haeq
      exact this ▸ haA

lemma half_density_hyperplane {n : ℕ} (A : Finset (𝔽₂ n))
    (hA : 2 ^ n ≤ 2 * A.card) :
    ∃ r : 𝔽₂ n, ∀ w : 𝔽₂ n, (∑ t : Fin n, r t * w t = 0) →
      w ∈ (A : Set (𝔽₂ n)) + (A : Set (𝔽₂ n)) := by
  have hA_ne : A.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  by_cases hall : ∀ w : 𝔽₂ n, w ∈ (A : Set (𝔽₂ n)) + (A : Set (𝔽₂ n))
  · exact ⟨0, fun w _ => hall w⟩
  · push Not at hall
    rcases hall with ⟨d, hd⟩
    let S : Submodule (ZMod 2) (𝔽₂ n) :=
      { carrier := { s : 𝔽₂ n | ∀ x : 𝔽₂ n, x ∈ A ↔ s + x ∈ A }
        zero_mem' := fun x => by simp
        add_mem' := fun {s₁ s₂} hs₁ hs₂ x => by
          rw [hs₁ x, hs₂ (s₁ + x), ← add_assoc, add_comm s₂ s₁]
        smul_mem' := fun c {s} hs x => by
          have hc : c = 0 ∨ c = 1 := by
            fin_cases c
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hc with rfl | rfl
          · simp
          · simpa using hs x }
    have hd_not_S : d ∉ S := by
      intro hdS
      rcases hA_ne with ⟨a, ha⟩
      have hda : d + a ∈ A := (hdS a).mp ha
      apply hd
      refine ⟨d + a, hda, a, ha, ?_⟩
      dsimp only
      rw [add_assoc, add_self_f2, add_zero]
    have hmk_ne : Submodule.Quotient.mk (p := S) d ≠ 0 := by
      intro h0
      exact hd_not_S ((Submodule.Quotient.mk_eq_zero S).mp h0)
    let b := Module.Basis.ofVectorSpace (ZMod 2) ((𝔽₂ n) ⧸ S)
    have hrepr_ne : b.repr (Submodule.Quotient.mk (p := S) d) ≠ 0 := by
      intro h0
      exact hmk_ne (b.repr.injective (by simpa using h0))
    obtain ⟨i0, hi0⟩ : ∃ i0, b.repr (Submodule.Quotient.mk (p := S) d) i0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hrepr_ne (Finsupp.ext h)
    let φ : (𝔽₂ n) →ₗ[ZMod 2] ZMod 2 := (b.coord i0).comp S.mkQ
    have hφ_S : ∀ s ∈ S, φ s = 0 := fun s hs => by
      simp [φ, (Submodule.Quotient.mk_eq_zero S).mpr hs]
    have hφ_d : φ d = 1 := by
      have hne : φ d ≠ 0 := hi0
      have h01 : φ d = 0 ∨ φ d = 1 := by
        generalize φ d = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h01 with h0 | h1
      · exact False.elim (hne h0)
      · exact h1
    let r : 𝔽₂ n := fun t => φ (Pi.single t 1)
    have hφ_dot : ∀ w : 𝔽₂ n, φ w = ∑ t : Fin n, r t * w t := by
      intro w
      have hw : w = ∑ t : Fin n, w t • Pi.single t (1 : ZMod 2) := by
        ext t
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨r, fun w hw => ?_⟩
    by_contra hw_not
    have hwd_S : w + d ∈ S := by
      intro x
      have h1 := half_density_complement_eq A hA hd x
      have h2 := half_density_complement_eq A hA hw_not (d + x)
      rw [add_assoc]
      tauto
    have h0 : φ (w + d) = 0 := hφ_S (w + d) hwd_S
    rw [map_add, hφ_dot w, hw, zero_add, hφ_d] at h0
    exact one_ne_zero h0

lemma exists_large_class_of_le_two {n K : ℕ} (hK : K ≤ 2) (χ : 𝔽₂ n → Fin K) :
    ∃ i : Fin K, 2 ^ n ≤ 2 * (Finset.univ.filter fun x => χ x = i).card := by
  have hsum : ∑ i : Fin K, (Finset.univ.filter fun x => χ x = i).card = 2 ^ n := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (𝔽₂ n))) (t := (Finset.univ : Finset (Fin K)))
      (f := χ) (fun x _ => Finset.mem_univ (χ x))
    rw [Finset.card_univ, card_f2] at h1
    exact h1.symm
  have hKne : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0
    exact Fin.elim0 (χ 0)
  by_contra hnone
  push Not at hnone
  have hlt : ∑ i : Fin K, 2 * (Finset.univ.filter fun x => χ x = i).card <
      ∑ _i : Fin K, 2 ^ n := by
    exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hKne⟩⟩)
      (fun i _ => hnone i)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hlt
  have hle : K * 2 ^ n ≤ 2 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hK
  omega

lemma solve_of_half_class {n K m : ℕ} (hm : 1 ≤ m) (χ : 𝔽₂ n → Fin K)
    (i : Fin K) (hi : 2 ^ n ≤ 2 * (Finset.univ.filter fun x => χ x = i).card) :
    ∃ (v : 𝔽₂ n) (r : Fin m → 𝔽₂ n),
      ∀ w : 𝔽₂ n, (∀ j : Fin m, ∑ t : Fin n, r j t * w t = 0) →
        v + w ∈ {x | χ x = i} + {x | χ x = i} := by
  let A : Finset (𝔽₂ n) := Finset.univ.filter fun x => χ x = i
  obtain ⟨r0, hr0⟩ := half_density_hyperplane A hi
  refine ⟨0, fun _ => r0, fun w hw => ?_⟩
  rw [zero_add]
  have hmem : w ∈ (A : Set (𝔽₂ n)) + (A : Set (𝔽₂ n)) := hr0 w (hw ⟨0, hm⟩)
  simpa [A] using hmem

lemma solve_of_n_zero {K m : ℕ} (χ : 𝔽₂ 0 → Fin K) :
    ∃ (i : Fin K) (v : 𝔽₂ 0) (r : Fin m → 𝔽₂ 0),
      ∀ w : 𝔽₂ 0, (∀ j : Fin m, ∑ t : Fin 0, r j t * w t = 0) →
        v + w ∈ {x | χ x = i} + {x | χ x = i} := by
  refine ⟨χ 0, 0, fun _ => 0, fun w _ => ?_⟩
  have hw0 : w = 0 := Subsingleton.elim w 0
  subst hw0
  refine ⟨0, rfl, 0, rfl, by simp⟩

theorem main : H1 → H2 → OMA.R_Green53_green_53_R1.H2 := by
  rintro ⟨c3, hc3⟩ ⟨c4, hc4⟩
  refine ⟨fun K => if K ≤ 2 then 1 else if K = 3 then max 1 c3 else max 1 (c4 K), ?_⟩
  intro n K χ
  by_cases hn0 : n = 0
  · subst hn0
    exact solve_of_n_zero χ
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  by_cases hK2 : K ≤ 2
  · obtain ⟨i, hi⟩ := exists_large_class_of_le_two hK2 χ
    have hcm : 1 ≤ (if K ≤ 2 then 1 else if K = 3 then max 1 c3 else max 1 (c4 K)) := by
      simp [hK2]
    obtain ⟨v, r, hr⟩ := solve_of_half_class hcm χ i hi
    exact ⟨i, v, r, hr⟩
  by_cases hhalf : ∃ i : Fin K, 2 ^ n ≤ 2 * (Finset.univ.filter fun x => χ x = i).card
  · rcases hhalf with ⟨i, hi⟩
    have hcm : 1 ≤ (if K ≤ 2 then 1 else if K = 3 then max 1 c3 else max 1 (c4 K)) := by
      split_ifs <;> omega
    obtain ⟨v, r, hr⟩ := solve_of_half_class hcm χ i hi
    exact ⟨i, v, r, hr⟩
  push Not at hhalf
  by_cases hK3 : K = 3
  · subst hK3
    obtain ⟨i, v, r, hr⟩ := hc3 n hn1 χ hhalf
    have hif : (if (3 : ℕ) ≤ 2 then 1 else if (3 : ℕ) = 3 then max 1 c3 else max 1 (c4 3)) =
        max 1 c3 := by simp
    refine ⟨i, v, fun j => if hj : j.val < c3 then r ⟨j.val, hj⟩ else 0, fun w hw => ?_⟩
    apply hr w
    intro j
    have hj : j.val < (if (3 : ℕ) ≤ 2 then 1 else if (3 : ℕ) = 3 then max 1 c3 else max 1 (c4 3)) := by
      rw [hif]
      exact lt_of_lt_of_le j.isLt (le_max_right 1 c3)
    have h := hw ⟨j.val, hj⟩
    simpa [j.isLt] using h
  · have hK4 : 4 ≤ K := by omega
    obtain ⟨i, v, r, hr⟩ := hc4 n K hn1 hK4 χ hhalf
    have hif : (if K ≤ 2 then 1 else if K = 3 then max 1 c3 else max 1 (c4 K)) =
        max 1 (c4 K) := by simp [hK2, hK3]
    refine ⟨i, v, fun j => if hj : j.val < c4 K then r ⟨j.val, hj⟩ else 0, fun w hw => ?_⟩
    apply hr w
    intro j
    have hj : j.val < (if K ≤ 2 then 1 else if K = 3 then max 1 c3 else max 1 (c4 K)) := by
      rw [hif]
      exact lt_of_lt_of_le j.isLt (le_max_right 1 (c4 K))
    have h := hw ⟨j.val, hj⟩
    simpa [j.isLt] using h

end OMA.R_Green53_green_53_R1_H2_R1
