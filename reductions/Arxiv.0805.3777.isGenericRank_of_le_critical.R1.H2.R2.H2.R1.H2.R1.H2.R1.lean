import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R1

-- Problem: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @yxchen-leo

/-!
# Bilinear interpolation for three-slice rectangular formats

We use the dual span and block combination lemmas of @mattdorman
in the parent reduction (PR 184372).
For r pairs of points in dimensions 3 and b let W be the space of
bilinear forms vanishing on all pairs. The expected dimension is w = 3b-r.
The subspace L_t also annihilating the tangent at pair t has expected
dimension h = 2b-1-r. Use s = r-c linear relations on a tuple in the
direct sum of the L_t. If they force the tuple to vanish, a choice of c
independent vectors in the kernel yields the required last coordinates.

The case h = 0 is proved here. H1 asks for independence in groups of
size at most floor(w/h). H2 uses general relations exactly where
rounding prevents that partition.
-/

namespace RectangularInterpolation

open ThreeSliceOddEvenEngine

/-- Choose c independent vectors of the kernel. No rank condition on U is needed. -/
theorem relations {r c s : ℕ} (h : c+s ≤ r) (U : Fin s → Fin r → ℂ) :
    ∃ z : Fin r → Fin c → ℂ, (∀ g k, ∑ t, U g t * z t k = 0) ∧
      (∀ a : Fin c → ℂ, (∀ t, ∑ k, z t k * a k = 0) → ∀ k, a k = 0) := by
  let M : Matrix (Fin s) (Fin r) ℂ := U
  let f := M.mulVecLin
  have hk : c ≤ Module.finrank ℂ (LinearMap.ker f) := by
    have hdim := LinearMap.finrank_range_add_finrank_ker f
    have hr := Submodule.finrank_le (LinearMap.range f)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim hr
    omega
  let B := Module.finBasis ℂ (LinearMap.ker f)
  let v (i : Fin c) := B (Fin.castLE hk i)
  have hv : LinearIndependent ℂ v :=
    B.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)
  refine ⟨fun t k => (v k).val t, ?_, ?_⟩
  · intro g k
    have z : f (v k).val = 0 := LinearMap.mem_ker.mp (v k).property
    exact congrFun z g
  · intro a ha
    apply Fintype.linearIndependent_iff.mp hv a
    apply Subtype.ext
    change ((∑ k, a k • v k : LinearMap.ker f) : Fin r → ℂ) = 0
    ext t
    simpa [Finset.sum_apply, mul_comm] using ha t

/-- The pointwise bilinear conditions plus one weighted relation per row of U
force the tensor annihilator to be zero. -/
theorem span {b c r s : ℕ} (h : c+s ≤ r)
    (x : Fin r → Fin 3 → ℂ) (y : Fin r → Fin b → ℂ)
    (U : Fin s → Fin r → ℂ)
    (inj : ∀ F : Fin r → Fin 3 → Fin b → ℂ,
      (∀ t a, ∑ i, ∑ j, (x a i * y a j) * F t i j = 0) →
      (∀ t i, ∑ j, y t j * F t i j = 0) →
      (∀ t j, ∑ i, x t i * F t i j = 0) →
      (∀ g i j, ∑ t, U g t * F t i j = 0) → F = 0) :
    ∃ x : Fin r → Fin 3 → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k)) := by
  obtain ⟨z, hz, full⟩ := relations h U
  refine ⟨x, y, z, ?_⟩
  have detect (H : Fin 3 → Fin b → Fin c → ℂ)
      (hy : ∀ t i, ∑ j, ∑ k, (y t j * z t k) * H i j k = 0)
      (hx : ∀ t j, ∑ i, ∑ k, (x t i * z t k) * H i j k = 0)
      (hp : ∀ a k, ∑ i, ∑ j, (x a i * y a j) * H i j k = 0) : H = 0 := by
    let F (t : Fin r) (i : Fin 3) (j : Fin b) := ∑ k, z t k * H i j k
    have fw (t a : Fin r) : ∑ i, ∑ j, (x a i * y a j) * F t i j = 0 := by
      calc
        _ = ∑ k, z t k * (∑ i, ∑ j, (x a i * y a j) * H i j k) := by
          simp only [F, Finset.mul_sum]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun k i => ∑ j, z t k * (x a i * y a j * H i j k))]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by simp [hp]
    have fr (g : Fin s) (i : Fin 3) (j : Fin b) : ∑ t, U g t * F t i j = 0 := by
      simp only [F, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hz]
    have hF := inj F fw (fun t i => by simpa only [F, Finset.mul_sum, mul_assoc] using hy t i)
      (fun t j => by simpa only [F, Finset.mul_sum, mul_assoc] using hx t j) fr
    funext i j k
    exact full (H i j) (fun t => congrFun (congrFun (congrFun hF t) i) j) k
  intro T
  obtain ⟨u,v,w,_,he⟩ := augmented_span_of_annihilator x y z
    (fun _ : Fin 0 => 0) (fun _ : Fin 0 => 0)
    (fun H hy hx hp _ => detect H hy hx hp) T
  exact ⟨u,v,w,fun i j k => by simpa using he i j k⟩

/-- Width-one blocks already settle the case of zero expected local dimension. -/
theorem boundary {b c r : ℕ} (hb : 1 ≤ b) (cr : c ≤ r) (hr : 2*b-1 ≤ r) :
    ∃ x : Fin r → Fin 3 → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (y t j * z t k) + x t i * (v t j * z t k) +
            x t i * (y t j * w t k)) := by
  classical
  let C : Fin c → Type := fun _ => Fin 1
  let label (t : Fin r) : Option (Fin c) :=
    if h : t.val < c then some ⟨t.val,h⟩ else none
  have each (g : Fin c) :
      ∃ X : Fin r → Fin 3 → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → C g → ℂ,
        ∀ T : Fin 3 → Fin b → C g → ℂ, ∃ u : Fin r → Fin 3 → ℂ,
          ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → C g → ℂ, ∀ i j l,
            T i j l = ∑ t, ((if label t = some g then u t i * (Y t j * Z t l) +
              X t i * (v t j * Z t l) else 0) + X t i * (Y t j * w t l)) := by
    obtain ⟨e, he⟩ := split_of_injective (Fintype.card_fin r)
      (fun _ : Fin 1 => Fin.castLE cr g) (fun i j _ => Subsingleton.elim i j)
    apply restricted_tangent_of_split (fun t => label t = some g) e _
      (local_one_slice_corner 1 b r (by decide) hb (by omega) (by omega))
    intro a
    rw [he]
    simp [label, g.isLt]
  obtain ⟨x,y,z,all⟩ := spans_of_dep_blocks label each
  let e : Sigma C ≃ Fin c := Fintype.equivFinOfCardEq (by simp [C])
  refine ⟨x,y,fun t k => z t (e.symm k),?_⟩
  intro T
  obtain ⟨u,v,w,ht⟩ := all (fun i j k => T i j (e k))
  refine ⟨u,v,fun t k => w t (e.symm k),?_⟩
  intro i j k
  simpa only [Equiv.apply_symm_apply] using ht i j (e.symm k)

end RectangularInterpolation

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-- Disjoint groups. The slots in each residue class have to be independent. -/
def H1 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b + 2 ≤ c → c < 2 * (b - 1) →
    (∀ k : ℕ, (b, c) ≠ (2 * k + 1, 2 * k + 3)) →
    let r := 3 * b * c ⌈/⌉ (3 + b + c - 2)
    let s := r - c
    let h := 2 * b - 1 - r
    let w := 3 * b - r
    0 < h → r ≤ s * (w / h) →
    ∃ x : Fin r → Fin 3 → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∀ F : Fin r → Fin 3 → Fin b → ℂ,
        (∀ t a, ∑ i, ∑ j, (x a i * y a j) * F t i j = 0) →
        (∀ t i, ∑ j, y t j * F t i j = 0) →
        (∀ t j, ∑ i, x t i * F t i j = 0) →
        (∀ g : Fin s, ∀ i j, ∑ t : Fin r, (if t.val % s = g.val then F t i j else 0) = 0) → F = 0

/-- The rounding gap. Allow each slot to participate in several relations. -/
def H2 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b + 2 ≤ c → c < 2 * (b - 1) →
    (∀ k : ℕ, (b, c) ≠ (2 * k + 1, 2 * k + 3)) →
    let r := 3 * b * c ⌈/⌉ (3 + b + c - 2)
    let s := r - c
    let h := 2 * b - 1 - r
    let w := 3 * b - r
    0 < h → s * (w / h) < r →
    ∃ x : Fin r → Fin 3 → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∃ U : Fin s → Fin r → ℂ, ∀ F : Fin r → Fin 3 → Fin b → ℂ,
        (∀ t a, ∑ i, ∑ j, (x a i * y a j) * F t i j = 0) →
        (∀ t i, ∑ j, y t j * F t i j = 0) →
        (∀ t j, ∑ i, x t i * F t i j = 0) →
        (∀ g i j, ∑ t, U g t * F t i j = 0) → F = 0

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro grouped mixed b c hb lo hi skip
  let r := 3 * b * c ⌈/⌉ (3 + b + c - 2)
  let s := r - c
  let h := 2 * b - 1 - r
  let w := 3 * b - r
  have cr : c ≤ r := by
    have d : 0 < 3 + b + c - 2 := by omega
    by_contra! bad
    have he : 3 * b * c ≤ (3 + b + c - 2) * r := (ceilDiv_le_iff_le_mul d).mp
      (show 3 * b * c ⌈/⌉ (3 + b + c - 2) ≤ r from le_rfl)
    have small := Nat.mul_lt_mul_of_pos_left bad d
    exact (not_lt_of_ge (Nat.mul_le_mul_right c (show 3 + b + c - 2 ≤ 3 * b by omega)))
      (lt_of_le_of_lt he small)
  have hs : c+s ≤ r := by dsimp [s]; omega
  dsimp only
  apply CriticalReduction.bounded_of_witness
  by_cases edge : 2*b-1 ≤ r
  · exact RectangularInterpolation.boundary (by omega) cr edge
  have hp : 0 < h := by dsimp [h]; omega
  by_cases room : r ≤ s * (w / h)
  · obtain ⟨x,y,inject⟩ := grouped b c hb lo hi skip hp room
    let U (g : Fin s) (t : Fin r) : ℂ := if t.val % s = g.val then 1 else 0
    apply RectangularInterpolation.span hs x y U
    intro F fa fb fc zero
    apply inject F fa fb fc
    intro g i j
    simpa only [U, ite_mul, one_mul, zero_mul] using zero g i j
  · obtain ⟨x,y,U,inject⟩ := mixed b c hb lo hi skip hp (lt_of_not_ge room)
    exact RectangularInterpolation.span hs x y U inject

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R1_H2_R1
