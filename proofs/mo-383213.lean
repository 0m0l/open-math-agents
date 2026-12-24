import OMAStatements.S_mo_383213
import Mathlib

namespace OMA.P_mo_383213

open OMA.S_mo_383213

private abbrev RatGL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℚ
private abbrev Entry (n : ℕ) := Fin n × Fin n

private def evaluate {n : ℕ} (g : RatGL n) : MvPolynomial (Entry n) ℚ →+* ℚ :=
  MvPolynomial.eval fun ij => (g : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2

private noncomputable def conjugacyEntry {n : ℕ} (a b : RatGL n) (ij : Entry n) :
    MvPolynomial (Entry n) ℚ :=
  (∑ k : Fin n, MvPolynomial.X (ij.1, k) * MvPolynomial.C (a.val k ij.2)) -
    (∑ k : Fin n, MvPolynomial.C (b.val ij.1 k) * MvPolynomial.X (k, ij.2))

private theorem conjugacy_iff {n : ℕ} (g a b : RatGL n) :
    g * a = b * g ↔ ∀ ij, evaluate g (conjugacyEntry a b ij) = 0 := by
  rw [Matrix.GeneralLinearGroup.ext_iff]
  simp only [evaluate, conjugacyEntry, map_sub, map_sum, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_eq_zero, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  exact ⟨fun h ij => h ij.1 ij.2, fun h i j => h (i, j)⟩

-- For each a in the finite subgroup, take the products obtained by choosing one entry
-- equation from g * a = b * g for each b. All products vanish iff one b works.
private theorem algebraic_normalizer {n : ℕ} (H : Subgroup (RatGL n)) [Finite H] :
    IsAlgebraicOverQ (Subgroup.normalizer (H : Set (RatGL n))) := by
  classical
  letI := Fintype.ofFinite H
  let p (a : H) (f : H → Entry n) := ∏ b : H, conjugacyEntry a.val b.val (f b)
  refine ⟨{q | ∃ a f, q = p a f}, fun g => ⟨?_, ?_⟩⟩
  · rintro hg q ⟨a, f, rfl⟩
    have hm := (Subgroup.mem_normalizer_iff.mp hg a.val).mp a.property
    let b : H := ⟨g * a.val * g⁻¹, hm⟩
    have hb : g * a.val = b.val * g := by simp [b, mul_assoc]
    change evaluate g (p a f) = 0
    rw [show p a f = ∏ k : H, conjugacyEntry a.val k.val (f k) from rfl, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) ((conjugacy_iff g a.val b.val).mp hb (f b))
  · intro hg
    apply Subgroup.mem_normalizer_fintype
    intro a ha
    let a' : H := ⟨a, ha⟩
    by_contra hab
    have hf (b : H) : ∃ ij, evaluate g (conjugacyEntry a b.val ij) ≠ 0 := by
      by_contra h
      push Not at h
      have he := (conjugacy_iff g a b.val).mpr h
      apply hab
      simpa [he, mul_assoc] using b.property
    choose f hf using hf
    have hz : evaluate g (p a' f) = 0 := hg _ ⟨a', f, rfl⟩
    rw [show p a' f = ∏ b : H, conjugacyEntry a'.val b.val (f b) from rfl, map_prod] at hz
    exact (Finset.prod_ne_zero_iff.mpr (fun b _ => hf b)) hz

private theorem algebraic_inf {n : ℕ} {G K : Subgroup (RatGL n)}
    (hG : IsAlgebraicOverQ G) (hK : IsAlgebraicOverQ K) : IsAlgebraicOverQ (G ⊓ K) := by
  obtain ⟨S, hS⟩ := hG
  obtain ⟨T, hT⟩ := hK
  refine ⟨S ∪ T, fun g => ?_⟩
  simp [Subgroup.mem_inf, hS, hT, Set.mem_union, or_imp, forall_and]

end OMA.P_mo_383213

open OMA.S_mo_383213 OMA.P_mo_383213

theorem OMA.solution : type_of% @OMA.S_mo_383213.main := by
  intro Γ _ hΓ H hH
  obtain ⟨n, G, hG, ι, hι, hιG, hc⟩ := hΓ
  let K := H.map ι
  let M := Subgroup.normalizer (K : Set (Matrix.GeneralLinearGroup (Fin n) ℚ))
  let N := Subgroup.normalizer (H : Set Γ)
  let j := ι.comp N.subtype
  letI : Finite K := Finite.of_surjective
    (fun h : H => (⟨ι h.val, Subgroup.mem_map.mpr ⟨h.val, h.property, rfl⟩⟩ : K))
    (by rintro ⟨_, h⟩; obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp h; exact ⟨⟨x, hx⟩, rfl⟩)
  have hn : M.comap ι = N := by
    change (Subgroup.normalizer (↑(H.map ι) : Set _)).comap ι =
      Subgroup.normalizer (H : Set Γ)
    rw [Subgroup.comap_normalizer_eq_of_le_range (Subgroup.map_le_range ι H),
      Subgroup.comap_map_eq_self_of_injective hι]
  have hj : j.range = ι.range ⊓ M := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, ← hn, Subgroup.map_comap_eq]
  have hc' : (ι.range ⊓ M).Commensurable ((G ⊓ intPoints n) ⊓ M) :=
    ⟨Subgroup.relIndex_inter_ne_zero hc.1 M, Subgroup.relIndex_inter_ne_zero hc.2 M⟩
  refine ⟨n, G ⊓ M, algebraic_inf hG (algebraic_normalizer K), j,
    hι.comp N.subtype_injective, ?_, ?_⟩
  · rw [hj]
    exact inf_le_inf_right _ hιG
  · rw [hj, inf_right_comm G M]
    exact hc'
