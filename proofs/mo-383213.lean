import OMAStatements.S_mo_383213
import Mathlib
open OMA.S_mo_383213 MvPolynomial
private abbrev MatG (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℚ
private noncomputable def entryDiff {n} (a b : MatG n) (i j : Fin n) : MvPolynomial (Fin n × Fin n) ℚ :=
  (∑ k, X (i,k) * C (a.val k j)) - ∑ k, C (b.val i k) * X (k,j)
private lemma entryTest {n} (a b g : MatG n) :
    (∀ i j, eval (fun ij : Fin n × Fin n => g.val ij.1 ij.2) (entryDiff a b i j) = 0) ↔ g*a = b*g := by
  simp only [entryDiff, map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero]
  constructor
  · intro h; apply Units.ext; apply Matrix.ext; exact h
  · intro h i j; exact congrArg (fun u : MatG n => u.val i j) h
private lemma normAlg {n} (K : Subgroup (MatG n)) [Finite K] : IsAlgebraicOverQ (Subgroup.normalizer (K : Set (MatG n))) := by
  classical
  letI := Fintype.ofFinite K
  let e := fun (g : MatG n) (ij : Fin n × Fin n) => g.val ij.1 ij.2
  let t := fun (a : K) (f : K → Fin n × Fin n) => ∏ b : K, entryDiff a b (f b).1 (f b).2
  refine ⟨{p | ∃ a f, p = t a f}, ?_⟩
  intro g
  change _ ↔ ∀ p, (∃ a f, p = t a f) → eval (e g) p = 0
  constructor
  · intro hg p hp
    obtain ⟨a,f,rfl⟩ := hp
    have hb := ((Subgroup.mem_normalizer_iff.mp hg) a).mp a.property
    let b : K := ⟨_,hb⟩
    have h : g*a.val = b.val*g := by simp [b, mul_assoc]
    simp only [t, map_prod]
    apply Finset.prod_eq_zero (i := b) (f := fun c : K => eval (e g) (entryDiff a c (f c).1 (f c).2)) (Finset.mem_univ b)
    change eval (fun ij : Fin n × Fin n => g.val ij.1 ij.2) (entryDiff a.val b.val (f b).1 (f b).2) = 0
    exact (entryTest (n := n) a.val b.val g).2 h (f b).1 (f b).2
  · intro hp
    have hh (a : K) : ∃ b : K, g*a.val = b.val*g := by
      by_contra! hn
      have hn' (b : K) := mt (entryTest a b g).mp (hn b)
      push_neg at hn'
      choose i j hij using hn'
      let f := fun b => (i b,j b)
      have hz := hp _ ⟨a,f,rfl⟩
      simp only [t, map_prod, Finset.prod_eq_zero_iff] at hz
      obtain ⟨b,_,hb⟩ := hz
      exact hij b hb
    choose F hF using hh
    have hi : Function.Injective F := by
      intro a b h; apply Subtype.ext; apply mul_left_cancel (a := g); rw [hF,hF,h]
    have hs := Finite.surjective_of_injective hi
    intro a
    constructor
    · intro ha; have he := congrArg (· * g⁻¹) (hF ⟨a,ha⟩); simp only [mul_inv_cancel_right] at he; rw [he]; exact (F ⟨a,ha⟩).property
    · intro ha; obtain ⟨b,hb⟩ := hs ⟨_,ha⟩; have h := hF b; rw [hb] at h; change g*b.val = g*a*g⁻¹*g at h; simp [mul_assoc] at h; exact h ▸ b.property
private lemma intersectAlg {n} {A B : Subgroup (MatG n)} (a : IsAlgebraicOverQ A) (b : IsAlgebraicOverQ B) : IsAlgebraicOverQ (A ⊓ B) := by
  obtain ⟨S,hS⟩ := a; obtain ⟨T,hT⟩ := b
  exact ⟨S ∪ T, fun g => by simp only [Subgroup.mem_inf,hS,hT, Set.mem_union]; grind⟩
private lemma restrictIndex {D : Type} [Group D] (A B N : Subgroup D) (h : A.relIndex B ≠ 0) : (A ⊓ N).relIndex (B ⊓ N) ≠ 0 := by
  classical
  apply Subgroup.relIndex_inf_ne_zero
  · haveI : (A.subgroupOf B).FiniteIndex := ⟨h⟩
    let f := Subgroup.inclusion (inf_le_left : B ⊓ N ≤ B)
    let T := A.subgroupOf B
    change (T.comap f).index ≠ 0
    let φ : ((B ⊓ N : Subgroup D) ⧸ T.comap f) → (B ⧸ T) := fun x => (f x.out : B)
    haveI := Finite.of_injective φ (by
      intro x y hh
      have h1 : (f x.out)⁻¹ * f y.out ∈ T := QuotientGroup.eq.mp hh
      have h2 : x.out⁻¹ * y.out ∈ T.comap f := by simpa only [Subgroup.mem_comap, map_inv,map_mul] using h1
      have he := QuotientGroup.eq.mpr h2
      simpa only [Quotient.out_eq] using he)
    exact Subgroup.index_ne_zero_of_finite
  · simp [Subgroup.relIndex_eq_one.mpr (inf_le_right : B ⊓ N ≤ N)]
theorem OMA.solution : type_of% @OMA.S_mo_383213.main := by
  classical
  intro Γ _ ⟨n,G,hG,i,hi,hle,hc⟩ H hfin
  let K := H.map i
  haveI : Finite K := Finite.of_surjective (i.subgroupMap H) (MonoidHom.subgroupMap_surjective i H)
  let N := Subgroup.normalizer (K : Set (MatG n))
  let M := Subgroup.normalizer (H : Set Γ)
  have hm : N.comap i = M := by
    ext x
    change i x ∈ Subgroup.normalizer (H.map i : Set _) ↔ x ∈ Subgroup.normalizer (H : Set _)
    simp only [Subgroup.mem_normalizer_iff]
    constructor
    · intro h y; have hh := h (i y); simpa only [← map_inv, ← map_mul, Subgroup.mem_map_iff_mem hi] using hh
    · intro h y; constructor
      · rintro ⟨a,ha,rfl⟩; exact ⟨_, (h a).mp ha, by simp⟩
      · rintro ⟨a,ha,he⟩
        have hy : i (x⁻¹*a*x) = y := by simp [he,mul_assoc]
        refine ⟨_,(h (x⁻¹*a*x)).mpr (by simpa [mul_assoc] using ha),hy⟩
  have hr : (i.comp M.subtype).range = i.range ⊓ N := by rw [MonoidHom.range_comp,Subgroup.range_subtype,← hm,Subgroup.map_comap_eq]
  refine ⟨n,G ⊓ N,intersectAlg hG (normAlg K),i.comp M.subtype,hi.comp Subtype.val_injective,?_,?_⟩
  · rw [hr]; exact inf_le_inf_right _ hle
  · rw [hr, inf_right_comm G]; exact ⟨restrictIndex _ _ _ hc.1,restrictIndex _ _ _ hc.2⟩
