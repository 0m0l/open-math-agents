import OMAStatements.S_mo_214931
import Mathlib

-- Problem: mo-214931
-- Upstream: https://mathoverflow.net/questions/214931
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_214931
open OMA.S_mo_214931 Multiplicative
variable {G H K : Type} [Group G] [Group H] [Group K] (α β : H →* G)

lemma rel (h : H) :
    hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h) := by
  apply mul_inv_eq_one.mp
  let q := QuotientGroup.mk' (hnnRel α β)
  change q (Monoid.Coprod.inr (ofAdd 1)) * q (Monoid.Coprod.inl (α h)) *
    (q (Monoid.Coprod.inr (ofAdd 1)))⁻¹ * (q (Monoid.Coprod.inl (β h)))⁻¹ = 1
  rw [← map_inv q, ← map_inv q, ← map_mul q, ← map_mul q, ← map_mul q]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨h, rfl⟩)

lemma uniq {f g : HNNExt α β →* K}
    (h : f.comp (hnnInl α β) = g.comp (hnnInl α β))
    (ht : f (hnnStable α β) = g (hnnStable α β)) : f = g := by
  apply QuotientGroup.monoidHom_ext (hnnRel α β)
  apply Monoid.Coprod.hom_ext
  · exact h
  · apply MonoidHom.ext_mint
    exact ht

lemma univ (f : G →* K) (t : K) (ht : ∀ h, t * f (α h) * t⁻¹ = f (β h)) :
    ∃! F : HNNExt α β →* K, F.comp (hnnInl α β) = f ∧ F (hnnStable α β) = t := by
  let L := Monoid.Coprod.lift f (zpowersHom K t)
  have hk : hnnRel α β ≤ L.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simp [L, zpowersHom_apply, ht]
  let F := QuotientGroup.lift _ L hk
  have hf : F.comp (hnnInl α β) = f := by
    ext x
    change L (Monoid.Coprod.inl x) = _
    simp [L]
  have hs : F (hnnStable α β) = t := by
    change L (Monoid.Coprod.inr (ofAdd 1)) = _
    simp [L, zpowersHom_apply]
  exact ⟨F, ⟨hf, hs⟩, fun _ h => uniq α β (h.1.trans hf.symm) (h.2.trans hs.symm)⟩

open HNNExtension
def step (x : Bool × G) : ℤˣ × G := (if x.1 then 1 else -1, x.2)

lemma chain (w : List (Bool × G)) (hw : IsPinchFree α β w) :
    (w.map step).IsChain (fun a b => a.2 ∈ toSubgroup α.range β.range a.1 → a.1 = b.1) := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨b,g⟩ := x
    rcases xs with _ | ⟨⟨c,k⟩,xs⟩
    · simp
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    cases b <;> cases c <;> simp only [IsPinchFree] at hw
    · exact ⟨fun _ => rfl, ih hw⟩
    · exact ⟨fun h => (hw.1 h).elim, ih hw.2⟩
    · exact ⟨fun h => (hw.1 h).elim, ih hw.2⟩
    · exact ⟨fun _ => rfl, ih hw⟩

lemma britton (ha : Function.Injective α) (hb : Function.Injective β) :
    Function.Injective (hnnInl α β) ∧
    ∀ g w, w ≠ [] → IsPinchFree α β w →
      hnnInl α β g * evalHNNTail α β w ∉ (hnnInl α β).range := by
  let e := MonoidHom.ofInjective ha
  let d := MonoidHom.ofInjective hb
  let φ := e.symm.trans d
  let M := HNNExtension G α.range β.range φ
  let i : G →* M := HNNExtension.of
  let s : M := HNNExtension.t
  have ht (h : H) : s * i (α h) * s⁻¹ = i (β h) := by
    have he : φ (e h) = d h := congrArg d (e.symm_apply_apply h)
    have hh := (equiv_eq_conj (φ := φ) (e h)).symm
    rw [he] at hh
    exact hh
  obtain ⟨F, ⟨hi, hs⟩, _⟩ := univ α β i s ht
  have hf (x : G) : F (hnnInl α β x) = i x := DFunLike.congr_fun hi x
  constructor
  · intro x y h
    apply (show Function.Injective i from HNNExtension.of_injective φ)
    rw [← hf, ← hf, h]
  intro g w hw hp h
  obtain ⟨x,hx⟩ := h
  have tail (l : List (Bool × G)) : F (evalHNNTail α β l) =
      ((l.map step).map (fun p => s ^ (p.1 : ℤ) * i p.2)).prod := by
    induction l with
    | nil => simp [evalHNNTail]
    | cons a l ih =>
      obtain ⟨b,y⟩ := a
      cases b <;> simp [evalHNNTail, hf, hs, ih, step]
      exact (zpow_neg_one s).symm
  have eq := congrArg F hx
  rw [hf, map_mul, hf, tail] at eq
  let r : NormalWord.ReducedWord G α.range β.range := ⟨g, w.map step, chain α β w hp⟩
  have hn : w.map step = [] :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ r ⟨x, eq⟩
  exact hw (List.map_eq_nil_iff.mp hn)

lemma gen (n : ℤ) : (ofAdd (1 : ℤ)) ^ n = ofAdd n := by
  apply Multiplicative.toAdd.injective
  simp

lemma split (G : Type) [Group G] :
    Nonempty (HNNExt (MonoidHom.id G) (MonoidHom.id G) ≃* G × Multiplicative ℤ) := by
  let a := MonoidHom.id G
  let i := hnnInl a a
  let s := hnnStable a a
  let f := MonoidHom.inl G (Multiplicative ℤ)
  let t : G × Multiplicative ℤ := (1, ofAdd 1)
  obtain ⟨F, ⟨hi, hs⟩, _⟩ := univ a a f t (by intro h; ext <;> simp [f,t])
  have hf (x : G) : F (i x) = (x,1) := DFunLike.congr_fun hi x
  have hc (x : G) : Commute s (i x) := mul_inv_eq_iff_eq_mul.mp (rel a a x)
  let L : G × Multiplicative ℤ →* HNNExt a a :=
    { toFun := fun p => i p.1 * s ^ p.2.toAdd
      map_one' := by simp
      map_mul' := by
        rintro ⟨x,m⟩ ⟨y,n⟩
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, zpow_add]
        rw [mul_assoc, ← mul_assoc (i y), ((hc y).zpow_left m.toAdd).symm.eq, mul_assoc,
          mul_assoc] }
  have left : L.comp F = MonoidHom.id _ := by
    apply uniq a a
    · apply MonoidHom.ext
      intro x
      change L (F (i x)) = i x
      rw [hf]
      simp [L]
    · change L (F (hnnStable a a)) = s
      rw [hs]
      simp [L,t]
  refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · exact Function.LeftInverse.injective (g := L) (fun x => DFunLike.congr_fun left x)
  · rintro ⟨x,n⟩
    refine ⟨L (x,n), ?_⟩
    change F (i x * hnnStable a a ^ n.toAdd) = _
    rw [map_mul, hf, map_zpow, hs]
    ext <;> simp [t, gen]

end OMA.Aux_mo_214931

open OMA.Aux_mo_214931 OMA.S_mo_214931 Multiplicative in
theorem OMA.solution : type_of% @OMA.S_mo_214931.main := by
  refine ⟨?_, ?_, ?_, OMA.Aux_mo_214931.split⟩
  · intro G H _ _ α β
    exact ⟨rel α β, fun _ _ => univ α β⟩
  · intro G H _ _ α β
    exact britton α β
  intro G H _ _ α β
  obtain ⟨π, ⟨hi, hs⟩, _⟩ := univ α β (1 : G →* Multiplicative ℤ) (ofAdd 1)
    (by intro h; simp)
  have hf (x : G) : π (hnnInl α β x) = 1 := DFunLike.congr_fun hi x
  constructor
  · refine ⟨π, ?_, hf, hs⟩
    intro m
    exact ⟨hnnStable α β ^ m.toAdd, by rw [map_zpow, hs, gen]; rfl⟩
  intro _ _ n
  constructor
  · rintro ⟨x,hx⟩
    have h := congrArg π hx
    rw [hf, map_zpow, hs, gen] at h
    exact congrArg Multiplicative.toAdd h.symm
  · rintro rfl
    simp
