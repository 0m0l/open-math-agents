import OMAStatements.S_mo_248145
import Mathlib

-- Problem: mo-248145
-- Upstream: https://mathoverflow.net/questions/248145
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_248145

namespace OMA.Aux_mo_248145

variable {G H : Type} [Group G] [Group H]

lemma liftBase {B : ∀ (K : Type) [Group K], Prop} (h : B G) : ElemClosure B G :=
  fun _ b _ _ _ _ _ => b G h

lemma enlarge (P : ∀ (K : Type) [Group K], Prop)
    (hp : ∀ (K : Type) [Group K], P K → ElemClosure BaseFA K) :
    ElemClosure (fun K _ => BaseFA K ∨ P K) G ↔ ElemClosure BaseFA G := by
  constructor
  · intro h C b i s q e u
    exact h C (fun K _ a => a.elim (b K) (fun x => hp K x C b i s q e u)) i s q e u
  · intro h C b i s q e u
    exact h C (fun K _ a => b K (.inl a)) i s q e u

lemma solv (h : Group.IsSolvable G) : ElemClosure BaseFA G := by
  obtain ⟨n, hn⟩ := h.solvable
  clear h
  induction n generalizing G with
  | zero =>
    apply liftBase
    right
    have ht : ∀ x : G, x = 1 := fun x => Subgroup.mem_bot.mp
      (hn ▸ (show x ∈ derivedSeries G 0 from Subgroup.mem_top x))
    intro a b
    rw [ht a, ht b]
  | succ n ih =>
    let N := derivedSeries G n
    have hq : derivedSeries (G ⧸ N) n = ⊥ := by
      rw [← map_derivedSeries_eq (f := QuotientGroup.mk' N) QuotientGroup.mk_surjective,
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    intro C b i s q e u
    refine e G N (b N (.inr ?_)) (ih hq C b i s q e u)
    intro x y
    apply Subtype.ext
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply Subgroup.mem_bot.mp
    rw [← hn, derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator x.property y.property

lemma loc (h : IsLocallyFinite G) : ElemClosure BaseFA G := by
  classical
  intro C b i s q e u
  refine u G (Finset G) (fun t => Subgroup.closure (t : Set G)) ?_ ?_
    (fun t => b _ (.inl (h t)))
  · intro a d
    exact ⟨a ∪ d, Subgroup.closure_mono (by simp), Subgroup.closure_mono (by simp)⟩
  · apply top_unique
    intro x _
    exact (le_iSup (fun t : Finset G => Subgroup.closure (t : Set G)) {x})
      (Subgroup.subset_closure (by simp))

lemma imageLF (f : G →* H) (hf : Function.Surjective f) (h : IsLocallyFinite G) :
    IsLocallyFinite H := by
  classical
  intro s
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have he : (s : Set H) = f '' (↑(s.image g) : Set G) := by
    rw [Finset.coe_image, Set.image_image, funext hg]
    simp
  rw [he, ← MonoidHom.map_closure]
  have := h (s.image g)
  let K := Subgroup.closure (↑(s.image g) : Set G)
  exact Finite.of_surjective (fun x : K => (⟨f x, x, x.property, rfl⟩ : K.map f)) (by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)

lemma projFinite (f : G →* H) (s : Finset G) (h : IsLocallyFinite H) :
    Finite ((Subgroup.closure (s : Set G)).map f) := by
  classical
  rw [MonoidHom.map_closure, ← Finset.coe_image]
  exact h _

lemma subLF (K : Subgroup G) (h : IsLocallyFinite G) : IsLocallyFinite K := by
  intro s
  have := projFinite K.subtype s h
  exact Finite.of_injective (fun x => (⟨K.subtype x.val, x.val, x.property, rfl⟩ :
    (Subgroup.closure (s : Set K)).map K.subtype))
    (fun _ _ he => Subtype.ext (K.subtype_injective (by have hh := congrArg Subtype.val he; exact hh)))

lemma prodLF (h : IsLocallyFinite G) [Finite H] : IsLocallyFinite (G × H) := by
  intro s
  let K := Subgroup.closure (s : Set (G × H))
  let f := MonoidHom.fst G H
  have := projFinite f s h
  exact Finite.of_injective (fun x : K => ((⟨x.val.1, x.val, x.property, rfl⟩ : K.map f), x.val.2))
    (fun _ _ he => Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) he) (by have hh := congrArg Prod.snd he; exact hh)))

lemma unitsLF : IsLocallyFinite (ℕ → ℤˣ) := by
  intro s
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨2, by decide, Subtype.ext ?_⟩
  change x.val ^ 2 = 1
  funext n
  rw [Pi.pow_apply, Pi.one_apply]
  rcases Int.units_eq_one_or (x.val n) with h | h <;> simp [h]

lemma center3 : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
  apply bot_unique
  intro z hz
  apply Subgroup.mem_bot.mpr
  apply Equiv.ext
  intro x
  have aux : ∀ x y : Fin 3, (∀ a b, Equiv.swap a b x = x → Equiv.swap a b y = y) → y = x := by
    decide
  apply aux x (z x)
  intro a b hab
  have he := DFunLike.congr_fun (Subgroup.mem_center_iff.mp hz (Equiv.swap a b)) x
  change Equiv.swap a b (z x) = z (Equiv.swap a b x) at he
  rwa [hab] at he

lemma sol3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have : IsCyclic (alternatingGroup (Fin 3)) :=
    alternatingGroup.isCyclic_of_card_le_three (by simp)
  let := IsCyclic.commGroup (α := alternatingGroup (Fin 3))
  apply Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype Equiv.Perm.sign
  rw [Subgroup.range_subtype]
  exact le_rfl

lemma notBase [Infinite G] (a b : H) (h : a * b ≠ b * a) : ¬ BaseFA (G × H) := by
  rintro (hf | hc)
  · exact not_finite (G × H)
  · exact h (congrArg Prod.snd (hc (1,a) (1,b)))

lemma notBase3 [Infinite G] : ¬ BaseFA (G × Equiv.Perm (Fin 3)) := by
  apply notBase (Equiv.swap 0 1) (Equiv.swap 1 2)
  intro he
  have hh := DFunLike.congr_fun he 0
  exact absurd hh (by decide)

lemma infiniteUnits : Infinite (ℕ → ℤˣ) := by
  apply Infinite.of_injective (fun n : ℕ => fun k : ℕ => if k = n then (1 : ℤˣ) else -1)
  intro a b h
  by_contra hn
  have he := congrFun h a
  simp [hn] at he

lemma baseImage (f : G →* H) (hf : Function.Surjective f) (h : BaseFA G) : BaseFA H := by
  rcases h with h | h
  · exact .inl (Finite.of_surjective f hf)
  right
  intro a b
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  rw [← map_mul, ← map_mul, h]

end OMA.Aux_mo_248145

open OMA.Aux_mo_248145

theorem OMA.solution : type_of% @OMA.S_mo_248145.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro B
    refine ⟨fun _ _ h => liftBase h, ?_, ?_, ?_, ?_⟩
    · intro G _
      exact ⟨fun h C b i s q e u => h C (fun K _ a => a C b i s q e u) i s q e u,
        fun h => liftBase h⟩
    · intro G H _ _ f h C b i s q e u
      exact i G H f (h C b i s q e u)
    · intro G _ K h C b i s q e u
      exact s G K (h C b i s q e u)
    · intro G _ N _ h C b i s q e u
      exact q G N (h C b i s q e u)
  · intro A B hab G _ h C b i s q e u
    exact h C (fun K _ a => b K (hab K a)) i s q e u
  · refine ⟨fun f => baseImage f.toMonoidHom f.surjective, ?_,
      fun N _ => baseImage (QuotientGroup.mk' N) QuotientGroup.mk_surjective⟩
    intro G _ K h
    rcases h with h | h
    · exact .inl inferInstance
    exact .inr fun a b => Subtype.ext (h a b)
  · refine ⟨?_, ?_, ?_⟩
    · intro G H _ _ f h
      exact Group.nilpotent_of_mulEquiv f
    · intro G _ K h
      infer_instance
    · intro G _ N _ h
      infer_instance
  · refine ⟨?_, ?_, ?_⟩
    · intro G H _ _ f h
      exact Group.isSolvable_of_surjective (f := f.toMonoidHom) f.surjective
    · intro G _ K h
      infer_instance
    · intro G _ N _ h
      infer_instance
  · exact ⟨fun f => imageLF f.toMonoidHom f.surjective, subLF,
      fun N _ => imageLF (QuotientGroup.mk' N) QuotientGroup.mk_surjective⟩
  · have : Group.IsNilpotent (DihedralGroup 4) :=
      (IsPGroup.of_card (p := 2) (n := 3) (by rw [DihedralGroup.nat_card]; decide)).isNilpotent
    exact ⟨inferInstance, notBase (DihedralGroup.r 1) (DihedralGroup.sr 0) (by decide)⟩
  · have := sol3
    refine ⟨inferInstance, ?_, notBase3⟩
    intro h
    have := Group.nilpotent_of_surjective
      (MonoidHom.snd (Multiplicative ℤ) (Equiv.Perm (Fin 3))) (fun x => ⟨(1,x), rfl⟩)
    exact Group.IsNilpotent.center_ne_bot _ center3
  · have := infiniteUnits
    exact ⟨prodLF unitsLF, notBase3⟩
  · exact ⟨fun _ => inferInstance, Equiv.Perm.not_isSolvable_fin_5⟩
  · intro G _
    exact ⟨solv, loc⟩
  · intro G _
    exact ⟨enlarge (fun K _ => Group.IsNilpotent K) (fun _ _ _ => solv inferInstance),
      enlarge (fun K _ => Group.IsSolvable K) (fun _ _ => solv),
      enlarge IsLocallyFinite (fun _ _ => loc)⟩
