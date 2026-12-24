import OMAStatements.S_mo_268459
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FinCases

open OMA.S_mo_268459 Submodule LinearMap

namespace OMA.P_mo_268459

section

variable {R : Type} [Ring R] {ι : Type}
variable {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
variable {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem transport (L : List ι) (e : V ≃ₗ[R] W)
    (h : HasStdFilt R M L V) : HasStdFilt R M L W := by
  induction L generalizing V W with
  | nil =>
    letI : Subsingleton V := h
    exact e.symm.injective.subsingleton
  | cons a L ih =>
    obtain ⟨N, ⟨n⟩, hN⟩ := h
    exact ⟨N.map e.toLinearMap,
      ⟨(equivMapOfInjective e.toLinearMap e.injective N).symm.trans n⟩,
      ih (Submodule.Quotient.equiv _ _ e rfl) hN⟩

theorem layer (A E : Submodule R V) :
    Nonempty ((E ⧸ A.comap E.subtype) ≃ₗ[R] E.map A.mkQ) := by
  let f := A.mkQ.comp E.subtype
  have hk : ker f = A.comap E.subtype := by
    rw [show f = A.mkQ.comp E.subtype from rfl, ker_comp, ker_mkQ]
  have hr : range f = E.map A.mkQ := by
    rw [show f = A.mkQ.comp E.subtype from rfl, range_comp, range_subtype]
  exact ⟨(quotEquivOfEq _ _ hk.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr))⟩

theorem swap (a b : ι) (L : List ι)
    (split : ∀ (E : Type) [AddCommGroup E] [Module R E] (A : Submodule R E),
      Nonempty (A ≃ₗ[R] M a) → Nonempty ((E ⧸ A) ≃ₗ[R] M b) →
      ∃ B : Submodule R E, Nonempty (B ≃ₗ[R] M b) ∧ Nonempty ((E ⧸ B) ≃ₗ[R] M a))
    (h : HasStdFilt R M (a :: b :: L) V) : HasStdFilt R M (b :: a :: L) V := by
  obtain ⟨A, ⟨aE⟩, T, ⟨tE⟩, hT⟩ := h
  let E := T.comap A.mkQ
  have hAE : A ≤ E := le_comap_mkQ _ _
  have hET : E.map A.mkQ = T := map_comap_eq_of_surjective A.mkQ_surjective T
  obtain ⟨eA⟩ := layer A E
  obtain ⟨B, ⟨bE⟩, ⟨qE⟩⟩ := split E (A.comap E.subtype)
    ⟨(comapSubtypeEquivOfLe hAE).trans aE⟩
    ⟨eA.trans ((LinearEquiv.ofEq _ _ hET).trans tE)⟩
  let C := B.map E.subtype
  have hCE : C ≤ E := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hCB : C.comap E.subtype = B :=
    comap_map_eq_of_injective (show Function.Injective E.subtype from Subtype.val_injective) B
  obtain ⟨eC⟩ := layer C E
  refine ⟨C, ⟨(equivMapOfInjective E.subtype Subtype.val_injective B).symm.trans bE⟩,
    E.map C.mkQ, ⟨eC.symm.trans ((quotEquivOfEq _ _ hCB).trans qE)⟩, ?_⟩
  exact transport L (((quotEquivOfEq _ _ hET.symm).trans
    (quotientQuotientEquivQuotient A E hAE)).trans
    (quotientQuotientEquivQuotient C E hCE).symm) hT

theorem maximal (le : ι → ι → Prop)
    (tr : ∀ x y z, le x y → le y z → le x z)
    (anti : ∀ x y, le x y → le y x → x = y)
    (split : ∀ a b, ¬ (le b a ∧ b ≠ a) →
      ∀ (E : Type) [AddCommGroup E] [Module R E] (A : Submodule R E),
        Nonempty (A ≃ₗ[R] M a) → Nonempty ((E ⧸ A) ≃ₗ[R] M b) →
        ∃ B : Submodule R E, Nonempty (B ≃ₗ[R] M b) ∧ Nonempty ((E ⧸ B) ≃ₗ[R] M a))
    (L : List ι) (hne : L ≠ []) (h : HasStdFilt R M L V) :
    ∃ a ∈ L, (∀ b ∈ L, ¬ (le a b ∧ a ≠ b)) ∧
      ∃ T : List ι, T.length + 1 = L.length ∧ HasStdFilt R M (a :: T) V := by
  classical
  induction L generalizing V with
  | nil => exact (hne rfl).elim
  | cons a L ih =>
    by_cases hn : L = []
    · subst L
      exact ⟨a, by simp, by simp, [], rfl, h⟩
    obtain ⟨A, hA, hf⟩ := h
    obtain ⟨b, hb, hm, T, ht, hT⟩ := ih hn hf
    by_cases hab : le b a ∧ b ≠ a
    · refine ⟨a, by simp, ?_, L, rfl, ⟨A, hA, hf⟩⟩
      intro c hc hbc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hbc.2 rfl
      have e : b = c := by
        by_contra hn
        exact hm c hc ⟨tr b a c hab.1 hbc.1, hn⟩
      exact hab.2 (anti b a hab.1 (e ▸ hbc.1))
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_, a :: T, ?_,
        swap a b T (split a b hab) ⟨A, hA, hT⟩⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hab
        · exact hm c hc
      · simp only [List.length_cons]
        omega

theorem splitKernel {Y : Type} [AddCommGroup Y] [Module R Y]
    (N : Submodule R V) (f : V →ₗ[R] Y) (h : Function.Bijective (f.domRestrict N)) :
    Nonempty (ker f ≃ₗ[R] V ⧸ N) := by
  refine ⟨LinearEquiv.ofBijective (N.mkQ.domRestrict (ker f)) ⟨?_, ?_⟩⟩
  · apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro x hx
    have hN : (x : V) ∈ N := (Submodule.Quotient.mk_eq_zero N).1 hx
    have hz : (⟨(x : V), hN⟩ : N) = 0 := h.injective (by
      change f (x : V) = f 0
      rw [map_zero]
      exact x.property)
    exact Subtype.ext (congrArg (fun n : N => (n : V)) hz)
  · intro q
    obtain ⟨v, rfl⟩ := N.mkQ_surjective q
    obtain ⟨n, hn⟩ := h.surjective (f v)
    refine ⟨⟨v - n, ?_⟩, ?_⟩
    · change f (v - n) = 0
      rw [map_sub, show f (n : V) = f v from hn, sub_self]
    · change N.mkQ (v - n) = N.mkQ v
      rw [map_sub, show N.mkQ (n : V) = 0 from (Submodule.Quotient.mk_eq_zero N).2 n.property, sub_zero]

theorem restrictNonzero (N : Submodule R V) (f : V →ₗ[R] M b) (e : N ≃ₗ[R] M a)
    (hn : ¬ N ≤ ker f) : (f.domRestrict N).comp e.symm.toLinearMap ≠ 0 := by
  intro hz
  apply hn
  intro x hx
  have he := LinearMap.congr_fun hz (e ⟨x, hx⟩)
  simpa using he

end

end OMA.P_mo_268459

open OMA.P_mo_268459

theorem OMA.solution : type_of% @OMA.S_mo_268459.main := by
  classical
  constructor
  · intro R _ ι le M _ _ tr anti nt hom bij split surj
    have maxFilt := fun (L : List ι) (V : Type) [AddCommGroup V] [Module R V] =>
      maximal (M := M) (V := V) le tr anti (fun a b => split b a) L
    have same {V : Type} [AddCommGroup V] [Module R V] (L : List ι) (a b : ι)
        (N : Submodule R V) (f : V →ₗ[R] M b) (h : HasStdFilt R M L V)
        (hs : Function.Surjective f) (hm : ∀ c ∈ L, ¬ (le a c ∧ a ≠ c))
        (e : N ≃ₗ[R] M a) (hn : ¬ N ≤ ker f) : a = b := by
      have hab := hom a b _ (restrictNonzero N f e hn)
      obtain ⟨c, hc, hbc⟩ := surj L V b f h hs
      by_contra hne
      have he : a = c := by
        by_contra hne'
        exact hm c hc ⟨tr a b c hab hbc, hne'⟩
      exact hne (anti a b hab (he ▸ hbc))
    have kerIso {V : Type} [AddCommGroup V] [Module R V] (a : ι)
        (N : Submodule R V) (f : V →ₗ[R] M a) (e : N ≃ₗ[R] M a)
        (hn : ¬ N ≤ ker f) := splitKernel N f
      (by
        have hf := bij a _ (restrictNonzero N f e hn)
        simpa [Function.Bijective, Function.Injective, Function.Surjective] using
          (show Function.Bijective ((fun x : M a => f (e.symm x : V)) ∘ e) from
            hf.comp e.bijective))
    refine ⟨maxFilt, ?_, ?_⟩
    · suffices step : ∀ k (L : List ι) (V : Type) [AddCommGroup V] [Module R V]
          (b : ι) (f : V →ₗ[R] M b), L.length = k →
          HasStdFilt R M L V → Function.Surjective f →
          ∃ T : List ι, T.length + 1 = L.length ∧ HasStdFilt R M T (ker f) by
        intro L V _ _ b f hf hs
        exact step L.length L V b f rfl hf hs
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro L V _ _ b f hk hf hs
        have hn : L ≠ [] := by
          intro he
          subst L
          obtain ⟨c, hc, _⟩ := surj [] V b f hf hs
          simp at hc
        obtain ⟨a, _, hm, T, ht, A, ⟨e⟩, hT⟩ := maxFilt L V hn hf
        by_cases hA : A ≤ ker f
        · let g := A.liftQ f hA
          have hgs : Function.Surjective g := by
            intro y
            obtain ⟨v, rfl⟩ := hs y
            exact ⟨A.mkQ v, rfl⟩
          obtain ⟨U, hu, hU⟩ := ih T.length (by omega) T (V ⧸ A) b g rfl hT hgs
          obtain ⟨q⟩ := layer A (ker f)
          refine ⟨a :: U, by simp only [List.length_cons]; omega,
            A.comap (ker f).subtype, ⟨(comapSubtypeEquivOfLe hA).trans e⟩,
            transport U ((LinearEquiv.ofEq _ _ (ker_liftQ A f hA)).trans q.symm) hU⟩
        · have he := same L a b A f hf hs hm e hA
          subst b
          obtain ⟨q⟩ := kerIso a A f e hA
          exact ⟨T, ht, transport T q.symm hT⟩
    · intro L V _ _ a b N f hf hs _ hm he
      obtain ⟨e⟩ := he
      constructor
      · intro hne
        by_contra hn
        exact hne (same L a b N f hf hs hm e hn)
      · intro hn
        have he := same L a b N f hf hs hm e hn
        subst b
        exact ⟨rfl, kerIso a N f e hn⟩
  · have hB (v : Fin 5 → ℤ) : sl2OpB v ∈ sl2SubN := ⟨rfl, rfl, rfl⟩
    have hK (v : Fin 5 → ℤ) :
        v ∈ ker sl2Proj ↔ v 3 = 0 ∧ v 4 = 0 := by
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨h3, h4⟩
        change sl2Proj v = 0
        funext i
        fin_cases i
        · exact h3
        · exact h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      funext i
      fin_cases i <;> rfl
    · intro w
      refine ⟨fun i => if i = 3 then w 0 else w 1, ?_⟩
      funext i
      fin_cases i <;> rfl
    · intro v
      constructor <;> (funext i; fin_cases i <;> rfl)
    · intro v hv
      rcases hv with ⟨_, h3, h4⟩
      exact (hK v).2 ⟨h3, h4⟩
    · intro v hv
      rcases hv with ⟨_, h3, _⟩
      exact ⟨⟨rfl, rfl, h3⟩, hB v⟩
    · intro v hv
      exact ⟨(hK _).2 ⟨rfl, (hK v).1 hv |>.1⟩, (hK _).2 ⟨rfl, rfl⟩⟩
    · rintro ⟨e, _, hb⟩
      let x : ker sl2Proj := ⟨fun i => if i = 0 then 1 else 0, (hK _).2 ⟨rfl, rfl⟩⟩
      obtain ⟨v, hv⟩ := sl2SubN.mkQ_surjective (e x)
      have hh := hb x
      rw [← hv] at hh
      have hz : (⟨sl2OpB (x : Fin 5 → ℤ), (hK _).2 ⟨rfl, rfl⟩⟩ : ker sl2Proj) = 0 :=
        e.injective ((hh.trans ((Submodule.Quotient.mk_eq_zero sl2SubN).2 (hB v))).trans
          e.map_zero.symm)
      have hc := congrArg (fun y : ker sl2Proj => y.val 1) hz
      exact (by decide : (1 : ℤ) ≠ 0) hc
