import OMAStatements.S_mo_268459
import Mathlib

open OMA.S_mo_268459

namespace OMA.Mo268459

variable {R : Type} [Ring R]
variable {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

private noncomputable def quotientBy (f : X →ₗ[R] Y) (hf : Function.Surjective f)
    (A : Submodule R X) (hA : A = LinearMap.ker f) : (X ⧸ A) ≃ₗ[R] Y :=
  (Submodule.quotEquivOfEq A _ hA).trans (f.quotKerEquivOfSurjective hf)

private noncomputable def quotientOver (f : X →ₗ[R] Y) (hf : Function.Surjective f)
    (B : Submodule R Y) : (X ⧸ B.comap f) ≃ₗ[R] Y ⧸ B :=
  quotientBy (B.mkQ.comp f) (B.mkQ_surjective.comp hf) _ (by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ])

private def restrictPreimage (f : X →ₗ[R] Y) (B : Submodule R Y) :
    B.comap f →ₗ[R] B :=
  (f.comp (B.comap f).subtype).codRestrict B fun x => x.property

private theorem restrictSurjective (f : X →ₗ[R] Y) (hf : Function.Surjective f)
    (B : Submodule R Y) : Function.Surjective (restrictPreimage f B) := by
  intro y
  obtain ⟨x, hx⟩ := hf (y : Y)
  exact ⟨⟨x, show f x ∈ B by rw [hx]; exact y.property⟩, Subtype.ext hx⟩

private noncomputable def quotientWithin (f : X →ₗ[R] Y) (hf : Function.Surjective f)
    (B : Submodule R Y) (P : Submodule R X) (hP : B.comap f = P)
    (A : Submodule R P) (hA : A = (LinearMap.ker f).comap P.subtype) :
    (P ⧸ A) ≃ₗ[R] B := by
  subst P
  refine quotientBy (restrictPreimage f B) (restrictSurjective f hf B) A ?_
  rw [hA]
  ext x
  exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩

variable {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

private theorem transport (L : List ι) (e : X ≃ₗ[R] Y)
    (h : HasStdFilt R M L Y) : HasStdFilt R M L X := by
  induction L generalizing X Y with
  | nil => exact ⟨fun x y => e.injective (h.elim _ _)⟩
  | cons a L ih =>
    obtain ⟨B, ⟨b⟩, hB⟩ := h
    let f := restrictPreimage e.toLinearMap B
    have hf : Function.Injective f := fun x y hxy =>
      Subtype.ext (e.injective (congrArg Subtype.val hxy))
    exact ⟨B.comap e.toLinearMap,
      ⟨(LinearEquiv.ofBijective f ⟨hf, restrictSurjective _ e.surjective B⟩).trans b⟩,
      ih (quotientOver e.toLinearMap e.surjective B) hB⟩

private theorem swap {a b : ι} {L : List ι}
    (hs : ∀ (E : Type) [AddCommGroup E] [Module R E] (A : Submodule R E),
      Nonempty (A ≃ₗ[R] M a) → Nonempty ((E ⧸ A) ≃ₗ[R] M b) →
      ∃ (B : Submodule R E), Nonempty (B ≃ₗ[R] M b) ∧ Nonempty ((E ⧸ B) ≃ₗ[R] M a))
    (h : HasStdFilt R M (a :: b :: L) X) : HasStdFilt R M (b :: a :: L) X := by
  obtain ⟨A, ⟨ea⟩, B, ⟨eb⟩, hL⟩ := h
  let P := B.comap A.mkQ
  let A' := A.comap P.subtype
  have ha : A ≤ P := Submodule.le_comap_mkQ _ _
  obtain ⟨C, ⟨ec⟩, ⟨ed⟩⟩ := hs P A'
    ⟨(Submodule.comapSubtypeEquivOfLe ha).trans ea⟩
    ⟨(quotientWithin A.mkQ A.mkQ_surjective B P rfl A' (by simp [A'])).trans eb⟩
  let D := C.map P.subtype
  let Q := P.map D.mkQ
  have hD : D ≤ P := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hQ : Q.comap D.mkQ = P := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hD]
  refine ⟨D, ⟨(Submodule.equivMapOfInjective P.subtype Subtype.val_injective C).symm.trans ec⟩,
    Q, ⟨(quotientWithin D.mkQ D.mkQ_surjective Q P hQ C ?_).symm.trans ed⟩,
    transport L (((quotientOver D.mkQ D.mkQ_surjective Q).symm.trans
      (Submodule.quotEquivOfEq _ _ hQ)).trans
        (quotientOver A.mkQ A.mkQ_surjective B)) hL⟩
  rw [Submodule.ker_mkQ]
  exact (Submodule.comap_map_eq_of_injective Subtype.val_injective C).symm

variable {le : ι → ι → Prop}

private theorem maximalFirst
    (ht : ∀ x y z, le x y → le y z → le x z)
    (ha : ∀ x y, le x y → le y x → x = y)
    (hs : ∀ (lam nu : ι), ¬ (le lam nu ∧ lam ≠ nu) →
      ∀ (E : Type) [AddCommGroup E] [Module R E] (A : Submodule R E),
        Nonempty (A ≃ₗ[R] M nu) → Nonempty ((E ⧸ A) ≃ₗ[R] M lam) →
        ∃ (B : Submodule R E), Nonempty (B ≃ₗ[R] M lam) ∧ Nonempty ((E ⧸ B) ≃ₗ[R] M nu))
    (L : List ι) (hn : L ≠ []) (h : HasStdFilt R M L X) :
    ∃ a ∈ L, (∀ b ∈ L, ¬ (le a b ∧ a ≠ b)) ∧
      ∃ rest, rest.length + 1 = L.length ∧ HasStdFilt R M (a :: rest) X := by
  induction L generalizing X with
  | nil => exact (hn rfl).elim
  | cons a L ih =>
    by_cases hnil : L = []
    · subst L
      exact ⟨a, by simp, by simp, [], rfl, h⟩
    obtain ⟨A, eA, hA⟩ := h
    obtain ⟨b, hb, hmax, T, hlen, hT⟩ := ih hnil hA
    by_cases hab : le b a ∧ b ≠ a
    · refine ⟨a, by simp, ?_, L, rfl, ⟨A, eA, hA⟩⟩
      intro c hc hac
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hac.2 rfl
      · apply hmax c hc
        refine ⟨ht b a c hab.1 hac.1, ?_⟩
        intro he
        subst c
        exact hab.2 (ha b a hab.1 hac.1)
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_, a :: T, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hab
        · exact hmax c hc
      · simpa only [List.length_cons] using congrArg (fun n : ℕ => n + 1) hlen
      · exact swap (hs b a hab) ⟨A, eA, hT⟩

private theorem complement (N : Submodule R X) (f : X →ₗ[R] Y)
    (hi : Function.Injective (f.comp N.subtype))
    (hs : Function.Surjective (f.comp N.subtype)) :
    Nonempty (LinearMap.ker f ≃ₗ[R] X ⧸ N) := by
  let q := N.mkQ.comp (LinearMap.ker f).subtype
  refine ⟨LinearEquiv.ofBijective q ⟨?_, ?_⟩⟩
  · intro x y hxy
    have hq : N.mkQ ((x : X) - (y : X)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    have hN : (x : X) - (y : X) ∈ N := by
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    have he : f ((x : X) - (y : X)) = 0 := by simp
    have hz : (⟨(x : X) - (y : X), hN⟩ : N) = 0 := hi (by
      change f ((x : X) - (y : X)) = f 0
      rw [he, map_zero])
    exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hz))
  · intro t
    obtain ⟨v, rfl⟩ := N.mkQ_surjective t
    obtain ⟨n, hn⟩ := hs (f v)
    have hk : v - (n : X) ∈ LinearMap.ker f := by
      change f (v - (n : X)) = 0
      rw [map_sub, show f (n : X) = f v from hn, sub_self]
    refine ⟨⟨_, hk⟩, ?_⟩
    change N.mkQ (v - (n : X)) = N.mkQ v
    rw [map_sub, show N.mkQ (n : X) = 0 by simp, sub_zero]

private theorem dichotomy
    (ht : ∀ x y z, le x y → le y z → le x z)
    (ha : ∀ x y, le x y → le y x → x = y)
    (hh : ∀ a b (f : M a →ₗ[R] M b), f ≠ 0 → le a b)
    (he : ∀ b (f : M b →ₗ[R] M b), f ≠ 0 → Function.Bijective f)
    (hw : ∀ (L : List ι) (V : Type) [AddCommGroup V] [Module R V]
      (b : ι) (f : V →ₗ[R] M b), HasStdFilt R M L V →
        Function.Surjective f → ∃ c ∈ L, le b c)
    {L : List ι} {a b : ι} (N : Submodule R X) (f : X →ₗ[R] M b)
    (h : HasStdFilt R M L X) (hf : Function.Surjective f)
    (hm : ∀ c ∈ L, ¬ (le a c ∧ a ≠ c)) (e : N ≃ₗ[R] M a)
    (hn : ¬ N ≤ LinearMap.ker f) :
    a = b ∧ Nonempty (LinearMap.ker f ≃ₗ[R] X ⧸ N) := by
  let g := (f.comp N.subtype).comp e.symm.toLinearMap
  have hg : g ≠ 0 := by
    intro hz
    apply hn
    intro x hx
    have hval := LinearMap.congr_fun hz (e ⟨x, hx⟩)
    simpa [g] using hval
  have hab := hh a b g hg
  obtain ⟨c, hc, hbc⟩ := hw L X b f h hf
  have hac : a = c := by
    by_contra hne
    exact hm c hc ⟨ht a b c hab hbc, hne⟩
  have hab' : a = b := ha a b hab (hac ▸ hbc)
  subst b
  have hg' := he a g hg
  refine ⟨rfl, complement N f ?_ (fun y => ?_)⟩
  · intro x y hxy
    apply e.injective
    apply hg'.1
    simpa [g] using hxy
  · obtain ⟨x, hx⟩ := hg'.2 y
    exact ⟨e.symm x, hx⟩

end OMA.Mo268459

open OMA.Mo268459

theorem OMA.solution : type_of% @OMA.S_mo_268459.main := by
  constructor
  · intro R _ ι le M _ _ ht ha hnt hh he hs hw
    have hm (L : List ι) (V : Type) [AddCommGroup V] [Module R V]
        (hn : L ≠ []) (h : HasStdFilt R M L V) :=
      maximalFirst ht ha hs L hn h
    refine ⟨hm, ?_, ?_⟩
    · have step : ∀ (n : ℕ) (L : List ι) (V : Type) [AddCommGroup V] [Module R V]
          (b : ι) (f : V →ₗ[R] M b), L.length = n →
          HasStdFilt R M L V → Function.Surjective f →
          ∃ T : List ι, T.length + 1 = L.length ∧ HasStdFilt R M T (LinearMap.ker f) := by
        intro n
        induction n with
        | zero =>
          intro L V _ _ b f hlen h hf
          have hnil : L = [] := List.length_eq_zero_iff.mp hlen
          subst L
          obtain ⟨c, hc, _⟩ := hw [] V b f h hf
          exact (List.not_mem_nil hc).elim
        | succ n ih =>
          intro L V _ _ b f hlen h hf
          have hnil : L ≠ [] := by
            rintro rfl
            simp at hlen
          obtain ⟨a, _, hmax, T, hT, hfil⟩ := hm L V hnil h
          obtain ⟨N, ⟨e⟩, hN⟩ := hfil
          by_cases hle : N ≤ LinearMap.ker f
          · let g := N.liftQ f hle
            have hg : Function.Surjective g := by
              intro y
              obtain ⟨v, hv⟩ := hf y
              exact ⟨N.mkQ v, hv⟩
            have hTn : T.length = n := by omega
            obtain ⟨U, hU, hUf⟩ := ih T (V ⧸ N) b g hTn hN hg
            have hk : (LinearMap.ker g).comap N.mkQ = LinearMap.ker f := by
              rw [← LinearMap.ker_comp, Submodule.liftQ_mkQ]
            let A := N.comap (LinearMap.ker f).subtype
            refine ⟨a :: U, by simp only [List.length_cons]; omega, A,
              ⟨(Submodule.comapSubtypeEquivOfLe hle).trans e⟩, ?_⟩
            exact transport U (quotientWithin N.mkQ N.mkQ_surjective
              (LinearMap.ker g) (LinearMap.ker f) hk A (by simp [A])) hUf
          · obtain ⟨_, ⟨ek⟩⟩ := dichotomy ht ha hh he hw N f h hf hmax e hle
            exact ⟨T, hT, transport T ek hN⟩
      intro L V _ _ b f h hf
      exact step L.length L V b f rfl h hf
    · intro L V _ _ a b N f h hf _ hm' heq
      obtain ⟨e⟩ := heq
      have hd := dichotomy ht ha hh he hw N f h hf hm' e
      exact ⟨fun hne => by
        by_contra hn
        exact hne (hd hn).1, hd⟩
  · have hp (v : Fin 5 → ℤ) :
        v ∈ LinearMap.ker sl2Proj ↔ v 3 = 0 ∧ v 4 = 0 := by
      constructor
      · intro h
        change sl2Proj v = 0 at h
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
      refine ⟨fun i => if i = 3 then w 0 else if i = 4 then w 1 else 0, ?_⟩
      funext i
      fin_cases i <;> rfl
    · intro v
      constructor <;> (funext i; fin_cases i <;> rfl)
    · intro v hv
      rcases hv with ⟨_, h3, h4⟩
      exact (hp v).2 ⟨h3, h4⟩
    · intro v hv
      rcases hv with ⟨_, h3, _⟩
      exact ⟨⟨rfl, rfl, h3⟩, ⟨rfl, rfl, rfl⟩⟩
    · intro v hv
      exact ⟨(hp _).2 ⟨rfl, ((hp v).1 hv).1⟩, (hp _).2 ⟨rfl, rfl⟩⟩
    · rintro ⟨e, _, hb⟩
      let v : Fin 5 → ℤ := fun i => if i = 0 then 1 else 0
      let x : LinearMap.ker sl2Proj := ⟨v, (hp v).2 ⟨rfl, rfl⟩⟩
      obtain ⟨w, hw⟩ := sl2SubN.mkQ_surjective (e x)
      have hz := hb x
      rw [← hw] at hz
      have hzero : sl2SubN.mkQ (sl2OpB w) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨rfl, rfl, rfl⟩
      change e _ = sl2SubN.mkQ (sl2OpB w) at hz
      rw [hzero, ← e.map_zero] at hz
      have h := congrFun (congrArg Subtype.val (e.injective hz)) 1
      change (1 : ℤ) = 0 at h
      exact one_ne_zero h
