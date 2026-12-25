import OMAStatements.S_mo_244026
open Set Function Cardinal Order OMA.S_mo_244026
open scoped Classical Cardinal ZFSet
noncomputable section
namespace OMA_Helpers
variable {κ : Cardinal.{0}} {D : Z}

lemma size : #(Index κ) = κ := by simp [Index]

lemma small (h : ℵ₀ ≤ κ) (i : Index κ) : #(Iic i) < κ := by
  refine (mk_Iic_lt i ?_ (size.symm ▸ h : ℵ₀ ≤ #(Index κ))).trans_eq size
  rw [size]
  exact (Ordinal.type_toType _).symm

lemma bound (h : κ.IsRegular) {s : Set (Index κ)} (hs : #s < κ) :
    ∃ i : Index κ, ∀ j ∈ s, j ≤ i := by
  by_contra! hn
  have hc : IsCofinal s := fun i => by
    obtain ⟨j,hj,hij⟩ := hn i
    exact ⟨j,hj,hij.le⟩
  have := Order.cof_le hc
  change Order.cof κ.ord.ToType ≤ #s at this
  rw [Ordinal.cof_toType, h.cof_ord] at this
  exact hs.not_ge this

lemma plt (i : Index κ) : pos i < κ.ord := (Ordinal.ToType.mk.symm i).2

lemma pm : StrictMono (@pos κ) :=
  fun _ _ h => Ordinal.ToType.mk.symm.strictMono h

open ZFSet in
lemma stage {x : Z} {o : O} : x ∈ level D o ↔
    (∃ y ∈ D, x = pair atomTag y) ∨ ∃ a < o, ∃ S : Z, S ⊆ level D a ∧ x = pair setTag S := by
  rw [level]
  simp only [ZFSet.mem_union, ZFSet.mem_prod, ZFSet.mem_singleton, exists_eq_left,
    ZFSet.mem_iUnion, ZFSet.mem_powerset, Subtype.exists, mem_Iio]
  constructor <;> rintro (e | ⟨i,hi,t⟩)
  · exact .inl e
  · exact .inr ⟨i,hi,t⟩
  · exact .inl e
  · exact .inr ⟨i,hi,t⟩

lemma mono {a b : O} (h : a ≤ b) : level D a ⊆ level D b := by
  intro x hx
  rcases stage.mp hx with hx | ⟨i,hi,t⟩
  · exact stage.mpr (.inl hx)
  · exact stage.mpr (.inr ⟨i,hi.trans_le h,t⟩)

lemma grow (D : Z) : StrictMono (fun a => (level D a).card) := by
  intro a b hab
  refine (cantor (level D a).card).trans_le ?_
  rw [← ZFSet.card_powerset]
  let f : (ZFSet.powerset (level D a) : Z) → (level D b : Z) :=
    fun x => ⟨ZFSet.pair setTag x.val, stage.mpr (.inr
      ⟨a, hab, x.val, ZFSet.mem_powerset.mp x.property, rfl⟩)⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (ZFSet.pair_injective (congrArg Subtype.val e)).2
  exact mk_le_of_injective ((equivShrink _).injective.comp (hf.comp (equivShrink _).symm.injective))

lemma cover (h : κ.IsRegular) (x : Shrink (level D κ.ord)) :
    ∃ i : Index κ, ((equivShrink (level D κ.ord)).symm x).val ∈ level D (pos i) := by
  rcases stage.mp ((equivShrink (level D κ.ord)).symm x).property with e | ⟨a,ha,t⟩
  · exact ⟨Ordinal.ToType.mk ⟨0,h.ord_pos⟩,stage.mpr (.inl e)⟩
  · refine ⟨Ordinal.ToType.mk ⟨succ a,(isSuccLimit_ord h.1).succ_lt ha⟩,
      stage.mpr (.inr ⟨a,?_,t⟩)⟩
    simp [pos]

lemma lower (D : Z) (κ : Cardinal.{0}) : κ ≤ (level D κ.ord).card := by
  let f : Index κ → (level D κ.ord : Z) := fun i =>
    ⟨ZFSet.pair setTag (level D (pos i)),stage.mpr (.inr ⟨_,plt i,_,fun _ h => h,rfl⟩)⟩
  have hf : Injective f := fun i j e => pm.injective ((grow D).injective
    (congrArg ZFSet.card (ZFSet.pair_injective (congrArg Subtype.val e)).2))
  exact size.symm.trans_le (mk_le_of_injective ((equivShrink _).injective.comp hf))

lemma upper (h : κ.IsRegular) {c : Cardinal.{0}} (hc : κ ≤ c)
    (ht : ∀ i : Index κ, (level D (pos i)).card ≤ c) : (level D κ.ord).card ≤ c := by
  choose r hr using cover (D := D) h
  let f (x : Shrink (level D κ.ord)) : Σ i : Index κ, Shrink.{0} (level D (pos i)) :=
    ⟨r x,equivShrink _ ⟨_,hr x⟩⟩
  have hf : Injective f := by
    intro x y e
    have := congrArg (fun z : Σ i : Index κ, Shrink.{0} (level D (pos i)) =>
      ((equivShrink (level D (pos z.1))).symm z.2).val) e
    simpa [f] using this
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ?_
  rw [size]
  exact (mul_le_mul' hc (ciSup_le' ht)).trans_eq (mul_eq_self (h.1.trans hc))

lemma part (h : κ.IsRegular) : partitionSentence κ D ↔ D.card < κ := by
  constructor
  · intro hp
    by_contra! hd
    obtain ⟨e⟩ := (le_def _ _).mp (size.trans_le hd : #(Index κ) ≤ #(Shrink.{0} D))
    choose r hr using cover (D := D) h
    obtain ⟨_,g,hg,he⟩ := hp (e ∘ r)
    let x := equivShrink (level D κ.ord) (⟨ZFSet.pair setTag (level D 0),
      stage.mpr (.inr ⟨0,h.ord_pos,_,fun _ h => h,rfl⟩)⟩ : (level D κ.ord : Z))
    let i := r (g x)
    have hi (z) : r (g z) = i := e.injective ((he z).trans (he x).symm)
    have hm (z) := hr (g z)
    simp_rw [hi] at hm
    let u : Shrink (level D κ.ord) → (level D (pos i) : Z) := fun z => ⟨_,hm z⟩
    have hu : Injective u := fun _ _ H => hg ((equivShrink _).symm.injective
      (Subtype.ext (congrArg (fun z : (level D (pos i) : Z) => z.val) H)))
    exact (grow D (plt i)).not_ge (mk_le_of_injective ((equivShrink _).injective.comp hu))
  · intro hd f
    suffices ∃ d, (level D κ.ord).card ≤ #(f ⁻¹' {d}) by
      obtain ⟨d,hd'⟩ := this
      obtain ⟨g⟩ := (le_def _ _).mp hd'
      exact ⟨d,Subtype.val ∘ g,Subtype.val_injective.comp g.injective,fun z => (g z).2⟩
    rcases (lower D κ).eq_or_lt with he | hl
    · rw [← he]
      exact infinite_pigeonhole_card f κ he.le h.1 (by rw [h.cof_ord]; exact hd)
    by_contra! hn
    have H (d : Shrink D) : ∃ i : Index κ,
        #(f ⁻¹' {d}) < max κ (level D (pos i)).card := by
      by_contra! hu
      let i : Index κ := Ordinal.ToType.mk ⟨0,h.ord_pos⟩
      exact (hn d).not_ge (upper h (le_max_left _ _ |>.trans (hu i))
        fun j => (le_max_right _ _).trans (hu j))
    choose r hr using H
    obtain ⟨i,hi⟩ := bound (s := range r) h (mk_range_le.trans_lt hd)
    let c := max κ (level D (pos i)).card
    have hc : κ ≤ c := le_max_left _ _
    have ht : c < (level D κ.ord).card := max_lt hl (grow D (plt i))
    obtain ⟨d,hf⟩ := infinite_pigeonhole_card f (succ c) (succ_le_of_lt ht)
      (h.1.trans (hc.trans (le_succ _))) (by
        rw [(isRegular_succ (h.1.trans hc)).cof_ord]
        exact hd.trans_le (hc.trans (le_succ _)))
    exact (hr d).not_ge ((max_le_max le_rfl ((grow D).monotone
      (pm.monotone (hi _ ⟨d,rfl⟩)))).trans ((le_succ c).trans hf))

lemma ne : ({∅} : Z) ≠ ∅ := by
  intro h
  have := congrArg ZFSet.card h
  simp [ZFSet.card_singleton,ZFSet.card_empty] at this

lemma typed (h : κ.IsRegular) {α : O} (ha : κ.ord < α) : Fails (Theory.typed ha) := by
  constructor
  · intro s hs
    obtain ⟨i,hi⟩ := bound h hs
    refine ⟨{∅},ne, ZFSet.pair setTag (level {∅} (pos i)),
      stage.mpr (.inr ⟨_,plt i,_,fun _ h => h,rfl⟩), ?_⟩
    exact fun j hj x hx => ⟨_,rfl,mono (pm.monotone (hi j hj)) hx⟩
  · rintro ⟨D,hD,p,hp,H⟩
    rcases stage.mp hp with ⟨y,hy,rfl⟩ | ⟨a,ha,S,hS,rfl⟩
    · obtain ⟨_,e,_⟩ := H (Ordinal.ToType.mk ⟨0,h.ord_pos⟩) trivial
        (ZFSet.pair atomTag y) (stage.mpr (.inl ⟨_,hy,rfl⟩))
      have := (ZFSet.pair_injective e).1
      exact ne this.symm
    · apply (grow D (lt_succ a)).not_ge
      apply ZFSet.card_mono
      intro x hx
      obtain ⟨t,e,ht⟩ := H (Ordinal.ToType.mk ⟨succ a,(isSuccLimit_ord h.1).succ_lt ha⟩)
        trivial x (by simpa [pos] using hx)
      exact hS ((ZFSet.pair_injective e).2.symm ▸ ht)

lemma ordinary (h : κ.IsRegular) {α : O} (ha : succ κ.ord < α) :
    Fails (Theory.ordinary ha) := by
  constructor
  · intro s hs
    obtain ⟨i,hi⟩ := bound h hs
    let D := (#(Iic i)).ord.toZFSet
    have hc : #(Iic i) = D.card := by simp [D,Ordinal.card_toZFSet]
    obtain ⟨e⟩ := (le_def _ _).mp hc.le
    let c (j : Index κ) := e (if hj : j ≤ i then ⟨j,hj⟩ else ⟨i,mem_Iic.mpr le_rfl⟩)
    refine ⟨D,c,?_,fun j hj => ⟨?_,(part h).mpr (hc.symm.trans_lt (small h.1 i))⟩⟩
    · intro he
      obtain ⟨x,hx⟩ := (equivShrink D).symm (c i)
      rw [he] at hx
      exact ZFSet.notMem_empty _ hx
    · intro x hx y hy he
      have hh := e.injective he
      simp [show x ≤ i from le_trans hx (hi j hj),show y ≤ i from le_trans hy (hi j hj)] at hh
      exact congrArg Subtype.val hh
  · rintro ⟨D,c,_,H⟩
    have hi : Injective c := fun x y e =>
      (H (max x y) trivial).1 (mem_Iic.mpr (le_max_left x y)) (mem_Iic.mpr (le_max_right x y)) e
    exact ((part h).mp (H (Ordinal.ToType.mk ⟨0,h.ord_pos⟩) trivial).2).not_ge
      (size.symm.trans_le (mk_le_of_injective hi))

lemma singular (h : κ.IsSingular) : SingFails κ := by
  obtain ⟨t,ht,he⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at he
  refine ⟨t,he.trans_lt (lt_of_le_of_ne (Ordinal.cof_ord_le κ) h.2),fun i _ => small h.1 i,?_,?_⟩
  · intro s hs
    obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
      by_contra! hn
      exact hs.not_ge (size.symm.trans_le (mk_le_of_injective
        (f := fun i : Index κ => (⟨i,hn i⟩ : s)) (fun _ _ e => congrArg Subtype.val e)))
    obtain ⟨i,hi,hji⟩ := ht j
    exact ⟨Index κ,j,id,⟨i,hi,j,hji,rfl⟩,fun k hk e => hj (e.symm ▸ hk)⟩
  · rintro ⟨X,c,d,⟨i,_,j,_,e⟩,hn⟩
    exact hn j trivial e

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_244026.main := by
  exact fun κ => ⟨fun h => ⟨fun _ => typed h,fun _ => ordinary h,fun _ => part h⟩,singular⟩
