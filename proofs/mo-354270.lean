import OMAStatements.S_mo_354270

open OMA.S_mo_354270 Finset
namespace Stacked
variable {m n : ℕ} {X : OMA.S_mo_354270.Complex m} {U F A B : Finset (Fin m)} {t : Fin m}

structure Good (X : OMA.S_mo_354270.Complex m) (U : Finset (Fin m)) (n : ℕ) : Prop where
  single : ∀ i ∈ U, X {i}
  sub : ∀ s, X s → s ⊆ U
  down : ∀ s u, s ⊆ u → X u → X s
  extend : ∀ s, X s → ∃ u, X u ∧ u.card = n + 1 ∧ s ⊆ u

def base (U A B : Finset (Fin m)) : OMA.S_mo_354270.Complex m :=
  fun s => s ⊆ U ∧ ¬ A ⊆ s ∧ ¬ B ⊆ s

def stack (X : OMA.S_mo_354270.Complex m) (F : Finset (Fin m)) (t : Fin m) :
    OMA.S_mo_354270.Complex m :=
  fun s => X (s.erase t) ∧ ¬ F ⊆ s ∧ (t ∈ s → s.erase t ⊆ F)

theorem missing {α : Type} [DecidableEq α] {s u : Finset α} (h : ¬ s ⊆ u) :
    ∃ i ∈ s, i ∉ u := by
  simpa only [subset_iff, not_forall, exists_prop] using h

theorem large {s u : Finset (Fin m)} (h : u.card < s.card) : ¬ s ⊆ u :=
  fun g => h.not_ge (card_le_card g)

theorem base_good (hu : U.card = n + 3) (ha : A ⊆ U) (hb : B ⊆ U)
    (hd : Disjoint A B) (ca : 2 ≤ A.card) (cb : 2 ≤ B.card) : Good (base U A B) U n := by
  refine ⟨fun i hi => ⟨singleton_subset_iff.mpr hi, large ?_, large ?_⟩,
    fun _ h => h.1, fun _ _ h g => ⟨h.trans g.1, fun f => g.2.1 (f.trans h),
      fun f => g.2.2 (f.trans h)⟩, ?_⟩
  · rw [card_singleton]; omega
  · rw [card_singleton]; omega
  intro s hs
  obtain ⟨a, ha', na⟩ := missing hs.2.1
  obtain ⟨b, hb', nb⟩ := missing hs.2.2
  have ne : b ≠ a := fun e => disjoint_left.mp hd ha' (e ▸ hb')
  refine ⟨(U.erase a).erase b, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (erase_subset _ _).trans (erase_subset _ _)
  · exact fun h => notMem_erase _ _ (erase_subset _ _ (h ha'))
  · exact fun h => notMem_erase _ _ (h hb')
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ne, hb hb'⟩), card_erase_of_mem (ha ha'), hu]
    omega
  · exact fun i hi => mem_erase.mpr ⟨by grind, mem_erase.mpr ⟨by grind, hs.1 hi⟩⟩

theorem Good.stack (g : Good X U n) (hn : 1 ≤ n) (ht : t ∉ U) (hf : X F)
    (cf : F.card = n + 1) : Good (Stacked.stack X F t) (insert t U) n := by
  have nt : t ∉ F := fun h => ht (g.sub _ hf h)
  have aux : ∀ s, X s → t ∉ s := fun _ h ht' => ht (g.sub _ h ht')
  have old : ∀ s, X s → ¬ F ⊆ s → Stacked.stack X F t s := by
    intro s h l
    have q := aux s h
    exact ⟨by rwa [erase_eq_of_notMem q], l, fun p => (q p).elim⟩
  have new : ∀ s, s.erase t ⊆ F → ¬ F ⊆ s →
      ∃ u, Stacked.stack X F t u ∧ u.card = n + 1 ∧ s ⊆ u := by
    intro s hs ns
    obtain ⟨i, hi, ni⟩ := missing ns
    have it : i ≠ t := by grind
    have q : t ∉ F.erase i := fun h => nt (erase_subset _ _ h)
    refine ⟨insert t (F.erase i), ?_, ?_, ?_⟩
    · unfold Stacked.stack
      rw [erase_insert q]
      exact ⟨g.down _ _ (erase_subset _ _) hf, fun p => by have := p hi; grind,
        fun _ => erase_subset _ _⟩
    · rw [card_insert_of_notMem q, card_erase_of_mem hi, cf]; omega
    · intro j hj
      by_cases jt : j = t
      · simp [jt]
      exact mem_insert_of_mem (mem_erase.mpr ⟨by grind, hs (mem_erase.mpr ⟨jt, hj⟩)⟩)
  constructor
  · intro i hi
    have l : ¬ F ⊆ {i} := large (by rw [card_singleton]; omega)
    rcases mem_insert.mp hi with rfl | h
    · exact ⟨by simpa using g.down ∅ F (empty_subset _) hf, l, by simp⟩
    · exact old _ (g.single i h) l
  · intro s hs i hi
    by_cases h : i = t
    · simp [h]
    exact mem_insert_of_mem (g.sub _ hs.1 (mem_erase.mpr ⟨h, hi⟩))
  · intro s u h k
    exact ⟨g.down _ _ (erase_subset_erase _ h) k.1, fun f => k.2.1 (f.trans h),
      fun p => (erase_subset_erase _ h).trans (k.2.2 (h p))⟩
  · intro s hs
    by_cases h : t ∈ s
    · exact new s (hs.2.2 h) hs.2.1
    obtain ⟨u, hu, cu, su⟩ := g.extend _ hs.1
    rw [erase_eq_of_notMem h] at su
    by_cases l : F ⊆ u
    · have eq := eq_of_subset_of_card_le l (by omega)
      exact new s ((erase_subset _ _).trans (eq.symm ▸ su : s ⊆ F)) hs.2.1
    exact ⟨u, old u hu l, cu, su⟩

theorem Good.pure (g : Good X univ n) (h : X F) : PureComplex X n := by
  obtain ⟨s, hs, cs, _⟩ := g.extend _ h
  exact ⟨g.down _ _ (empty_subset _) h, fun i => g.single i (mem_univ _), g.down,
    ⟨s, hs, cs⟩, g.extend⟩
end Stacked


open OMA.S_mo_354270 Finset
namespace Stacked
noncomputable section
variable {m n : ℕ} {X : OMA.S_mo_354270.Complex m}

def supp (x : Fin m → ℝ) := univ.filter fun i => x i ≠ 0

theorem mem_supp {x : Fin m → ℝ} {i : Fin m} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

def cone (X : OMA.S_mo_354270.Complex m) (x : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ X (supp x)

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

def Fan (X : OMA.S_mo_354270.Complex m) (n : ℕ) : Prop :=
  ∃ f : Space n → Fin m → ℝ, Continuous f ∧ Function.Injective f ∧
    (∀ (c : ℝ), 0 ≤ c → ∀ u, f (c • u) = c • f u) ∧
    (∀ u, cone X (f u)) ∧ ∀ x, cone X x → ∃ u, f u = x

theorem Fan.sphere (h : Fan X n) : Nonempty (↥(realization X) ≃ₜ Sphere n) := by
  obtain ⟨f, cf, inj, hom, into, onto⟩ := h
  have f0 : f 0 = 0 := by simpa using hom 0 le_rfl 0
  let mass := fun u : Sphere n => ∑ i, f u.val i
  have norm1 (u : Sphere n) : ‖u.val‖ = 1 := by simp
  have pos (u : Sphere n) : 0 < mass u := by
    have ne : f u.val ≠ 0 := fun e => by
      have := inj (e.trans f0.symm)
      simpa [this] using norm1 u
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact sum_pos' (fun j _ => (into u.val).1 j)
      ⟨i, mem_univ _, lt_of_le_of_ne ((into u.val).1 i) (Ne.symm hi)⟩
  let g : Sphere n → ↥(realization X) := fun u =>
    ⟨(mass u)⁻¹ • f u.val, by
      have hp := pos u
      change (∀ i, 0 ≤ _ ) ∧ _ ∧ X (supp _)
      rw [← hom _ (by positivity)]
      refine ⟨(into _).1, ?_, (into _).2⟩
      rw [hom _ (by positivity)]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hp.ne'⟩
  have cg : Continuous g := by
    have cm : Continuous mass := by
      unfold mass
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (cf.comp continuous_subtype_val)
    exact ((cm.inv₀ fun u => (pos u).ne').smul (cf.comp continuous_subtype_val)).subtype_mk _
  have ig : Function.Injective g := by
    intro u v e
    have eq : (mass u)⁻¹ • f u.val = (mass v)⁻¹ • f v.val := congrArg Subtype.val e
    rw [← hom _ (inv_nonneg.mpr (pos u).le), ← hom _ (inv_nonneg.mpr (pos v).le)] at eq
    have p := inj eq
    have q := congrArg norm p
    simp only [norm_smul, norm1, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pos u)),
      abs_of_pos (inv_pos.mpr (pos v))] at q
    rw [q] at p
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (pos v).ne') p)
  have sg : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := onto x ⟨hx.1, hx.2.2⟩
    have sum : ∑ i, f u i = 1 := hx.2.1
    have hu : u ≠ 0 := fun e => by simp [e, f0] at sum
    have hp := norm_pos_iff.mpr hu
    let v : Sphere n := ⟨‖u‖⁻¹ • u, by
      simp [norm_smul, hp.ne']⟩
    have fv : f v.val = ‖u‖⁻¹ • f u := hom _ (by positivity) _
    have mv : mass v = ‖u‖⁻¹ := by
      unfold mass
      rw [fv]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum, mul_one]
    refine ⟨v, Subtype.ext ?_⟩
    change (mass v)⁻¹ • f v.val = f u
    rw [mv, fv, inv_smul_smul₀ (inv_ne_zero hp.ne')]
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨ig, sg⟩) cg).symm⟩

variable {F : Finset (Fin m)}

def low (hf : F.Nonempty) (x : Fin m → ℝ) := F.inf' hf x

theorem low_le (hf : F.Nonempty) (x : Fin m → ℝ) {i} (hi : i ∈ F) :
    low hf x ≤ x i := inf'_le _ hi

theorem low_eq (hf : F.Nonempty) (x : Fin m → ℝ) {c : ℝ}
    (h : ∀ i ∈ F, c ≤ x i) (e : ∃ i ∈ F, x i = c) : low hf x = c := by
  obtain ⟨i, hi, rfl⟩ := e
  exact le_antisymm (low_le hf x hi) (le_inf' hf x h)

theorem low_scale (hf : F.Nonempty) (x : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    low hf (c • x) = c * low hf x := by
  refine low_eq hf _ (fun i hi => mul_le_mul_of_nonneg_left (low_le hf x hi) hc) ?_
  obtain ⟨i, hi, e⟩ := exists_mem_eq_inf' hf x
  exact ⟨i, hi, congrArg (c * ·) e.symm⟩

theorem low_cont (hf : F.Nonempty) : Continuous (low hf) :=
  Continuous.finset_inf'_apply (f := fun i (x : Fin m → ℝ) => x i) hf
    (fun i _ => continuous_apply i)
end
end Stacked


open OMA.S_mo_354270 Finset
namespace Stacked
noncomputable section
variable {m n : ℕ} {U A B D : Finset (Fin m)} {a b : Fin m}

theorem base_fan (ha : a ∈ A) (hb : b ∈ B) (hd : Disjoint A B)
    (hu : U = A ∪ B) (dd : D = (U.erase a).erase b) (cd : D.card = n + 1) :
    Fan (base U A B) n := by
  let e : ↥D ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using cd)
  let raw := fun (u : Space n) (i : Fin m) => if h : i ∈ D then u (e ⟨i,h⟩) else 0
  have cr : Continuous (fun u => raw u) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ D
    · simp only [raw, dif_pos hi]; exact (EuclideanSpace.proj (𝕜 := ℝ) (e ⟨i, hi⟩)).continuous
    · simp only [raw, dif_neg hi]; exact continuous_const
  have hr (c : ℝ) (u : Space n) : raw (c • u) = c • raw u := by
    funext i
    by_cases hi : i ∈ D <;> simp [raw, hi]
  have na : a ∉ D := by simp [dd]
  have nb : b ∉ D := by simp [dd]
  have ab (i) (h : i ∈ B) : i ∉ A := fun q => disjoint_left.mp hd q h
  have da : A.Nonempty := ⟨_, ha⟩
  have db : B.Nonempty := ⟨_, hb⟩
  let f := fun (u : Space n) i =>
    if i ∈ A then raw u i - low da (raw u)
    else if i ∈ B then raw u i - low db (raw u) else 0
  have fa (u) (i) (hi : i ∈ A) : f u i = raw u i - low da (raw u) := if_pos hi
  have fb (u) (i) (hi : i ∈ B) : f u i = raw u i - low db (raw u) := by
    simp only [f, if_neg (ab i hi), if_pos hi]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    have ci := (continuous_apply i).comp cr
    by_cases hi : i ∈ A
    · simp only [f, if_pos hi]
      exact ci.sub ((low_cont da).comp cr)
    by_cases hj : i ∈ B
    · simp only [f, if_neg hi, if_pos hj]
      exact ci.sub ((low_cont db).comp cr)
    simp only [f, if_neg hi, if_neg hj]; exact continuous_const
  · intro u v eq
    have la : low da (raw u) = low da (raw v) := by
      have h := congrFun eq a
      simpa [fa _ _ ha, raw, na] using h
    have lb : low db (raw u) = low db (raw v) := by
      have h := congrFun eq b
      simpa [fb _ _ hb, raw, nb] using h
    ext j
    obtain ⟨⟨i, hi⟩, rfl⟩ := e.surjective j
    have iu : i ∈ U := erase_subset _ _ (erase_subset _ _ (dd ▸ hi : i ∈ (U.erase a).erase b))
    rw [hu, mem_union] at iu
    have h := congrFun eq i
    rcases iu with h' | h'
    · rw [fa _ _ h', fa _ _ h', la] at h
      simpa only [raw, dif_pos hi] using sub_left_inj.mp h
    · rw [fb _ _ h', fb _ _ h', lb] at h
      simpa only [raw, dif_pos hi] using sub_left_inj.mp h
  · intro c hc u
    funext i
    simp only [f, hr, low_scale _ _ c hc, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · intro u
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ A
      · rw [fa _ _ hi]; exact sub_nonneg.mpr (low_le _ _ hi)
      by_cases hj : i ∈ B
      · rw [fb _ _ hj]; exact sub_nonneg.mpr (low_le _ _ hj)
      simp [f, hi, hj]
    · intro i hi
      rw [hu, mem_union]
      by_contra! h
      exact mem_supp.mp hi (by simp [f, h])
    · obtain ⟨i, hi, eq⟩ := exists_mem_eq_inf' da (raw u)
      exact fun h => mem_supp.mp (h hi) (by rw [fa _ _ hi, show low da (raw u) = _ from eq, sub_self])
    · obtain ⟨i, hi, eq⟩ := exists_mem_eq_inf' db (raw u)
      exact fun h => mem_supp.mp (h hi) (by rw [fb _ _ hi, show low db (raw u) = _ from eq, sub_self])
  · intro x hx
    let w := fun i => if i ∈ A then x i - x a else x i - x b
    let u : Space n := WithLp.toLp 2 fun j => w (e.symm j).val
    have r (i) (hi : i ∈ U) : raw u i = w i := by
      by_cases h : i ∈ D
      · simp [raw, h, u]
      simp only [raw, dif_neg h]
      have alt : i = a ∨ i = b := by simp [dd, hi] at h; grind
      rcases alt with rfl | rfl
      · simp [w, ha]
      · simp [w, ab _ hb]
    have ra (i) (hi : i ∈ A) : raw u i = x i - x a := by
      rw [r _ (by rw [hu]; exact mem_union_left _ hi), show w i = _ from if_pos hi]
    have rb (i) (hi : i ∈ B) : raw u i = x i - x b := by
      rw [r _ (by rw [hu]; exact mem_union_right _ hi), show w i = _ from if_neg (ab _ hi)]
    have la : low da (raw u) = -x a := by
      obtain ⟨i, hi, h⟩ := missing hx.2.2.1
      have z : x i = 0 := by simpa [mem_supp] using h
      exact low_eq _ _ (fun j hj => by rw [ra _ hj]; linarith [hx.1 j])
        ⟨i, hi, by rw [ra _ hi, z, zero_sub]⟩
    have lb : low db (raw u) = -x b := by
      obtain ⟨i, hi, h⟩ := missing hx.2.2.2
      have z : x i = 0 := by simpa [mem_supp] using h
      exact low_eq _ _ (fun j hj => by rw [rb _ hj]; linarith [hx.1 j])
        ⟨i, hi, by rw [rb _ hi, z, zero_sub]⟩
    refine ⟨u, ?_⟩
    funext i
    by_cases hi : i ∈ A
    · rw [fa _ _ hi, ra _ hi, la]; ring
    by_cases hj : i ∈ B
    · rw [fb _ _ hj, rb _ hj, lb]; ring
    have z : x i = 0 := by
      by_contra h
      have := hx.2.1 (mem_supp.mpr h)
      simp [hu, hi, hj] at this
    simp [f, hi, hj, z]
end
end Stacked


open OMA.S_mo_354270 Finset
namespace Stacked
noncomputable section
variable {m n : ℕ} {U F : Finset (Fin m)} {t : Fin m} {X : OMA.S_mo_354270.Complex m}

def splitFacet (hf : F.Nonempty) (t : Fin m) (x : Fin m → ℝ) (i : Fin m) :=
  if i = t then low hf x else if i ∈ F then x i - low hf x else x i

def mergeFacet (F : Finset (Fin m)) (t : Fin m) (y : Fin m → ℝ) (i : Fin m) :=
  if i = t then 0 else if i ∈ F then y i + y t else y i

theorem Fan.stack (fan : Fan X n) (g : Good X U n) (ht : t ∉ U)
    (hf : X F) (cf : F.card = n + 1) : Fan (Stacked.stack X F t) n := by
  have ne : F.Nonempty := card_pos.mp (by omega)
  have nt : t ∉ F := fun h => ht (g.sub _ hf h)
  have zero (x) (h : cone X x) : x t = 0 := by
    by_contra p
    exact ht (g.sub _ h.2 (mem_supp.mpr p))
  have maxF (s) (h : X s) (l : F ⊆ s) : s ⊆ F := by
    obtain ⟨u, _, cu, su⟩ := g.extend s h
    have eq := eq_of_subset_of_card_le (l.trans su) (by omega)
    exact eq.symm ▸ su
  let p := splitFacet ne t
  let q := mergeFacet F t
  have qp (x) (h : cone X x) : q (p x) = x := by
    funext i
    by_cases it : i = t
    · simp [q, mergeFacet, it, zero _ h]
    by_cases hi : i ∈ F <;> simp [p, q, mergeFacet, splitFacet, it, hi]
  have forward (x) (h : cone X x) : cone (Stacked.stack X F t) (p x) := by
    have hl : 0 ≤ low ne x := le_inf' _ _ (fun i _ => h.1 i)
    have sub : (supp (p x)).erase t ⊆ supp x := by
      intro i hi
      obtain ⟨it, hi'⟩ := mem_erase.mp hi
      apply mem_supp.mpr
      intro z
      apply mem_supp.mp hi'
      by_cases fi : i ∈ F
      · have eq := le_antisymm ((low_le ne x fi).trans_eq z) hl
        simp [p, splitFacet, it, fi, eq, z]
      simp [p, splitFacet, it, fi, z]
    refine ⟨?_, g.down _ _ sub h.2, ?_, ?_⟩
    · intro i
      unfold p splitFacet
      split_ifs with it fi
      · exact hl
      · exact sub_nonneg.mpr (low_le _ _ fi)
      exact h.1 i
    · obtain ⟨i, hi, eq⟩ := exists_mem_eq_inf' ne x
      have it : i ≠ t := by grind
      intro l
      apply mem_supp.mp (l hi)
      simp [p, splitFacet, it, hi, low, eq]
    · intro l
      have nz : low ne x ≠ 0 := by simpa [p, splitFacet] using mem_supp.mp l
      exact sub.trans (maxF _ h.2 (fun i hi => mem_supp.mpr
        (lt_of_lt_of_le (lt_of_le_of_ne hl (Ne.symm nz)) (low_le ne x hi)).ne'))
  have back (y) (h : cone (Stacked.stack X F t) y) :
      cone X (q y) ∧ p (q y) = y := by
    have qf (i) (hi : i ∈ F) : q y i = y i + y t := by
      have it : i ≠ t := by grind
      simp [q, mergeFacet, it, hi]
    have eq : low ne (q y) = y t := by
      obtain ⟨i, hi, ni⟩ := missing h.2.2.1
      have z : y i = 0 := by simpa [mem_supp] using ni
      exact low_eq _ _ (fun j hj => by rw [qf _ hj]; exact le_add_of_nonneg_left (h.1 _))
        ⟨i, hi, by rw [qf _ hi, z, zero_add]⟩
    have sub : supp (q y) ⊆ (supp y).erase t ∪ F := by
      intro i hi
      by_cases fi : i ∈ F
      · exact mem_union_right _ fi
      have it : i ≠ t := fun e => mem_supp.mp hi (by simp [q, mergeFacet, e])
      exact mem_union_left _ (mem_erase.mpr ⟨it, mem_supp.mpr (by
        simpa [q, mergeFacet, it, fi] using mem_supp.mp hi)⟩)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      unfold q mergeFacet
      split_ifs
      · exact le_rfl
      · exact add_nonneg (h.1 _) (h.1 _)
      exact h.1 _
    · by_cases z : y t = 0
      · refine g.down _ _ ?_ h.2.1
        intro i hi
        have it : i ≠ t := fun e => mem_supp.mp hi (by simp [q, mergeFacet, e])
        exact mem_erase.mpr ⟨it, mem_supp.mpr (by
          simpa [q, mergeFacet, it, z] using mem_supp.mp hi)⟩
      exact g.down _ _ (sub.trans (union_subset (h.2.2.2 (mem_supp.mpr z)) Subset.rfl)) hf
    · funext i
      unfold p splitFacet
      rw [eq]
      split_ifs with it fi
      · rw [it]
      · rw [qf _ fi, add_sub_cancel_right]
      simp [q, mergeFacet, it, fi]
  obtain ⟨f, c, j, scale, into, onto⟩ := fan
  refine ⟨fun u => p (f u), ?_, ?_, ?_, fun u => forward _ (into u), ?_⟩
  · refine continuous_pi fun i => ?_
    unfold p splitFacet
    have ci := (continuous_apply i).comp c
    have cl := (low_cont ne).comp c
    by_cases it : i = t
    · simp only [if_pos it]; exact cl
    by_cases hi : i ∈ F
    · simp only [if_neg it, if_pos hi]; exact ci.sub cl
    simp only [if_neg it, if_neg hi]; exact ci
  · intro u v e
    exact j ((qp _ (into u)).symm.trans ((congrArg q e).trans (qp _ (into v))))
  · intro d hd u
    funext i
    simp only [scale _ hd, p, splitFacet, Pi.smul_apply, smul_eq_mul, low_scale _ _ _ hd]
    split_ifs <;> ring
  · intro y h
    obtain ⟨a, b⟩ := back y h
    obtain ⟨u, e⟩ := onto _ a
    exact ⟨u, (congrArg p e).trans b⟩
end
end Stacked


open OMA.S_mo_354270 Finset
namespace Stacked
variable {m n : ℕ} {X : OMA.S_mo_354270.Complex m}
  {U W A B R s : Finset (Fin m)} {t i : Fin m}

def avoids (R s : Finset (Fin m)) := ¬ R ⊆ s

def cut (t : Fin m) (R s : Finset (Fin m)) := t ∈ s → ∀ i ∈ R, i ∉ s

theorem avoids_erase (ht : t ∉ R) : avoids R (s.erase t) ↔ avoids R s := by
  unfold avoids
  simp only [subset_iff, mem_erase]
  grind

theorem cut_erase (ht : t ∉ R) (ne : i ≠ t) :
    cut i R (s.erase t) ↔ cut i R s := by
  simp only [cut, mem_erase]
  grind

theorem stack_small (ht : t ∉ U) (hr : R ⊆ U) (hf : W = U \ R)
    (cs : s.card < W.card) (P : Finset (Fin m) → Prop)
    (ih : X (s.erase t) ↔ s.erase t ⊆ U ∧ P (s.erase t)) :
    stack X W t s ↔ s ⊆ insert t U ∧ P (s.erase t) ∧ cut t R s := by
  have q : s.erase t ⊆ U ↔ s ⊆ insert t U := by
    simp only [subset_iff, mem_erase, mem_insert]; grind
  have h : ∀ j ∈ R, j ≠ t := fun j hj e => ht (e ▸ hr hj)
  simp only [stack, ih, large cs]
  all_goals simp only [cut, hf, subset_iff, mem_erase, mem_sdiff, mem_insert] at *
  all_goals grind

structure Layout (m n : ℕ) where
  a : Fin m
  b : Fin m
  c : Fin m
  d : Fin m
  x : Fin m
  y : Fin m
  z : Fin m
  U : Finset (Fin m)
  size : U.card = n + 3
  ha : a ∈ U
  hb : b ∈ U
  hc : c ∈ U
  hd : d ∈ U
  ba : b ≠ a
  ca : c ≠ a
  cb : c ≠ b
  da : d ≠ a
  db : d ≠ b
  dc : d ≠ c
  nx : x ∉ U
  ny : y ∉ insert x U
  nz : z ∉ insert y (insert x U)
  full : insert z (insert y (insert x U)) = univ

namespace Layout
variable (L : Layout m n)

def F := L.U \ {L.a, L.b}
def G := insert L.x (L.F.erase L.c)
def H := insert L.y (L.G.erase L.d)

def build (A B : Finset (Fin m)) :=
  stack (stack (stack (base L.U A B) L.F L.x) L.G L.y) L.H L.z

def mask (s : Finset (Fin m)) :=
  cut L.x {L.a, L.b} s ∧ cut L.y {L.a, L.b, L.c} s ∧ cut L.z {L.a, L.b, L.c, L.d} s

theorem fsub : L.F ⊆ L.U := sdiff_subset
theorem gsub : L.G ⊆ insert L.x L.U :=
  insert_subset_insert _ ((erase_subset _ _).trans L.fsub)
theorem cf : L.c ∈ L.F := by simp [F, L.hc, L.ca, L.cb]
theorem dg : L.d ∈ L.G := mem_insert_of_mem (by simp [F, L.hd, L.da, L.db, L.dc])
theorem sizeF : L.F.card = n + 1 := by
  have s : ({L.a, L.b} : Finset _) ⊆ L.U := by simp [subset_iff,L.ha, L.hb]
  rw [F, card_sdiff_of_subset s, L.size, card_pair L.ba.symm]; omega
theorem sizeG : L.G.card = n + 1 := by
  have nx : L.x ∉ L.F.erase L.c := fun h => L.nx (L.fsub (erase_subset _ _ h))
  rw [G, card_insert_of_notMem nx, card_erase_of_mem L.cf, L.sizeF]; omega
theorem sizeH : L.H.card = n + 1 := by
  have ny : L.y ∉ L.G.erase L.d := fun h => L.ny (L.gsub (erase_subset _ _ h))
  rw [H, card_insert_of_notMem ny, card_erase_of_mem L.dg, L.sizeG]; omega

theorem small (ha : A ⊆ L.U) (hb : B ⊆ L.U) (cs : s.card < n + 1) :
    L.build A B s ↔ avoids A s ∧ avoids B s ∧ L.mask s := by
  have s1 : ({L.a, L.b} : Finset _) ⊆ L.U := by simp [subset_iff,L.ha, L.hb]
  have s2 : ({L.a, L.b, L.c} : Finset _) ⊆ L.U := by simp [subset_iff,L.ha, L.hb, L.hc]
  have s3 : ({L.a, L.b, L.c, L.d} : Finset _) ⊆ L.U := by simp [subset_iff,L.ha, L.hb, L.hc, L.hd]
  have ny := L.ny
  have nz := L.nz
  simp only [mem_insert, not_or] at ny nz
  have nx := L.nx
  have ge : L.G = insert L.x L.U \ {L.a, L.b, L.c} := by
    ext i
    simp only [G, F, mem_insert, mem_erase, mem_sdiff, mem_singleton]
    have := L.ha; have := L.hb; have := L.hc
    grind
  have he : L.H = insert L.y (insert L.x L.U) \ {L.a, L.b, L.c, L.d} := by
    ext i
    simp only [H, ge, mem_insert, mem_erase, mem_sdiff, mem_singleton]
    have := L.ha; have := L.hb; have := L.hc; have := L.hd
    grind
  have step1 (u : Finset (Fin m)) (h : u.card < n + 1) :
      stack (base L.U A B) L.F L.x u ↔ u ⊆ insert L.x L.U ∧
        (avoids A u ∧ avoids B u) ∧ cut L.x {L.a,L.b} u := by
    rw [stack_small L.nx s1 (show L.F = _ from rfl) (by rwa [L.sizeF])
      (fun v => avoids A v ∧ avoids B v) Iff.rfl,
      avoids_erase (fun e => nx (ha e)), avoids_erase (fun e => nx (hb e))]
  have step2 (u : Finset (Fin m)) (h : u.card < n + 1) :
      stack (stack (base L.U A B) L.F L.x) L.G L.y u ↔ u ⊆ insert L.y (insert L.x L.U) ∧
        ((avoids A u ∧ avoids B u) ∧ cut L.x {L.a,L.b} u) ∧ cut L.y {L.a,L.b,L.c} u := by
    rw [stack_small L.ny (s2.trans (subset_insert _ _)) ge (by rwa [L.sizeG])
      (fun v => (avoids A v ∧ avoids B v) ∧ cut L.x {L.a,L.b} v)
      (step1 _ (lt_of_le_of_lt (card_le_card (erase_subset _ _)) h)),
      avoids_erase (fun e => ny.2 (ha e)), avoids_erase (fun e => ny.2 (hb e)),
      cut_erase (fun e => ny.2 (s1 e)) (Ne.symm ny.1)]
  unfold build mask
  rw [stack_small L.nz (s3.trans ((subset_insert _ _).trans (subset_insert _ _))) he
      (by rwa [L.sizeH]) (fun v => ((avoids A v ∧ avoids B v) ∧ cut L.x {L.a,L.b} v) ∧
        cut L.y {L.a,L.b,L.c} v)
      (step2 _ (lt_of_le_of_lt (card_le_card (erase_subset _ _)) cs)),
      avoids_erase (fun e => nz.2.2 (ha e)), avoids_erase (fun e => nz.2.2 (hb e)),
      cut_erase (fun e => nz.2.2 (s1 e)) (Ne.symm nz.2.1),
      cut_erase (fun e => nz.2.2 (s2 e)) (Ne.symm nz.1), L.full]
  simp [and_assoc]
end Layout
end Stacked


open OMA.S_mo_354270 Finset
namespace Stacked
variable {m n : ℕ} {L : Layout m n} {A B : Finset (Fin m)}

structure Blocks (L : Layout m n) (A B : Finset (Fin m)) : Prop where
  hn : 3 ≤ n
  ha : L.a ∈ A
  hb : L.b ∈ B
  ca : A.card = (n+1)/2 + 1
  cb : (n+1)/2 + 1 ≤ B.card
  dis : Disjoint A B
  cover : L.U = A ∪ B

theorem nextFacet {X : OMA.S_mo_354270.Complex m} {U F : Finset (Fin m)} {t i : Fin m}
    (g : Good X U n) (ht : t ∉ U) (hf : X F) (hi : i ∈ F) :
    stack X F t (insert t (F.erase i)) := by
  have nt : t ∉ F := fun e => ht (g.sub _ hf e)
  have nt' : t ∉ F.erase i := fun e => nt (erase_subset _ _ e)
  have it : i ≠ t := by grind
  rw [stack, erase_insert nt']
  exact ⟨g.down _ _ (erase_subset _ _) hf, fun h => by have := h hi; grind,
    fun _ => erase_subset _ _⟩

namespace Blocks
variable (h : Blocks L A B)
include h

theorem sa : A ⊆ L.U := by rw [h.cover]; exact subset_union_left
theorem sb : B ⊆ L.U := by rw [h.cover]; exact subset_union_right

theorem valid : PureComplex (L.build A B) n ∧
    Nonempty (↥(realization (L.build A B)) ≃ₜ Sphere n) := by
  have hn := h.hn
  have ca := h.ca
  have cb := h.cb
  have g := base_good L.size h.sa h.sb h.dis (by omega) (by omega)
  have fan := base_fan h.ha h.hb h.dis h.cover (D := L.F) (by
    ext i; simp [Layout.F]; grind) L.sizeF
  have ff : base L.U A B L.F :=
    ⟨L.fsub, fun s => by have := s h.ha; simp [Layout.F] at this,
      fun s => by have := s h.hb; simp [Layout.F] at this⟩
  have gg := g.stack (by omega) L.nx ff L.sizeF
  have fg := nextFacet g L.nx ff L.cf
  have gh := gg.stack (by omega) L.ny fg L.sizeG
  have fh := nextFacet gg L.ny fg L.dg
  have gf : Good (L.build A B) (insert L.z (insert L.y (insert L.x L.U))) n :=
    gh.stack (by omega) L.nz fh L.sizeH
  rw [L.full] at gf
  exact ⟨gf.pure (gf.single L.z (mem_univ _)),
    (((fan.stack g L.nx ff L.sizeF).stack gg L.ny fg L.sizeG).stack gh L.nz fh L.sizeH).sphere⟩

theorem small {s : Finset (Fin m)} (cs : s.card ≤ (n+1)/2) :
    L.build A B s ↔ L.mask s := by
  have hn := h.hn
  have ca := h.ca
  have cb := h.cb
  rw [L.small h.sa h.sb (by omega)]
  exact ⟨fun p => p.2.2, fun p => ⟨large (by omega), large (by omega), p⟩⟩

theorem edge (i j : Fin m) : L.build A B {i,j} ↔ L.mask {i,j} := by
  have hn := h.hn
  apply h.small
  have := card_insert_le i ({j} : Finset _)
  rw [card_singleton] at this
  omega

theorem skel {C D : Finset (Fin m)} (g : Blocks L C D) :
    SkeletonIso (L.build A B) (L.build C D) ((n + 1) / 2 - 1) := by
  have hn := h.hn
  refine ⟨Equiv.refl _, fun s cs => ?_⟩
  have le : s.card ≤ (n+1)/2 := by omega
  simpa using (h.small le).trans (g.small le).symm

omit h in
theorem mask_core {s : Finset (Fin m)} (su : s ⊆ L.U) : L.mask s := by
  have nx := L.nx
  have ny := L.ny
  have nz := L.nz
  simp only [mem_insert, not_or] at ny nz
  exact ⟨fun e => (nx (su e)).elim, fun e => (ny.2 (su e)).elim,
    fun e => (nz.2.2 (su e)).elim⟩

theorem bad {i : Fin m} (hi : i ∈ L.U) (j : Fin m) (q : ¬ L.build A B {i,j}) :
    i = L.a ∨ i = L.b ∨ i = L.c ∨ i = L.d := by
  rw [h.edge] at q
  have nx := L.nx; have ny := L.ny; have nz := L.nz
  have ha := L.ha; have hb := L.hb; have hc := L.hc; have hd := L.hd
  simp only [mem_insert, not_or] at ny nz
  simp only [Layout.mask, cut, mem_insert, mem_singleton] at q
  grind
end Blocks
end Stacked


open OMA.S_mo_354270 Finset
namespace Stacked
variable {m n : ℕ} {L : Layout m n} {A B C D : Finset (Fin m)}

theorem mask_edges {s : Finset (Fin m)}
    (h : ∀ i ∈ s, ∀ j ∈ s, L.mask {i,j}) : L.mask s := by
  exact ⟨fun hx i hi hs => (h _ hx _ hs).1 (by simp) _ hi (by simp),
    fun hy i hi hs => (h _ hy _ hs).2.1 (by simp) _ hi (by simp),
    fun hz i hi hs => (h _ hz _ hs).2.2 (by simp) _ hi (by simp)⟩

theorem different (h : Blocks L A B) (g : Blocks L C D)
    (ca : L.c ∈ A) (da : L.d ∈ A) (cc : L.c ∈ C) (dd : L.d ∈ D) :
    ¬ Iso (L.build A B) (L.build C D) := by
  rintro ⟨e, he⟩
  have edges (i j) : L.mask {i,j} ↔ L.mask {e i,e j} := by
    rw [← h.edge, ← g.edge, he]
    simp
  let s := A.map e.toEmbedding
  have ms : L.mask s := by
    apply mask_edges
    intro i hi j hj
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hj
    exact (edges u v).mp (Blocks.mask_core (by simp [subset_iff,h.sa hu, h.sa hv]))
  have hn := h.hn
  have cs : s.card = (n+1)/2 + 1 := (card_map _).trans h.ca
  have lt : A.card < n + 1 := by rw [h.ca]; omega
  have nf : ¬ L.build C D s := by
    change ¬ L.build C D (A.map e.toEmbedding)
    rw [← he, L.small h.sa h.sb lt]
    exact fun q => q.1 Subset.rfl
  have alt : s = C ∨ s = D := by
    rw [L.small g.sa g.sb (by omega)] at nf
    by_cases c : C ⊆ s
    · exact Or.inl (eq_of_subset_of_card_le c (by rw [cs, g.ca])).symm
    have d : D ⊆ s := by_contradiction fun nd => nf ⟨c, nd, ms⟩
    exact Or.inr (eq_of_subset_of_card_le d (by rw [cs]; exact g.cb)).symm
  have mark (i) (hi : i ∈ A) (q : i ∈ ({L.a,L.b,L.c,L.d} : Finset _)) :
      e i ∈ s ∧ (e i = L.a ∨ e i = L.b ∨ e i = L.c ∨ e i = L.d) := by
    have es : e i ∈ s := mem_map_of_mem _ hi
    have su : s ⊆ L.U := alt.elim (fun p => p.symm ▸ g.sa) (fun p => p.symm ▸ g.sb)
    refine ⟨es, g.bad (su es) (e L.z) ?_⟩
    rw [g.edge, ← edges]
    exact fun hh => hh.2.2 (by simp) i q (by simp)
  have ma := mark _ h.ha (by simp)
  have mc := mark _ ca (by simp)
  have md := mark _ da (by simp)
  have ac := g.ha
  have bd := g.hb
  have di := disjoint_left.mp g.dis
  have nac : e L.c ≠ e L.a := e.injective.ne L.ca
  have nad : e L.d ≠ e L.a := e.injective.ne L.da
  have ncd : e L.d ≠ e L.c := e.injective.ne L.dc
  have bc : L.b ∉ C := fun e => di e bd
  have dc : L.d ∉ C := fun e => di e dd
  have ad := di ac
  have cd := di cc
  grind only

theorem layout_exists (n : ℕ) (hn : 3 ≤ n) : Nonempty (Layout (n+6) n) := by
  let a : Fin (n+6) := ⟨0, by omega⟩
  let b : Fin (n+6) := ⟨1, by omega⟩
  let c : Fin (n+6) := ⟨2, by omega⟩
  let d : Fin (n+6) := ⟨3, by omega⟩
  let x : Fin (n+6) := ⟨4, by omega⟩
  let y : Fin (n+6) := ⟨5, by omega⟩
  let z : Fin (n+6) := ⟨6, by omega⟩
  let U := ((univ.erase z).erase y).erase x
  refine ⟨⟨a,b,c,d,x,y,z,U,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · have hx : x ∈ (univ.erase z).erase y := by simp [x,y,z]
    have hy : y ∈ univ.erase z := by simp [y,z]
    unfold U
    rw [ card_erase_of_mem hx, card_erase_of_mem hy,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  all_goals try ext i
  all_goals simp [U, a,b,c,d,x,y,z]

theorem fill (hn : 3 ≤ n) {P Q : Finset (Fin m)} (hp : P ⊆ L.U) (hq : Q ⊆ L.U)
    (ha : L.a ∈ P) (hb : L.b ∈ Q) (dis : Disjoint P Q)
    (cp : P.card ≤ 3) (cq : Q.card ≤ 2) :
    ∃ A B, Blocks L A B ∧ P ⊆ A ∧ Q ⊆ B := by
  have sub : P ⊆ L.U \ Q := fun i hi => mem_sdiff.mpr ⟨hp hi, disjoint_left.mp dis hi⟩
  have sz := L.size
  obtain ⟨R, hr, cr⟩ := exists_subset_card_eq (s := (L.U \ Q) \ P)
    (n := (n+1)/2+1-P.card) (by rw [card_sdiff_of_subset sub, card_sdiff_of_subset hq]; omega)
  let A := P ∪ R
  have su : A ⊆ L.U \ Q := union_subset sub (hr.trans sdiff_subset)
  have au : A ⊆ L.U := su.trans sdiff_subset
  have ca : A.card = (n+1)/2+1 := by
    have dr : Disjoint P R := disjoint_left.mpr fun i hi h => (mem_sdiff.mp (hr h)).2 hi
    rw [show A = P ∪ R from rfl, card_union_of_disjoint dr, cr]; omega
  have qb : Q ⊆ L.U \ A := fun i hi => mem_sdiff.mpr ⟨hq hi, fun h => (mem_sdiff.mp (su h)).2 hi⟩
  refine ⟨A, L.U \ A, ⟨hn, mem_union_left _ ha, qb hb, ca, ?_, ?_, ?_⟩, subset_union_left, qb⟩
  · rw [card_sdiff_of_subset au]; omega
  · exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
  · ext i; simp only [mem_union, mem_sdiff]; grind

theorem lower (n : ℕ) (hn : 3 ≤ n) :
    ∃ (m : ℕ) (X Y : OMA.S_mo_354270.Complex m),
      PureComplex X n ∧ PureComplex Y n ∧
      Nonempty (↥(realization X) ≃ₜ Sphere n) ∧
      Nonempty (↥(realization Y) ≃ₜ Sphere n) ∧
      SkeletonIso X Y ((n + 1) / 2 - 1) ∧ ¬ Iso X Y := by
  obtain ⟨l⟩ := layout_exists n hn
  obtain ⟨A,B,h,s,_⟩ := fill (L := l) (P := {l.a,l.c,l.d}) (Q := {l.b}) hn
    (by simp [subset_iff,l.ha,l.hc,l.hd]) (by simp [subset_iff,l.hb]) (by simp) (by simp)
    (by simp [l.ba,l.cb.symm,l.db.symm])
    (by simp [l.ca.symm,l.da.symm,l.dc.symm]) (by simp)
  obtain ⟨C,D,g,t,u⟩ := fill (L := l) (P := {l.a,l.c}) (Q := {l.b,l.d}) hn
    (by simp [subset_iff,l.ha,l.hc]) (by simp [subset_iff,l.hb,l.hd]) (by simp) (by simp)
    (by simp [l.ba,l.da,l.cb.symm,l.dc])
    (by simp [l.ca.symm]) (by simp [l.db.symm])
  exact ⟨_, _, _, h.valid.1, g.valid.1, h.valid.2, g.valid.2, h.skel g,
    different h g (s (by simp)) (s (by simp)) (t (by simp)) (u (by simp))⟩
end Stacked


open OMA.S_mo_354270 Finset
namespace Reconstruction
variable {m q : ℕ} {X : OMA.S_mo_354270.Complex m} {v : Fin m}

abbrev Chain (m : ℕ) := Finset (Fin m) → ZMod 2

def On (X : OMA.S_mo_354270.Complex m) (q : ℕ) (z : Chain m) :=
  ∀ s, z s ≠ 0 → X s ∧ s.card = q

def bd (z : Chain m) : Chain m := fun s => ∑ i, if i ∈ s then 0 else z (insert i s)

def Fills (X : OMA.S_mo_354270.Complex m) (q : ℕ) :=
  ∀ z, On X q z → bd z = 0 → ∃ b, On X (q+1) b ∧ bd b = z

def del (X : OMA.S_mo_354270.Complex m) (v : Fin m) : OMA.S_mo_354270.Complex m :=
  fun s => v ∉ s ∧ X s

def lk (X : OMA.S_mo_354270.Complex m) (v : Fin m) : OMA.S_mo_354270.Complex m :=
  fun s => v ∉ s ∧ X (insert v s)

def liftV (v : Fin m) (z : Chain m) : Chain m :=
  fun s => if v ∈ s then z (s.erase v) else 0

def partV (v : Fin m) (z : Chain m) : Chain m :=
  fun s => if v ∈ s then 0 else z (insert v s)

theorem twice (z : Chain m) : z + z = 0 := by
  funext s
  change z s + z s = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem bd_add (z w : Chain m) : bd (z+w) = bd z + bd w := by
  funext s
  simp only [bd, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem part_add (v : Fin m) (z w : Chain m) :
    partV v (z+w) = partV v z + partV v w := by
  funext s; simp only [partV, Pi.add_apply]; split <;> simp

theorem part_bd (v : Fin m) (z : Chain m) : partV v (bd z) = bd (partV v z) := by
  funext s
  by_cases h : v ∈ s
  · simp [bd, partV, h]
  simp only [partV, h, if_false, bd]
  refine sum_congr rfl fun i _ => ?_
  rw [insert_comm i v]
  simp only [mem_insert, h]
  split_ifs <;> grind

theorem part_lift (z : Chain m) (h : ∀ s, v ∈ s → z s = 0) :
    partV v (liftV v z) = z := by
  funext s
  by_cases hs : v ∈ s
  · simp [partV, hs, h _ hs]
  simp [partV, liftV, hs]

theorem bd_lift (z : Chain m) (h : ∀ s, v ∈ s → z s = 0) :
    bd (liftV v z) = z + liftV v (bd z) := by
  funext s
  by_cases hv : v ∈ s
  · have eq := congrFun (part_bd v (liftV v z)) (s.erase v)
    rw [part_lift _ h] at eq
    simpa [partV, hv, liftV, h _ hv] using eq
  simp only [bd, liftV, hv, if_false, Pi.add_apply, add_zero]
  rw [sum_eq_single v]
  · simp [hv]
  · intro i _ ni
    simp [hv, Ne.symm ni]
  · simp

theorem On.add {z w : Chain m} (h : On X q z) (g : On X q w) : On X q (z+w) := by
  intro s e
  by_cases p : z s = 0
  · exact g s (by simpa [p] using e)
  exact h s p

theorem On.part {z : Chain m} (h : On X (q+1) z) (v : Fin m) :
    On (lk X v) q (partV v z) := by
  intro s e
  have hv : v ∉ s := fun p => e (if_pos p)
  obtain ⟨a,b⟩ := h (insert v s) (by simpa [partV,hv] using e)
  rw [card_insert_of_notMem hv] at b
  exact ⟨⟨hv,a⟩,by omega⟩

theorem On.lift {z : Chain m} (h : On (lk X v) q z) : On X (q+1) (liftV v z) := by
  intro s e
  have hv : v ∈ s := by by_contra p; exact e (if_neg p)
  obtain ⟨a,b⟩ := h (s.erase v) (by simpa [liftV,hv] using e)
  rw [← insert_erase hv, card_insert_of_notMem (notMem_erase _ _), b]
  exact ⟨a.2,rfl⟩

theorem On.drop {z : Chain m} (h : On X q z) (p : partV v z = 0) : On (del X v) q z := by
  intro s e
  refine ⟨⟨fun hv => e ?_, (h s e).1⟩, (h s e).2⟩
  simpa [partV,hv] using congrFun p (s.erase v)

theorem On.forget {z : Chain m} (h : On (del X v) q z) : On X q z :=
  fun s e => ⟨(h s e).1.2,(h s e).2⟩

theorem On.off {z : Chain m} (h : On (del X v) q z) : partV v z = 0 := by
  funext s
  have hz : z (insert v s) = 0 := by
    by_contra e
    exact (h _ e).1.1 (mem_insert_self _ _)
  simp [partV,hz]

theorem On.vanish {z : Chain m} (h : On (lk X v) q z) :
    ∀ s, v ∈ s → z s = 0 := fun s hs => by
  by_contra e
  exact (h _ e).1.1 hs

theorem deletion (down : ∀ s, X (insert v s) → X s)
    (f : Fills X q) (g : Fills X (q+1)) :
    Fills (del X v) q ↔ Fills (lk X v) q := by
  have incl : ∀ {i z}, On (lk X v) i z → On (del X v) i z := by
    intro i z h s e
    obtain ⟨⟨a,b⟩,c⟩ := h s e
    exact ⟨⟨a,down s b⟩,c⟩
  constructor
  · intro fill z hz cz
    obtain ⟨b,hb,eb⟩ := fill _ (incl hz) cz
    have cyc : bd (b + liftV v z) = 0 := by
      rw [bd_add,eb,bd_lift _ hz.vanish,cz,← add_assoc,twice,zero_add]
      ext s; simp [liftV]
    obtain ⟨w,hw,ew⟩ := g _ (hb.forget.add hz.lift) cyc
    exact ⟨_,hw.part v,by rw [← part_bd,ew,part_add,hb.off,part_lift _ hz.vanish,zero_add]⟩
  · intro fill z hz cz
    obtain ⟨b,hb,eb⟩ := f _ hz.forget cz
    have cyc : bd (partV v b) = 0 := by rw [← part_bd,eb,hz.off]
    obtain ⟨w,hw,ew⟩ := fill _ (hb.part v) cyc
    have ht := hb.part v
    refine ⟨_, ((hb.add ht.lift).add (incl hw).forget).drop ?_, ?_⟩
    · rw [part_add,part_add,part_lift _ ht.vanish,twice,(incl hw).off,zero_add]
    · rw [bd_add,bd_add,eb,bd_lift _ ht.vanish,cyc,ew]
      have z0 : liftV v 0 = 0 := by ext s; simp [liftV]
      rw [z0,add_zero,add_assoc,twice,add_zero]
end Reconstruction


open OMA.S_mo_354270 Finset
namespace Reconstruction
variable {m n q : ℕ} {X : OMA.S_mo_354270.Complex m}
  {T S : Finset (Fin m)} {v : Fin m}

def region (X : OMA.S_mo_354270.Complex m) (T S : Finset (Fin m)) :
    OMA.S_mo_354270.Complex m :=
  fun s => Disjoint s T ∧ Disjoint s S ∧ X (s ∪ T)

structure LocalLinks (X : OMA.S_mo_354270.Complex m) (n : ℕ) : Prop where
  top : ∀ T : Finset (Fin m), T.Nonempty → X T → ∀ i, i + T.card = n+1 →
    ¬ Fills (region X T ∅) i
  acyclic : ∀ T : Finset (Fin m), T.Nonempty → ∀ v, v ∉ T → X (insert v T) →
    ∀ i, Fills (region X T {v}) i

theorem del_region : del (region X T S) v = region X T (insert v S) := by
  funext s; apply propext
  simp only [del, region, disjoint_left, mem_insert]
  grind

theorem lk_region (vt : v ∉ T) (vs : v ∉ S) :
    lk (region X T S) v = region X (insert v T) S := by
  funext s; apply propext
  have eq : insert v s ∪ T = s ∪ insert v T := by ext; simp
  simp only [lk, region, eq, disjoint_left, mem_insert]
  grind

theorem shift (p : PureComplex X n) (vt : v ∉ T) (vs : v ∉ S)
    (a : ∀ i, Fills (region X T S) i) :
    Fills (region X T (insert v S)) q ↔ Fills (region X (insert v T) S) q := by
  rw [← del_region, ← lk_region vt vs]
  apply deletion _ (a _) (a _)
  intro s h
  exact ⟨Disjoint.mono_left (subset_insert _ _) h.1, Disjoint.mono_left (subset_insert _ _) h.2.1,
    p.2.2.1 _ _ (union_subset_union (subset_insert _ _) Subset.rfl) h.2.2⟩

theorem filled (p : PureComplex X n) (l : LocalLinks X n) (ts : T.Nonempty)
    (ss : S.Nonempty) (d : Disjoint T S) (h : X (T ∪ S)) :
    ∀ i, Fills (region X T S) i := by
  induction S using Finset.induction_on generalizing T with
  | empty => simp at ss
  | @insert v S vs ih =>
    have vt : v ∉ T := fun hv => disjoint_left.mp d hv (mem_insert_self _ _)
    have ds : Disjoint T S := d.mono_right (subset_insert _ _)
    have e : T ∪ insert v S = insert v T ∪ S := by ext; simp
    rw [e] at h
    rcases S.eq_empty_or_nonempty with rfl | hs
    · rw [union_empty] at h
      exact l.acyclic _ ts _ vt h
    have g := ih ts hs ds (p.2.2.1 _ _ (union_subset_union (subset_insert _ _) Subset.rfl) h)
    have f := ih (insert_nonempty v T) hs (by rw [disjoint_insert_left]; exact ⟨vs,ds⟩) h
    exact fun i => (shift p vt vs g).mpr (f i)

theorem missing (p : PureComplex X n) (l : LocalLinks X n) (ts : T.Nonempty)
    (ss : S.Nonempty) (d : Disjoint T S) (h : ¬ X (T ∪ S))
    (all : ∀ R, R ⊂ S → X (T ∪ R)) (size : q + T.card + S.card = n+2) :
    ¬ Fills (region X T S) q := by
  induction S using Finset.induction_on generalizing T with
  | empty => simp at ss
  | @insert v S vs ih =>
    have vt : v ∉ T := fun hv => disjoint_left.mp d hv (mem_insert_self _ _)
    have ds : Disjoint T S := d.mono_right (subset_insert _ _)
    have e (R : Finset (Fin m)) : T ∪ insert v R = insert v T ∪ R := by ext; simp
    have a := all S (ssubset_insert vs)
    rw [e] at h
    rw [card_insert_of_notMem vs] at size
    rcases S.eq_empty_or_nonempty with rfl | hs
    · rw [union_empty] at h a
      have eq : region X T {v} = region X T ∅ := by
        funext s
        apply propext
        have nv (g : X (s ∪ T)) : v ∉ s := fun hv =>
          h (p.2.2.1 _ _ (insert_subset (mem_union_left _ hv) subset_union_right) g)
        simp only [region,disjoint_singleton_right,disjoint_empty_right]
        tauto
      change ¬ Fills (region X T {v}) q
      rw [eq]
      rw [card_empty] at size
      exact l.top _ ts a _ (by omega)
    have g := filled p l ts hs ds a
    rw [shift p vt vs g]
    refine ih (insert_nonempty v T) hs (by rw [disjoint_insert_left]; exact ⟨vs,ds⟩) h ?_ ?_
    · intro R hr
      rw [← e]
      apply all
      exact ⟨insert_subset_insert _ hr.1, fun f => hr.2 (fun i hi => by
        have ne : i ≠ v := by grind
        exact (mem_insert.mp (f (mem_insert_of_mem hi))).resolve_left ne)⟩
    rw [card_insert_of_notMem vt]; omega
end Reconstruction


open OMA.S_mo_354270 Finset
namespace Reconstruction
variable {a b n q : ℕ} {X : OMA.S_mo_354270.Complex a} {Y : OMA.S_mo_354270.Complex b}

theorem roundtrip (e : Fin a ≃ Fin b) (s : Finset (Fin a)) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext i; simp

theorem roundtrip_back (e : Fin a ≃ Fin b) (s : Finset (Fin b)) :
    (s.map e.symm.toEmbedding).map e.toEmbedding = s := roundtrip e.symm s

def pull (e : Fin a ≃ Fin b) (z : Chain b) : Chain a := fun s => z (s.map e.toEmbedding)

theorem bd_pull (e : Fin a ≃ Fin b) (z : Chain b) :
    bd (pull e z) = pull e (bd z) := by
  funext s
  unfold pull bd
  rw [← Equiv.sum_comp e (fun i => if i ∈ s.map e.toEmbedding then 0 else
    z (insert i (s.map e.toEmbedding)))]
  simp

theorem transport (e : Fin a ≃ Fin b)
    (h : ∀ s : Finset (Fin a), s.card ≤ q+1 → (X s ↔ Y (s.map e.toEmbedding)))
    (f : Fills X q) : Fills Y q := by
  intro z hz cz
  have onp : On X q (pull e z) := by
    intro s hs
    obtain ⟨p,c⟩ := hz _ hs
    rw [card_map] at c
    exact ⟨(h s (by omega)).mpr p,c⟩
  have cp : bd (pull e z) = 0 := by rw [bd_pull,cz]; rfl
  obtain ⟨w,hw,ew⟩ := f _ onp cp
  refine ⟨pull e.symm w, ?_, ?_⟩
  · intro s hs
    obtain ⟨p,c⟩ := hw _ hs
    have g := (h _ c.le).mp p
    rw [roundtrip_back e] at g
    rw [card_map] at c
    exact ⟨g,c⟩
  · rw [bd_pull,ew]
    funext s
    exact congrArg z (roundtrip e.symm s)

theorem bound (p : PureComplex X n) {s} (hs : X s) : s.card ≤ n+1 := by
  obtain ⟨u,_,c,su⟩ := p.2.2.2.2 s hs
  exact (card_le_card su).trans_eq c

theorem forward (px : PureComplex X n) (py : PureComplex Y n)
    (lx : LocalLinks X n) (ly : LocalLinks Y n) (e : Fin a ≃ Fin b)
    (h : ∀ s : Finset (Fin a), s.card ≤ n/2+1+1 → (X s ↔ Y (s.map e.toEmbedding)))
    (s : Finset (Fin a)) (hs : X s) : Y (s.map e.toEmbedding) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases small : s.card ≤ n/2+1+1
    · exact (h _ small).mp hs
    have up := bound px hs
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < s.card by omega)
    let T : Finset (Fin a) := {v}
    let S := s.erase v
    have ct : T.card = 1 := card_singleton _
    have cs : S.card = s.card - 1 := card_erase_of_mem hv
    have ts : T ∪ S = s := by simp [T,S,hv]
    have d : Disjoint T S := by simp [T,S]
    let i := n+2-s.card
    have fa : Fills (region X T S) i :=
      filled px lx (card_pos.mp (by omega)) (card_pos.mp (by omega)) d (by rwa [ts]) i
    let U := T.map e.toEmbedding
    let V := S.map e.toEmbedding
    have cu : U.card = 1 := (card_map _).trans ct
    have cv : V.card = s.card - 1 := (card_map _).trans cs
    have uv : U ∪ V = s.map e.toEmbedding := by unfold U V; rw [← map_union,ts]
    have fb : Fills (region Y U V) i := by
      refine transport e ?_ fa
      intro w cw
      have c : (w ∪ T).card ≤ n/2+1+1 := by
        have := card_union_le w T
        unfold i at cw
        omega
      simp only [region,U,V,disjoint_map,h _ c,map_union]
    by_contra miss
    rw [← uv] at miss
    have all : ∀ R, R ⊂ V → Y (U ∪ R) := by
      intro R hr
      have sub : U ∪ R ⊆ s.map e.toEmbedding := by
        rw [← uv]; exact union_subset_union Subset.rfl hr.1
      have back : (U ∪ R).map e.symm.toEmbedding ⊆ s := by
        simpa only [roundtrip] using (map_subset_map (f := e.symm.toEmbedding)).mpr sub
      have lt : ((U ∪ R).map e.symm.toEmbedding).card < s.card := by
        rw [card_map]
        have := card_lt_card hr
        have := card_union_le U R
        omega
      have r := ih _ ⟨back, fun p => lt.not_ge (card_le_card p)⟩ (px.2.2.1 _ _ back hs)
      rwa [roundtrip_back e] at r
    exact missing (T := U) (S := V) (q := i) py ly (card_pos.mp (by omega)) (card_pos.mp (by omega))
      ((disjoint_map _).mpr d) miss all (by unfold i; omega) fb

theorem reconstruct (px : PureComplex X n) (py : PureComplex Y n)
    (lx : LocalLinks X n) (ly : LocalLinks Y n) (sk : SkeletonIso X Y (n/2+1)) :
    Iso X Y := by
  obtain ⟨e,h⟩ := sk
  have rev : ∀ s : Finset (Fin b), s.card ≤ n/2+1+1 →
      (Y s ↔ X (s.map e.symm.toEmbedding)) := by
    intro s cs
    have f := h (s.map e.symm.toEmbedding) (by rwa [card_map])
    rw [roundtrip_back e] at f
    exact f.symm
  refine ⟨e,fun s => ⟨forward px py lx ly e h s,fun hs => ?_⟩⟩
  have r := forward py px ly lx e.symm rev _ hs
  rwa [roundtrip] at r

theorem low_dimension (hn : n ≤ 2) (px : PureComplex X n) (py : PureComplex Y n)
    (sk : SkeletonIso X Y (n/2+1)) : Iso X Y := by
  obtain ⟨e,h⟩ := sk
  refine ⟨e,fun s => ?_⟩
  by_cases c : s.card ≤ n/2+1+1
  · exact h s c
  constructor
  · intro g; have := bound px g; omega
  · intro g; have r := bound py g; rw [card_map] at r; omega
end Reconstruction


open OMA.S_mo_354270 Finset
namespace Reconstruction
noncomputable section
variable {m n q : ℕ} {X : OMA.S_mo_354270.Complex m} {v : Fin m} {T : Finset (Fin m)}

def fund (X : OMA.S_mo_354270.Complex m) (q : ℕ) : Chain m := by
  classical
  exact fun s => if X s ∧ s.card = q then 1 else 0

theorem fund_on (X : OMA.S_mo_354270.Complex m) (q : ℕ) : On X q (fund X q) := by
  classical
  intro s e
  by_contra p
  simp [fund,p] at e

theorem fund_part (X : OMA.S_mo_354270.Complex m) (q : ℕ) (v : Fin m) :
    partV v (fund X (q+1)) = fund (lk X v) q := by
  classical
  funext s
  by_cases hv : v ∈ s
  · simp [partV, fund, lk, hv]
  simp [partV, fund, lk, hv]

def atom (v : Fin m) : Chain m := fun s => if s = {v} then 1 else 0

theorem atom_bd (v : Fin m) (s : Finset (Fin m)) :
    bd (atom v) s = if s = ∅ then 1 else 0 := by
  by_cases h : s = ∅
  · subst s; simp [bd,atom]
  rw [if_neg h,bd]
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [hi]
  have ne : insert i s ≠ {v} := fun e => by
    have c := congrArg Finset.card e
    rw [card_insert_of_notMem hi, card_singleton] at c
    exact h (card_eq_zero.mp (by omega))
  simp [hi,atom,ne]

def UniqueTop (X : OMA.S_mo_354270.Complex m) (q : ℕ) :=
  ∃! z, On X q z ∧ bd z = 0 ∧ z ≠ 0

theorem one_cycle (u : UniqueTop X 1) : bd (fund X 1) = 0 := by
  classical
  obtain ⟨z,⟨hz,cz,nz⟩,unique⟩ := u
  obtain ⟨s,hs⟩ := Function.ne_iff.mp nz
  obtain ⟨xs,cs⟩ := hz s hs
  obtain ⟨i,rfl⟩ := card_eq_one.mp cs
  have single (j : Fin m) (hj : X {j}) : On X 1 (atom j) := by
    intro t ht
    have eq : t = {j} := by by_contra p; simp [atom,p] at ht
    exact eq.symm ▸ (show X {j} ∧ ({j} : Finset _).card = 1 from ⟨hj,card_singleton _⟩)
  have eq : fund X 1 = z := by
    funext t
    by_cases p : X t ∧ t.card = 1
    · have ht := p.1
      obtain ⟨j,rfl⟩ := card_eq_one.mp p.2
      rw [fund,if_pos p]
      by_cases e : j = i
      · subst j
        exact (show ∀ x : ZMod 2, x ≠ 0 → 1 = x by decide) _ hs
      have cy : bd (atom j + atom i) = 0 := by
        rw [bd_add]
        have eq : bd (atom j) = bd (atom i) := by funext w; rw [atom_bd,atom_bd]
        rw [eq,twice]
      have val : (atom j + atom i) {j} = 1 := by simp [atom,e]
      have non : atom j + atom i ≠ 0 := fun w => by rw [w] at val; exact zero_ne_one val
      exact val.symm.trans (congrFun (unique _ ⟨(single j ht).add (single i xs),cy,non⟩) _)
    rw [fund,if_neg p]
    exact Eq.symm (by by_contra e; exact p (hz _ e))
  rwa [eq]

structure HomologyLinks (X : OMA.S_mo_354270.Complex m) (n : ℕ) : Prop where
  unique : ∀ T : Finset (Fin m), T.Nonempty → X T → ∀ i, i + T.card = n+1 →
    UniqueTop (region X T ∅) i
  other : ∀ T : Finset (Fin m), T.Nonempty → X T → ∀ i, i + T.card ≠ n+1 →
    Fills (region X T ∅) i

theorem fund_cycle (p : PureComplex X n) (l : HomologyLinks X n)
    (ts : T.Nonempty) (ht : X T) (c : q + T.card = n+1) :
    bd (fund (region X T ∅) q) = 0 := by
  classical
  induction q generalizing T with
  | zero =>
    funext s
    simp only [bd,Pi.zero_apply]
    apply sum_eq_zero
    intro i _
    simp [fund]
  | succ q ih =>
    by_cases z : q = 0
    · subst q; exact one_cycle (l.unique T ts ht _ c)
    funext s
    change bd _ s = 0
    by_cases cs : s.card = q
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
      have sub : bd (fund (lk (region X T ∅) i) q) = 0 := by
        by_cases h : i ∉ T ∧ X (insert i T)
        · rw [lk_region h.1 (notMem_empty _)]
          exact ih (insert_nonempty _ _) h.2 (by rw [card_insert_of_notMem h.1]; omega)
        have emp : fund (lk (region X T ∅) i) q = 0 := by
          funext w
          have a : ¬ lk (region X T ∅) i w := fun k => h
            ⟨fun e => disjoint_left.mp k.2.1 (mem_insert_self _ _) e,
              p.2.2.1 _ _ (insert_subset (mem_union_left _ (mem_insert_self _ _))
                subset_union_right) k.2.2.2⟩
          simp [fund,a]
        rw [emp]; ext; simp [bd]
      rw [← fund_part,← part_bd] at sub
      simpa [partV,hi] using congrFun sub (s.erase i)
    rw [bd]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · simp [hi]
    simp [hi,fund,cs]
end
end Reconstruction


open OMA.S_mo_354270 Finset
namespace Reconstruction
variable {m n q : ℕ} {X : OMA.S_mo_354270.Complex m} {v : Fin m} {T : Finset (Fin m)}

theorem fund_ne (u : UniqueTop X q) : fund X q ≠ 0 := by
  classical
  obtain ⟨z,⟨hz,_,nz⟩,_⟩ := u
  obtain ⟨s,hs⟩ := Function.ne_iff.mp nz
  exact fun e => by simpa [fund,hz _ hs] using congrFun e s

theorem fund_only (u : UniqueTop X q) (c : bd (fund X q) = 0)
    {z : Chain m} (h : On X q z) (cz : bd z = 0) (nz : z ≠ 0) : z = fund X q :=
  ExistsUnique.unique u ⟨h,cz,nz⟩ ⟨fund_on X q,c,fund_ne u⟩

theorem top_not_fill (p : PureComplex X n) (l : HomologyLinks X n)
    (ts : T.Nonempty) (ht : X T) (c : q + T.card = n+1) :
    ¬ Fills (region X T ∅) q := by
  obtain ⟨z,⟨hz,cz,nz⟩,_⟩ := l.unique T ts ht q c
  intro f
  obtain ⟨w,hw,ew⟩ := f z hz cz
  have zero : w = 0 := by
    funext s
    by_contra h
    obtain ⟨⟨d,_,g⟩,b⟩ := hw _ h
    have r := bound p g
    rw [card_union_of_disjoint d] at r
    omega
  apply nz
  rw [← ew,zero]
  ext; simp [bd]

theorem adjust (down : ∀ s, X (insert v s) → X s)
    (f : Fills X q) (g : Fills (lk X v) q) : Fills (del X v) q := by
  intro z hz cz
  obtain ⟨b,hb,eb⟩ := f _ hz.forget cz
  have cyc : bd (partV v b) = 0 := by rw [← part_bd,eb,hz.off]
  obtain ⟨w,hw,ew⟩ := g _ (hb.part v) cyc
  have ht := hb.part v
  have dw : On (del X v) (q+1) w := by
    intro s e
    obtain ⟨⟨a,b'⟩,c⟩ := hw s e
    exact ⟨⟨a,down s b'⟩,c⟩
  refine ⟨_, ((hb.add ht.lift).add dw.forget).drop ?_, ?_⟩
  · rw [part_add,part_add,part_lift _ ht.vanish,twice,dw.off,zero_add]
  · rw [bd_add,bd_add,eb,bd_lift _ ht.vanish,cyc,ew]
    have z0 : liftV v 0 = 0 := by ext s; simp [liftV]
    rw [z0,add_zero,add_assoc,twice,add_zero]

theorem delete_link (p : PureComplex X n) (l : HomologyLinks X n)
    (ts : T.Nonempty) (vt : v ∉ T) (ht : X (insert v T)) :
    Fills (region X T {v}) q := by
  have xt := p.2.2.1 _ _ (subset_insert _ _) ht
  have ti := insert_nonempty v T
  have cv := card_insert_of_notMem vt
  have e : lk (region X T ∅) v = region X (insert v T) ∅ := lk_region vt (notMem_empty _)
  change Fills (region X T (insert v ∅)) q
  rw [← del_region]
  by_cases t : q + T.card = n+1
  · have u := l.unique T ts xt q t
    have cy := fund_cycle p l ts xt t
    intro z hz cz
    have zero : z = 0 := by
      by_contra nz
      have eq := fund_only u cy hz.forget cz nz
      have bad := hz.off
      have up := bound p ht
      cases q with
      | zero => omega
      | succ i =>
        rw [eq,fund_part,e] at bad
        exact fund_ne (l.unique _ ti ht i (by omega)) bad
    exact ⟨0,fun _ h => (h rfl).elim,by rw [zero]; ext; simp [bd]⟩
  have f := l.other _ ts xt q t
  by_cases r : q + (insert v T).card = n+1
  · intro z hz cz
    obtain ⟨b,hb,eb⟩ := f _ hz.forget cz
    by_cases zb : partV v b = 0
    · exact ⟨_,hb.drop zb,eb⟩
    have onb := hb.part v
    rw [e] at onb
    have cyc : bd (partV v b) = 0 := by rw [← part_bd,eb,hz.off]
    have eq := fund_only (l.unique _ ti ht q r) (fund_cycle p l ti ht r) onb cyc zb
    have cf := fund_cycle (q := q+1) p l ts xt (by omega)
    refine ⟨_, (hb.add (fund_on _ _)).drop ?_, ?_⟩
    · rw [part_add,fund_part,e,eq,twice]
    rw [bd_add,eb,cf,add_zero]
  apply adjust _ f (by rw [e]; exact l.other _ ti ht q r)
  intro s h
  exact ⟨Disjoint.mono_left (subset_insert _ _) h.1, disjoint_empty_right _,
    p.2.2.1 _ _ (union_subset_union (subset_insert _ _) Subset.rfl) h.2.2⟩

theorem local_of_homology (p : PureComplex X n) (l : HomologyLinks X n) :
    LocalLinks X n :=
  ⟨fun _ ts ht _ c => top_not_fill p l ts ht c,
   fun _ ts _ vt ht _ => delete_link p l ts vt ht⟩

theorem of_homology {b : ℕ} {Y : OMA.S_mo_354270.Complex b}
    (px : PureComplex X n) (py : PureComplex Y n) (lx : HomologyLinks X n)
    (ly : HomologyLinks Y n) (sk : SkeletonIso X Y (n/2+1)) : Iso X Y :=
  reconstruct px py (local_of_homology px lx) (local_of_homology py ly) sk
end Reconstruction


open OMA.S_mo_354270 Finset
namespace Reconstruction
variable {m n q : ℕ} {X : OMA.S_mo_354270.Complex m}
    {T : Finset (Fin m)} {z w : Chain m}

theorem bd_bd (z : Chain m) : bd (bd z) = 0 := by
  funext s
  let f : Fin m × Fin m → ZMod 2 := fun ij =>
    if ij.1 ∈ s ∨ ij.2 ∈ s ∨ ij.1 = ij.2 then 0 else z (insert ij.2 (insert ij.1 s))
  have e : bd (bd z) s = ∑ ij, f ij := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [hi,f]
    rw [if_neg hi,bd]
    apply sum_congr rfl
    intro j _
    simp only [f,mem_insert]
    split_ifs <;> grind
  rw [e]
  apply sum_ninvolution Prod.swap
  · rintro ⟨i,j⟩
    have sym : f (i,j).swap = f (i,j) := by
      simp only [f,Prod.swap,insert_comm i j]
      split_ifs <;> grind
    rw [sym, ← two_mul, show (2 : ZMod 2) = 0 by decide,zero_mul]
  · rintro ⟨i,j⟩ ne eq
    have ij : j = i := congrArg Prod.fst eq
    simp [f,ij] at ne
  · exact fun _ => mem_univ _
  · exact fun _ => rfl

def cofaces (X : OMA.S_mo_354270.Complex m) (T : Finset (Fin m)) :
    OMA.S_mo_354270.Complex m := fun s => T ⊆ s ∧ X s

def project (T : Finset (Fin m)) (z : Chain m) : Chain m :=
  fun s => if Disjoint s T then z (s ∪ T) else 0

def extendBy (T : Finset (Fin m)) (z : Chain m) : Chain m :=
  fun s => if T ⊆ s then z (s \ T) else 0

theorem project_bd (T : Finset (Fin m)) (z : Chain m) :
    project T (bd z) = bd (project T z) := by
  funext s
  by_cases h : Disjoint s T
  · rw [project,if_pos h,bd,bd]
    apply sum_congr rfl
    intro i _
    simp only [project,disjoint_insert_left,h,mem_union,insert_union]
    split_ifs <;> tauto
  rw [project,if_neg h,bd]
  simp [project,disjoint_insert_left,h]

theorem project_eq : project T z = project T w ↔ ∀ s, T ⊆ s → z s = w s := by
  constructor
  · intro e s hs
    have hd : Disjoint (s \ T) T := by simp [disjoint_left]
    simpa only [project,if_pos hd,sdiff_union_of_subset hs] using congrFun e (s \ T)
  · intro h
    funext s
    simp only [project,h _ (subset_union_right (s₁ := s) (s₂ := T))]

theorem project_zero (T : Finset (Fin m)) : project T 0 = 0 := by
  funext s; simp [project]

theorem On.projected (h : On (cofaces X T) (q+T.card) z) :
    On (region X T ∅) q (project T z) := by
  intro s hs
  have d : Disjoint s T := by by_contra p; exact hs (if_neg p)
  obtain ⟨⟨_,a⟩,b⟩ := h (s ∪ T) (by simpa [project,d] using hs)
  rw [card_union_of_disjoint d] at b
  exact ⟨⟨d,disjoint_empty_right _,a⟩,by omega⟩

theorem On.extended (h : On (region X T ∅) q z) :
    On (cofaces X T) (q+T.card) (extendBy T z) := by
  intro s hs
  have st : T ⊆ s := by by_contra p; exact hs (if_neg p)
  obtain ⟨⟨_,_,a⟩,b⟩ := h (s \ T) (by simpa [extendBy,st] using hs)
  rw [sdiff_union_of_subset st] at a
  rw [card_sdiff_of_subset st] at b
  have := card_le_card st
  exact ⟨⟨st,a⟩,by omega⟩

theorem On.pe (h : On (region X T ∅) q z) : project T (extendBy T z) = z := by
  funext s
  by_cases d : Disjoint s T
  · have t : T ⊆ s ∪ T := subset_union_right
    rw [project,if_pos d,extendBy,if_pos t,union_sdiff_cancel_right d]
  rw [project,if_neg d]
  exact Eq.symm (by by_contra e; exact d (h s e).1.1)

theorem On.ep (h : On (cofaces X T) q z) : extendBy T (project T z) = z := by
  funext s
  by_cases st : T ⊆ s
  · have hd : Disjoint (s \ T) T := by simp [disjoint_left]
    rw [extendBy,if_pos st,project,if_pos hd,sdiff_union_of_subset st]
  rw [extendBy,if_neg st]
  exact Eq.symm (by by_contra e; exact st (h s e).1.1)

def RelCycle (T : Finset (Fin m)) (z : Chain m) := ∀ s, T ⊆ s → bd z s = 0

theorem rel_iff : RelCycle T z ↔ bd (project T z) = 0 := by
  rw [← project_bd,← project_zero T,project_eq]
  rfl

structure LocalHomology (X : OMA.S_mo_354270.Complex m) (n : ℕ) : Prop where
  top : ∀ T : Finset (Fin m), T.Nonempty → X T →
    ∃! z, On (cofaces X T) (n+1) z ∧ RelCycle T z ∧ z ≠ 0
  other : ∀ T : Finset (Fin m), T.Nonempty → X T → ∀ i, i ≠ n+1 →
    ∀ z, On (cofaces X T) i z → RelCycle T z →
      ∃ w, On (cofaces X T) (i+1) w ∧ ∀ s, T ⊆ s → bd w s = z s

theorem links_of_local (h : LocalHomology X n) : HomologyLinks X n := by
  constructor
  · intro t nt xt i ci
    have u := h.top t nt xt
    rw [← ci] at u
    obtain ⟨a,⟨oa,ca,na⟩,un⟩ := u
    have nz : project t a ≠ 0 := by
      intro e
      apply na
      rw [← oa.ep,e]
      funext s; simp [extendBy]
    refine ⟨project t a,⟨oa.projected,rel_iff.mp ca,nz⟩,?_⟩
    rintro z ⟨oz,cz,nz'⟩
    have e := un (extendBy t z) ⟨oz.extended,rel_iff.mpr (by rwa [oz.pe]),
      fun eq => nz' (oz.pe.symm.trans ((congrArg (project t) eq).trans (project_zero t)))⟩
    exact oz.pe.symm.trans (congrArg (project t) e)
  · intro t nt xt i ci z oz cz
    obtain ⟨w,ow,ew⟩ := h.other t nt xt _ ci _ oz.extended (rel_iff.mpr (by rwa [oz.pe]))
    rw [show i + t.card + 1 = i+1+t.card by omega] at ow
    exact ⟨_,ow.projected,by rw [← project_bd,project_eq.mpr ew,oz.pe]⟩

theorem reduction (bridge : ∀ (n m : ℕ) (X : OMA.S_mo_354270.Complex m), 3 ≤ n →
    IsClosedManifold X n → LocalHomology X n) :
    (∀ (n a b : ℕ) (X : OMA.S_mo_354270.Complex a) (Y : OMA.S_mo_354270.Complex b), 1 ≤ n →
      IsClosedManifold X n → IsClosedManifold Y n →
      SkeletonIso X Y (n / 2 + 1) → Iso X Y) := by
  intro n a b x y _ hx hy sk
  by_cases hn : n ≤ 2
  · exact low_dimension hn hx.1 hy.1 sk
  exact of_homology hx.1 hy.1 (links_of_local (bridge n a x (by omega) hx))
    (links_of_local (bridge n b y (by omega) hy)) sk
end Reconstruction


open OMA.S_mo_354270 Finset
namespace Reconstruction
variable {m n q : ℕ} {X : OMA.S_mo_354270.Complex m}
    {T : Finset (Fin m)} {z w : Chain m}

def starAt (X : OMA.S_mo_354270.Complex m) (T : Finset (Fin m)) :
    OMA.S_mo_354270.Complex m := fun s => X (s ∪ T)

def rim (X : OMA.S_mo_354270.Complex m) (T : Finset (Fin m)) :
    OMA.S_mo_354270.Complex m := fun s => starAt X T s ∧ ¬ T ⊆ s

def Down (X : OMA.S_mo_354270.Complex m) := ∀ ⦃s t⦄, s ⊆ t → X t → X s

theorem On.mono {Y : OMA.S_mo_354270.Complex m} (h : On X q z)
    (g : ∀ s, X s → Y s) : On Y q z := fun s e => ⟨g _ (h s e).1,(h s e).2⟩

theorem On.boundary (h : On X (q+1) z) (d : Down X) : On X q (bd z) := by
  intro s e
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero e
  have ni : i ∉ s := fun g => hi (if_pos g)
  obtain ⟨a,b⟩ := h (insert i s) (by simpa [ni] using hi)
  rw [card_insert_of_notMem ni] at b
  exact ⟨d (subset_insert _ _) a,by omega⟩

theorem cone_fill (v : Fin m) (cv : ∀ s, X s → X (insert v s)) : Fills X q := by
  intro z hz cz
  refine ⟨liftV v z,?_,?_⟩
  · intro s e
    have hv : v ∈ s := by by_contra p; exact e (if_neg p)
    obtain ⟨a,b⟩ := hz (s.erase v) (by simpa [liftV,hv] using e)
    rw [← insert_erase hv,card_insert_of_notMem (notMem_erase _ _),b]
    exact ⟨cv _ a,rfl⟩
  funext s
  by_cases hv : v ∈ s
  · have f := congrFun cz (s.erase v)
    change (∑ i, if i ∈ s.erase v then 0 else z (insert i (s.erase v))) = 0 at f
    rw [← add_sum_erase _ _ (mem_univ v),if_neg (notMem_erase _ _),insert_erase hv] at f
    have g : bd (liftV v z) s = ∑ i ∈ univ.erase v,
        if i ∈ s.erase v then 0 else z (insert i (s.erase v)) := by
      rw [bd,← add_sum_erase _ _ (mem_univ v),if_pos hv,zero_add]
      apply sum_congr rfl
      intro i hi
      have ne := (mem_erase.mp hi).1
      simp [liftV,hv,ne,erase_insert_of_ne ne]
    rw [g]
    exact add_left_cancel (f.trans (congrFun (twice z) s).symm)
  simp only [bd,liftV,mem_insert,hv,or_false]
  rw [sum_eq_single v]
  · simp [hv]
  · intro i _ ni
    simp [Ne.symm ni]
  · simp

theorem star_down (p : PureComplex X n) : Down (starAt X T) :=
  fun _ _ h => p.2.2.1 _ _ (union_subset_union h Subset.rfl)

theorem rim_down (p : PureComplex X n) : Down (rim X T) :=
  fun _ _ h g => ⟨star_down p h g.1,fun e => g.2 (e.trans h)⟩

theorem star_fill (nt : T.Nonempty) : Fills (starAt X T) q := by
  obtain ⟨v,hv⟩ := nt
  apply cone_fill v
  intro s h
  simpa only [starAt,insert_union,insert_eq_of_mem (mem_union_right s hv)] using h

theorem On.inStar (h : On (cofaces X T) q z) : On (starAt X T) q z :=
  h.mono fun s g => by rw [starAt,union_eq_left.mpr g.1]; exact g.2

theorem On.rimBd (p : PureComplex X n) (h : On (cofaces X T) (q+1) z)
    (c : RelCycle T z) : On (rim X T) q (bd z) :=
  fun s e => ⟨⟨(h.inStar.boundary (star_down p) s e).1,fun g => e (c s g)⟩,
    (h.inStar.boundary (star_down p) s e).2⟩

theorem On.toCoface (h : On (starAt X T) q z) :
    On (cofaces X T) q (extendBy T (project T z)) := by
  intro s e
  have st : T ⊆ s := by by_contra p; exact e (if_neg p)
  have hd : Disjoint (s \ T) T := by simp [disjoint_left]
  obtain ⟨a,b⟩ := h s (by simpa only [extendBy,if_pos st,project,if_pos hd,
                                      sdiff_union_of_subset st] using e)
  rw [starAt,union_eq_left.mpr st] at a
  exact ⟨⟨st,a⟩,b⟩

theorem same_coface (T : Finset (Fin m)) (z : Chain m) :
    project T (extendBy T (project T z)) = project T z := by
  apply project_eq.mpr
  intro s st
  have hd : Disjoint (s \ T) T := by simp [disjoint_left]
  rw [extendBy,if_pos st,project,if_pos hd,sdiff_union_of_subset st]

theorem On.zeroAbove (p : PureComplex X n) (h : On (starAt X T) (n+2) z) : z = 0 := by
  funext s
  by_contra e
  obtain ⟨a,b⟩ := h s e
  have := bound p (p.2.2.1 _ _ subset_union_left a)
  omega

theorem top_inj (p : PureComplex X n) (nt : T.Nonempty)
    (h : On (starAt X T) (n+1) z) (g : On (starAt X T) (n+1) w) (e : bd z = bd w) :
    z = w := by
  obtain ⟨_,hw,ew⟩ := star_fill nt _ (h.add g) (by rw [bd_add,e,twice])
  rw [hw.zeroAbove p, show bd (0 : Chain m) = 0 by ext; simp [bd]] at ew
  exact add_left_cancel (ew.symm.trans (twice z).symm) |>.symm

theorem rim_size (p : PureComplex X n) {s} (h : rim X T s) : s.card ≤ n := by
  have lt : s ⊂ s ∪ T := ⟨subset_union_left,fun g => h.2 (Subset.trans subset_union_right g)⟩
  have := card_lt_card lt
  have := bound p h.1
  omega
end Reconstruction
open OMA.S_mo_354270 Finset Stacked Filter Topology
namespace Reconstruction
noncomputable section

structure Paired {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (a : A) (b : B) where
  f : A → B
  g : B → A
  fa : f a = b
  gb : g b = a
  left : ∀ᶠ x in 𝓝 a, ContinuousAt f x ∧ g (f x) = x
  right : ∀ᶠ y in 𝓝 b, ContinuousAt g y ∧ f (g y) = y

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {a : A} {b : B} {c : C}

def Paired.symm (e : Paired a b) : Paired b a :=
  ⟨e.g,e.f,e.gb,e.fa,e.right,e.left⟩

theorem Paired.tend (e : Paired a b) : Tendsto e.f (𝓝 a) (𝓝 b) :=
  by simpa only [e.fa] using e.left.self_of_nhds.1.tendsto

def Paired.trans (e : Paired a b) (d : Paired b c) : Paired a c where
  f := d.f ∘ e.f
  g := e.g ∘ d.g
  fa := by simp [e.fa,d.fa]
  gb := by simp [d.gb,e.gb]
  left := by
    filter_upwards [e.left,e.tend.eventually d.left] with x h k
    exact ⟨k.1.comp h.1,by simp [k.2,h.2]⟩
  right := by
    filter_upwards [d.right,d.symm.tend.eventually e.right] with y h k
    change ContinuousAt e.g (d.g y) ∧ e.f (e.g (d.g y)) = d.g y at k
    exact ⟨k.1.comp h.1,by simp [k.2,h.2]⟩

def Paired.chart (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] (a : A) :
    Paired a (0 : EuclideanSpace ℝ (Fin n)) := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) a
  have ha : a ∈ e.source := mem_chart_source _ _
  refine ⟨fun x => e x - e a,fun y => e.symm (y + e a),sub_self _,?_,?_,?_⟩
  · rw [zero_add,e.left_inv ha]
  · filter_upwards [e.open_source.mem_nhds ha] with x hx
    exact ⟨(e.continuousAt hx).sub continuousAt_const,by rw [sub_add_cancel,e.left_inv hx]⟩
  · have ct : Continuous (fun y => y + e a) := continuous_id.add continuous_const
    filter_upwards [(ct.isOpen_preimage _ e.open_target).mem_nhds
      (show 0 + e a ∈ e.target by rw [zero_add]; exact e.map_source ha)] with y hy
    change y + e a ∈ e.target at hy
    exact ⟨(e.symm.continuousAt hy).comp (f := fun y => y + e a) (x := y) ct.continuousAt,by rw [e.right_inv hy,add_sub_cancel_right]⟩

def restrictNear {s : Set B} (b : s) (f : A → B) (x : A) : s :=
  open scoped Classical in if h : f x ∈ s then ⟨f x,h⟩ else b

omit [TopologicalSpace A] [TopologicalSpace B] in
theorem restrictNear_eq {s : Set B} (b : s) (f : A → B) (x : A) (hx : f x ∈ s) :
    (restrictNear b f x).val = f x := by simp [restrictNear,hx]

theorem restrictNear_cont {s : Set B} (b : s) (f : A → B) (cf : Continuous f)
    (h : ∀ᶠ x in 𝓝 a, f x ∈ s) :
    ∀ᶠ x in 𝓝 a, ContinuousAt (restrictNear b f) x ∧ (restrictNear b f x).val = f x := by
  filter_upwards [eventually_eventually_nhds.mpr h] with x hx
  refine ⟨?_,restrictNear_eq _ _ _ hx.self_of_nhds⟩
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact cf.continuousAt.congr (hx.mono fun y hy => (restrictNear_eq b f y hy).symm)
end
end Reconstruction

open OMA.S_mo_354270 Finset
namespace Reconstruction
variable {m n q : ℕ} {X : OMA.S_mo_354270.Complex m}
    {T : Finset (Fin m)} {z : Chain m}

structure Spherical (X : OMA.S_mo_354270.Complex m) (n : ℕ) : Prop where
  top : UniqueTop X n
  other : ∀ q, q ≠ n → Fills X q

theorem On.rimStar (h : On (rim X T) q z) : On (starAt X T) q z :=
  h.mono fun _ g => g.1

theorem On.rimOff (h : On (rim X T) q z) : project T z = 0 := by
  rw [← project_zero T, project_eq]
  exact fun s g => by by_contra e; exact (h s e).1.2 g

theorem relative_of_rim (p : PureComplex X n)
    (h : ∀ T, T.Nonempty → X T → Spherical (rim X T) n) : LocalHomology X n := by
  constructor
  · intro T nt ht
    obtain ⟨z,⟨hz,cz,nz⟩,un⟩ := (h _ nt ht).top
    obtain ⟨w,hw,ew⟩ := star_fill nt _ hz.rimStar cz
    have sw : On (cofaces X T) (n+1) w := by
      intro s e
      obtain ⟨a,b⟩ := hw s e
      have st : T ⊆ s := by
        by_contra g
        have := rim_size p (T := T) (s := s) ⟨a,g⟩
        omega
      rw [starAt,union_eq_left.mpr st] at a
      exact ⟨⟨st,a⟩,b⟩
    have zero : bd (0 : Chain m) = 0 := by ext; simp [bd]
    refine ⟨w,⟨sw,rel_iff.mpr ?_,fun e => nz (ew.symm.trans (by rw [e,zero]))⟩,?_⟩
    · rw [← project_bd,ew,hz.rimOff]
    rintro u ⟨hu,cu,nu⟩
    apply top_inj p nt hu.inStar hw
    rw [ew]
    exact un _ ⟨hu.rimBd p cu,bd_bd _, fun e =>
      nu (top_inj p nt hu.inStar (fun _ g => (g rfl).elim) (e.trans zero.symm))⟩
  intro T nt ht i ne z hz cz
  cases i with
  | zero =>
    have ez : z = 0 := by
      funext s
      by_contra e
      obtain ⟨⟨a,_⟩,b⟩ := hz s e
      exact (card_pos.mpr (nt.mono a)).ne' b
    exact ⟨0,fun _ g => (g rfl).elim,by simp [ez,bd]⟩
  | succ q =>
    obtain ⟨b,hb,eb⟩ := (h _ nt ht).other q (by omega) _ (hz.rimBd p cz) (bd_bd _)
    obtain ⟨w,hw,ew⟩ := star_fill nt _ (hz.inStar.add hb.rimStar) (by rw [bd_add,eb,twice])
    refine ⟨_,hw.toCoface, project_eq.mp ?_⟩
    rw [project_bd,same_coface,← project_bd,ew]
    apply project_eq.mpr
    intro s st
    have zero : b s = 0 := by by_contra e; exact (hb s e).1.2 st
    simp [zero]
end Reconstruction

open OMA.S_mo_354270 Finset Stacked Filter Topology
namespace Reconstruction
noncomputable section
variable {m n : ℕ} {X : OMA.S_mo_354270.Complex m}
    {T : Finset (Fin m)} (nt : T.Nonempty)

def maskT (T : Finset (Fin m)) (r : ℝ) (i : Fin m) := if i ∈ T then r else 0

theorem mask_sum (T : Finset (Fin m)) (r : ℝ) : ∑ i, maskT T r i = T.card * r := by
  simp [maskT]

theorem mask_cont (T : Finset (Fin m)) : Continuous (maskT T) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ T <;> simp [maskT,h] <;> fun_prop

def flatten (nt : T.Nonempty) (x : Fin m → ℝ) := x - maskT T (low nt x)
def inflate (T : Finset (Fin m)) (y : Fin m → ℝ) :=
  y + maskT T ((1 - ∑ i, y i) / T.card)

theorem flat_cont : Continuous (flatten nt) :=
  continuous_id.sub ((mask_cont _).comp (low_cont nt))

theorem infl_cont (T : Finset (Fin m)) : Continuous (inflate T) :=
  continuous_id.add ((mask_cont _).comp ((continuous_const.sub
    (continuous_finsetSum _ fun i _ => continuous_apply i)).div_const _))

include nt in
theorem infl_sum (y : Fin m → ℝ) : ∑ i, inflate T y i = 1 := by
  have h : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr nt).ne'
  simp only [inflate,Pi.add_apply,sum_add_distrib,mask_sum,mul_div_cancel₀ _ h]
  ring

theorem infl_flat {x : Fin m → ℝ} (hx : ∑ i, x i = 1) :
    inflate T (flatten nt x) = x := by
  have h : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr nt).ne'
  unfold inflate flatten
  simp only [Pi.sub_apply,sum_sub_distrib,hx,mask_sum,sub_sub_cancel,mul_div_cancel_left₀ _ h,
    sub_add_cancel]

theorem flat_infl {y : Fin m → ℝ} (hy : cone (rim X T) y) :
    flatten nt (inflate T y) = y := by
  obtain ⟨i,hi,hz⟩ := Stacked.missing hy.2.2
  have zi : y i = 0 := by simpa [mem_supp] using hz
  have e : low nt (inflate T y) = (1 - ∑ j, y j) / T.card := by
    apply low_eq
    · intro j hj
      simp [inflate,maskT,hj,hy.1 j]
    · exact ⟨i,hi,by simp [inflate,maskT,hi,zi]⟩
  rw [flatten,e]
  exact add_sub_cancel_right _ _

theorem flat_into (p : PureComplex X n) {x : Fin m → ℝ} (hx : x ∈ realization X)
    (st : T ⊆ supp x) : cone (rim X T) (flatten nt x) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ T
    · simpa [flatten,maskT,hi] using low_le nt x hi
    simpa [flatten,maskT,hi] using hx.1 i
  · apply p.2.2.1 _ (supp x) _ hx.2.2
    apply union_subset _ st
    intro i hi
    by_cases h : i ∈ T
    · exact st h
    simpa [mem_supp,flatten,maskT,h] using hi
  obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' nt x
  intro g
  exact mem_supp.mp (g hi) (by simp [flatten,maskT,hi,show low nt x = _ from e])

include nt in
theorem infl_into (p : PureComplex X n) {y : Fin m → ℝ} (hy : cone (rim X T) y)
    (sm : ∑ i, y i < 1) : inflate T y ∈ realization X := by
  refine ⟨?_,infl_sum nt y, p.2.2.1 _ _ ?_ hy.2.1⟩
  · intro i
    apply add_nonneg (hy.1 i)
    unfold maskT
    split
    · exact div_nonneg (sub_nonneg.mpr sm.le) (Nat.cast_nonneg _)
    exact le_rfl
  intro i hi
  by_cases h : i ∈ T
  · exact mem_union_right _ h
  change i ∈ supp (inflate T y) at hi
  exact mem_union_left _ (by simpa [mem_supp,inflate,maskT,h] using hi)

end
end Reconstruction

open OMA.S_mo_354270 Finset Stacked Filter Topology
namespace Reconstruction
noncomputable section
variable {m n : ℕ} {X : OMA.S_mo_354270.Complex m} {T : Finset (Fin m)}

abbrev Con (X : OMA.S_mo_354270.Complex m) := {x // cone X x}

def tip (h : X ∅) : Con X := ⟨0,fun _ => le_rfl, by simpa [supp]⟩

theorem rim_empty (nt : T.Nonempty) (ht : X T) : rim X T ∅ := by
  refine ⟨by simpa [starAt],?_⟩
  exact fun h => (nt.mono h).ne_empty rfl

def pairTip (nt : T.Nonempty) (ht : X T) (p : PureComplex X n) :
    Paired (tip (rim_empty nt ht)) (⟨inflate T 0,infl_into nt p
      (tip (rim_empty nt ht)).property (by simp)⟩ : ↥(realization X)) := by
  let a := tip (rim_empty nt ht)
  let b : ↥(realization X) := ⟨inflate T 0,infl_into nt p a.property (by simp)⟩
  let f := fun x : Con (rim X T) => inflate T x.val
  let g := fun y : ↥(realization X) => flatten nt y.val
  have cf : Continuous f := (infl_cont T).comp continuous_subtype_val
  have cg : Continuous g := (flat_cont nt).comp continuous_subtype_val
  have hf : ∀ᶠ x in 𝓝 a, f x ∈ realization X := by
    have c : Continuous (fun x : Con (rim X T) => ∑ i, x.val i) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds
      (show ∑ i, a.val i < 1 by simp [a,tip]))] with x hx
    exact infl_into nt p x.property hx
  have hg : ∀ᶠ y in 𝓝 b, cone (rim X T) (g y) := by
    have pos : ∀ᶠ y in 𝓝 b, ∀ i : ↥T, 0 < y.val i.val := by
      apply eventually_all.mpr
      intro i
      have c : Continuous (fun y : ↥(realization X) => y.val i.val) :=
        (continuous_apply _).comp continuous_subtype_val
      have h : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr nt
      exact c.continuousAt.eventually (lt_mem_nhds
        (show 0 < b.val i.val by simp [b,inflate,maskT,i.property,h]))
    filter_upwards [pos] with y hy
    exact flat_into nt p y.property fun i hi => mem_supp.mpr (hy ⟨i,hi⟩).ne'
  have f' := restrictNear_cont b f cf hf
  have g' := restrictNear_cont a g cg hg
  change Paired a b
  have fa : restrictNear b f a = b := Subtype.ext f'.self_of_nhds.2
  have gb : restrictNear a g b = a := Subtype.ext
    (g'.self_of_nhds.2.trans (flat_infl nt a.property))
  refine ⟨_,_,fa,gb,?_,?_⟩
  · have tf : Tendsto (restrictNear b f) (𝓝 a) (𝓝 b) := by
      simpa only [fa] using f'.self_of_nhds.1.tendsto
    filter_upwards [f',tf.eventually g'] with x u v
    refine ⟨u.1,Subtype.ext (v.2.trans ?_)⟩
    unfold g
    rw [u.2]
    exact flat_infl nt x.property
  · have tg : Tendsto (restrictNear a g) (𝓝 b) (𝓝 a) := by
      simpa only [gb] using g'.self_of_nhds.1.tendsto
    filter_upwards [g',tg.eventually f'] with y u v
    refine ⟨u.1,Subtype.ext (v.2.trans ?_)⟩
    unfold f
    rw [u.2]
    exact infl_flat nt y.property.2.1

def euclideanTip (nt : T.Nonempty) (ht : X T) (h : IsClosedManifold X n) :
    Paired (tip (rim_empty nt ht)) (0 : EuclideanSpace ℝ (Fin n)) :=
  letI := h.2.2.some
  (pairTip nt ht h.1).trans (Paired.chart n _)
end
end Reconstruction
open OMA.S_mo_354270 Finset Stacked Filter Topology
namespace Reconstruction
noncomputable section
variable {n : ℕ}

def border (n : ℕ) : OMA.S_mo_354270.Complex (n+1) := fun s => ¬ univ ⊆ s

theorem border_empty (n : ℕ) : border n ∅ :=
  fun h => notMem_empty 0 (h (mem_univ _))

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

def pad (x : Euc n) : Fin (n+1) → ℝ := Fin.cons 0 (fun i => x i)

theorem pad_cont (n : ℕ) : Continuous (pad (n := n)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => simp only [pad,Fin.cons_zero]; exact continuous_const
  | succ i =>
    simp only [pad,Fin.cons_succ]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

def toBorder (x : Euc n) : Con (border n) := by
  let h : (univ : Finset (Fin (n+1))).Nonempty := univ_nonempty
  refine ⟨fun i => pad x i - low h (pad x),fun i => sub_nonneg.mpr (low_le _ _ (mem_univ i)),?_⟩
  obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' h (pad x)
  intro sub
  exact mem_supp.mp (sub hi) (sub_eq_zero.mpr e.symm)

def fromBorder (y : Con (border n)) : Euc n := WithLp.toLp 2 (fun i => y.val i.succ - y.val 0)

theorem from_to (x : Euc n) : fromBorder (toBorder x) = x := by
  ext i
  simp [fromBorder,toBorder,pad]

theorem to_from (y : Con (border n)) : toBorder (fromBorder y) = y := by
  have e (i) : pad (fromBorder y) i = y.val i - y.val 0 := by
    cases i using Fin.cases <;> simp [pad,fromBorder]
  have hl : low univ_nonempty (pad (fromBorder y)) = -y.val 0 := by
    obtain ⟨i,hi,ni⟩ := Stacked.missing y.property.2
    have z : y.val i = 0 := by simpa [mem_supp] using ni
    exact low_eq _ _ (fun j _ => by rw [e]; linarith [y.property.1 j])
      ⟨i,hi,by rw [e,z,zero_sub]⟩
  apply Subtype.ext
  funext i
  change pad _ i - low _ (pad _) = _
  rw [hl,e]
  ring

def borderPair (n : ℕ) : Paired (0 : Euc n) (tip (border_empty n)) := by
  have z : fromBorder (tip (border_empty n)) = 0 := by
    ext i
    simp [fromBorder,tip]
  have ct : Continuous (toBorder (n := n)) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => ((continuous_apply _).comp (pad_cont n)).sub
      ((low_cont _).comp (pad_cont n))
  have cf : Continuous (fromBorder (n := n)) := by
    apply (PiLp.continuous_toLp _ _).comp
    exact continuous_pi fun i => (((continuous_apply _).comp continuous_subtype_val).sub
      ((continuous_apply _).comp continuous_subtype_val))
  refine ⟨toBorder,fromBorder,?_,z,Eventually.of_forall fun x => ⟨ct.continuousAt,from_to x⟩,
    Eventually.of_forall fun y => ⟨cf.continuousAt,to_from y⟩⟩
  rw [← z,to_from]
end
end Reconstruction
open OMA.S_mo_354270 Finset Stacked Filter Topology
namespace Reconstruction
noncomputable section
variable {m n : ℕ} {X : OMA.S_mo_354270.Complex m} {Y : OMA.S_mo_354270.Complex n}
abbrev Realize (X : OMA.S_mo_354270.Complex m) := ↥(realization X)
def mass (x : Con X) := ∑ i, x.val i
theorem mass_cont (X : OMA.S_mo_354270.Complex m) : Continuous (mass (X := X)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val

theorem scaled {x : Fin m → ℝ} (h : cone X x) {r : ℝ} (hr : 0 < r) : cone X (r • x) := by
  have e : supp (r • x) = supp x := by ext; simp [mem_supp,hr.ne']
  exact ⟨fun i => mul_nonneg hr.le (h.1 i),e.symm ▸ h.2⟩

def ray (x : Realize X) (r : ℝ) (hr : 0 < r) : Con X :=
  ⟨r • x.val,scaled (X := X) ⟨x.property.1,x.property.2.2⟩ hr⟩

theorem mass_ray (x : Realize X) (r : ℝ) (hr : 0 < r) : mass (ray x r hr) = r := by
  simp only [mass,ray,Pi.smul_apply,smul_eq_mul,← mul_sum,x.property.2.1,mul_one]

def direction (x : Con X) (hx : 0 < mass x) : Realize X :=
  ⟨(mass x)⁻¹ • x.val, (scaled x.property (inv_pos.mpr hx)).1, by
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact inv_mul_cancel₀ hx.ne', (scaled x.property (inv_pos.mpr hx)).2⟩

theorem ray_direction (x : Con X) (hx : 0 < mass x) :
    ray (direction x hx) (mass x) hx = x :=
  Subtype.ext (smul_inv_smul₀ hx.ne' _)

theorem direction_ray (x : Realize X) (r : ℝ) (hr : 0 < r) (h) :
    direction (ray x r hr) h = x := by
  apply Subtype.ext
  change (mass (ray x r hr))⁻¹ • r • x.val = x.val
  rw [mass_ray,inv_smul_smul₀ hr.ne']

variable {A : Type} [TopologicalSpace A]

theorem ray_cont {f : A → Realize X} {r : A → ℝ} (cf : Continuous f) (cr : Continuous r)
    (h : ∀ a, 0 < r a) : Continuous fun a => ray (f a) (r a) (h a) :=
  (cr.smul (continuous_subtype_val.comp cf)).subtype_mk _

theorem direction_cont {f : A → Con X} (cf : Continuous f) (h : ∀ a, 0 < mass (f a)) :
    Continuous fun a => direction (f a) (h a) :=
  ((((mass_cont _).comp cf).inv₀ fun a => (h a).ne').smul
    (continuous_subtype_val.comp cf)).subtype_mk _

theorem mass_pos {h : X ∅} {x : Con X} (ne : x ≠ tip h) : 0 < mass x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun e => ne (Subtype.ext e))
  exact sum_pos' (fun j _ => x.property.1 j)
    ⟨i,mem_univ _,lt_of_le_of_ne (x.property.1 i) (Ne.symm hi)⟩

theorem small_mass {h : X ∅} {P : Con X → Prop} (hp : ∀ᶠ x in 𝓝 (tip h), P x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Con X, mass x ≤ r → P x := by
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨ε/2,half_pos he, fun x hx => hε ?_⟩
  change dist x.val 0 < ε
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos he).le).mpr ?_) (half_lt_self he)
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (x.property.1 i)]
  exact le_trans (single_le_sum (f := x.val) (fun j _ => x.property.1 j) (mem_univ i)) hx

variable {h : X ∅} {k : Y ∅}
theorem Paired.small (e : Paired (tip h) (tip k)) {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Con X, 0 < mass x → mass x ≤ r →
      ContinuousAt e.f x ∧ e.g (e.f x) = x ∧ 0 < mass (e.f x) ∧ mass (e.f x) ≤ b := by
  have z : mass (tip k) < b := by simpa [mass,tip]
  obtain ⟨r,hr,u⟩ := small_mass (e.left.and (e.tend.eventually
    ((mass_cont Y).continuousAt.eventually (gt_mem_nhds z))))
  refine ⟨r,hr,fun x pos hx => ⟨(u x hx).1.1,(u x hx).1.2,mass_pos (h := k) ?_,
    le_of_lt (u x hx).2⟩⟩
  intro eq
  have ex := (u x hx).1.2.symm.trans ((congrArg e.g eq).trans e.gb)
  simp [ex,mass,tip] at pos
end
end Reconstruction
open OMA.S_mo_354270 Finset Stacked Filter Topology
namespace Reconstruction
noncomputable section
variable {m n : ℕ} {X : OMA.S_mo_354270.Complex m} {Y : OMA.S_mo_354270.Complex n}

def Dominated (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :=
  ∃ (f : A → B) (g : B → A) (H : unitInterval × A → A),
  Continuous f ∧ Continuous g ∧ Continuous H ∧
  (∀ x, H (0,x) = x) ∧ (∀ x, H (1,x) = g (f x))

theorem Paired.dom {h : X ∅} {k : Y ∅} (e : Paired (tip h) (tip k)) :
    Dominated (Realize X) (Realize Y) := by
  obtain ⟨b,hb,B⟩ := e.symm.small zero_lt_one
  obtain ⟨a,ha,A⟩ := e.small hb
  let u := fun x : Realize X => e.f (ray x a ha)
  have au (x : Realize X) := A (ray x a ha) (by rwa [mass_ray]) (mass_ray _ _ _).le
  have pu (x) : 0 < mass (u x) := (au x).2.2.1
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x =>
    (au x).1.comp (f := fun y => ray y a ha)
      (ray_cont continuous_id continuous_const (fun _ => ha)).continuousAt
  let f := fun x => direction (u x) (pu x)
  have cf : Continuous f := direction_cont cu pu
  have bv (y : Realize Y) := B (ray y b hb) (by rwa [mass_ray]) (mass_ray _ _ _).le
  have pv (y) : 0 < mass (e.g (ray y b hb)) := (bv y).2.2.1
  let g := fun y => direction (e.g (ray y b hb)) (pv y)
  have cg : Continuous g := by
    apply direction_cont _ pv
    exact continuous_iff_continuousAt.mpr fun y =>
      (show ContinuousAt e.g (ray y b hb) from (bv y).1).comp (f := fun z => ray z b hb)
        (ray_cont continuous_id continuous_const (fun _ => hb)).continuousAt
  let r := fun z : unitInterval × Realize X =>
    (1 - z.1.val) * mass (u z.2) + z.1.val * b
  have cr : Continuous r := by
    have cm := (mass_cont _).comp cu
    unfold r
    have c : Continuous (fun z : unitInterval × Realize X => z.1.val) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub c).mul (cm.comp continuous_snd)).add (c.mul continuous_const)
  have pr (z) : 0 < r z ∧ r z ≤ b := by
    have p := pu z.2
    have q : mass (u z.2) ≤ b := (au z.2).2.2.2
    unfold r
    constructor
    · nlinarith [z.1.property.1]
    nlinarith [z.1.property.2]
  let w := fun z => ray (f z.2) (r z) (pr z).1
  have cw : Continuous w := ray_cont (cf.comp continuous_snd) cr (fun z => (pr z).1)
  have bw (z) := B (w z) (by rw [show mass (w z) = r z from mass_ray _ _ _]; exact (pr z).1)
    ((mass_ray _ _ _).le.trans (pr z).2)
  have pw (z) : 0 < mass (e.g (w z)) := (bw z).2.2.1
  have cgw : Continuous (e.g ∘ w) := continuous_iff_continuousAt.mpr fun z =>
    (show ContinuousAt e.g (w z) from (bw z).1).comp cw.continuousAt
  refine ⟨f,g,_,cf,cg,direction_cont cgw pw,?_,?_⟩
  · intro x
    have e0 : w (0,x) = u x := by
      have er : r (0,x) = mass (u x) := by simp [r]
      apply Subtype.ext
      change r (0,x) • (f x).val = (u x).val
      rw [er]
      exact congrArg Subtype.val (ray_direction (u x) (pu x))
    have j : (e.g ∘ w) (0,x) = ray x a ha := by rw [Function.comp_apply,e0]; exact (au x).2.1
    generalize_proofs h0
    revert h0; rw [j]; exact direction_ray _ _ _
  intro x
  have e1 : w (1,x) = ray (f x) b hb := by
    apply Subtype.ext
    change r (1,x) • (f x).val = b • (f x).val
    simp [r]
  simp only [Function.comp_apply,e1]
  rfl
end
end Reconstruction


open OMA.S_mo_354270 Finset
namespace Reconstruction
noncomputable section
abbrev Kx := OMA.S_mo_354270.Complex
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Op (m n : ℕ) := Chain m →+ Chain n
variable {m n b q : ℕ} {X : Kx m} {Y : Kx n} {Z : Kx b} {z : Chain m}
def cell (s : Face m) : Chain m := fun t => if s = t then 1 else 0

theorem cell_on {s : Face m} (h : X s) : On X s.card (cell s) := by
  intro t e
  by_cases g : s = t
  · subst t; exact ⟨h,rfl⟩
  exact (e (if_neg g)).elim

theorem cell_ne (s : Face m) : cell s ≠ 0 :=
  fun e => by simpa [cell] using congrFun e s

theorem bd_empty : bd (cell (∅ : Face m)) = 0 := by
  have h (i : Fin m) (s : Face m) : ∅ ≠ insert i s := (insert_nonempty i s).ne_empty.symm
  ext; simp [bd,cell,h]

theorem bd_zero : bd (0 : Chain m) = 0 := by ext; simp [bd]

def extendOp (f : Face m → Chain n) : Op m n where
  toFun z := ∑ s, z s • f s
  map_zero' := by simp
  map_add' := by intros; simp [add_smul,sum_add_distrib]

theorem extend_cell (f : Face m → Chain n) (s : Face m) : extendOp f (cell s) = f s := by
  change (∑ t, cell s t • f t) = f s
  simp [cell,ite_smul]

theorem On.induct {P : Chain m → Prop} (h : On X q z) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u+v))
    (one : ∀ s, X s → s.card = q → P (cell s)) : P z := by
  have e : ∑ s, z s • cell s = z := by
    funext t
    simp [Finset.sum_apply,cell]
  rw [← e]
  suffices ∀ F : Finset (Face m), P (∑ s ∈ F, z s • cell s) from this _
  intro F
  induction F using Finset.induction_on with
  | empty => simpa
  | @insert s F hs ih =>
    rw [sum_insert hs]
    apply add _ _ _ ih
    by_cases g : z s = 0
    · simpa [g]
    have eq := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) (z s) g
    rw [eq,one_smul]
    exact one _ (h s g).1 (h s g).2

theorem On.map {r : ℕ} (h : On X q z) {f : Op m n}
    (a : ∀ s, X s → s.card = q → On Y r (f (cell s))) : On Y r (f z) := by
  apply h.induct (P := fun w => On Y r (f w)) _ _ a
  · rw [map_zero]; exact fun _ e => (e rfl).elim
  · intro u v hu hv; rw [map_add]; exact hu.add hv

structure Morph (X : Kx m) (Y : Kx n) where
  op : Op m n
  unit : op (cell ∅) = cell ∅
  onC : ∀ {q z}, On X q z → On Y q (op z)
  comm : ∀ {q z}, On X q z → bd (op z) = op (bd z)

def Morph.idC (X : Kx m) : Morph X X := ⟨AddMonoidHom.id _,rfl,fun h => h,fun _ => rfl⟩
def Morph.thenC (f : Morph X Y) (g : Morph Y Z) : Morph X Z where
  op := g.op.comp f.op
  unit := by simp [f.unit,g.unit]
  onC h := g.onC (f.onC h)
  comm h := (g.comm (f.onC h)).trans (congrArg g.op (f.comm h))

def SameH (f g : Morph X Y) := ∀ ⦃q z⦄, On X q z → bd z = 0 →
    ∃ w, On Y (q+1) w ∧ bd w = f.op z + g.op z

theorem SameH.symm {f g : Morph X Y} (h : SameH f g) : SameH g f := by
  intro q z hz cz; rw [add_comm (g.op z)]; exact h hz cz

theorem SameH.trans {f g k : Morph X Y} (h : SameH f g) (u : SameH g k) : SameH f k := by
  intro q z hz cz
  obtain ⟨a,ha,ea⟩ := h hz cz
  obtain ⟨b,hb,eb⟩ := u hz cz
  exact ⟨_,ha.add hb,by rw [bd_add,ea,eb,add_assoc,← add_assoc (g.op z),twice,zero_add]⟩

theorem SameH.pre {f g : Morph Y Z} (h : SameH f g) (k : Morph X Y) :
    SameH (k.thenC f) (k.thenC g) := by
  intro q z hz cz; exact h (k.onC hz) (by rw [k.comm hz,cz,map_zero])

theorem SameH.post {f g : Morph X Y} (h : SameH f g) (k : Morph Y Z) :
    SameH (f.thenC k) (g.thenC k) := by
  intro q z hz cz
  obtain ⟨a,ha,ea⟩ := h hz cz
  exact ⟨_,k.onC ha,by rw [k.comm ha,ea,map_add]; rfl⟩

def Acyclic (X : Kx m) := ∀ q, Fills X q
def Simplex (s : Face m) : Kx m := fun t => t ⊆ s

theorem simplex_acyclic {s : Face m} (h : s.Nonempty) : Acyclic (Simplex s) := by
  obtain ⟨i,hi⟩ := h
  exact fun _ => cone_fill i (fun _ => insert_subset hi)

end
end Reconstruction
open OMA.S_mo_354270 Finset
namespace Reconstruction
noncomputable section
variable {m n b q d : ℕ} {X : Kx m} {Y : Kx n} {C : Face m → Kx n} {f u : Op m n}

structure Carrier (X : Kx m) (Y : Kx n) (C : Face m → Kx n) : Prop where
  down : Down X
  emp : X ∅
  bot : C ∅ ∅
  mono : ∀ ⦃s t⦄, s ⊆ t → X t → ∀ ⦃r⦄, C s r → C t r
  into : ∀ ⦃s⦄, X s → ∀ ⦃r⦄, C s r → Y r
  ac : ∀ ⦃s⦄, X s → s.Nonempty → Acyclic (C s)

def Carries (C : Face m → Kx n) (f : Morph X Y) :=
  ∀ ⦃s⦄, X s → On (C s) s.card (f.op (cell s))

def GoodUp (X : Kx m) (C : Face m → Kx n) (d q : ℕ) (f u : Op m n) :=
  ∀ ⦃s⦄, X s → s.card ≤ q → On (C s) (s.card+d) (f (cell s)) ∧
    bd (f (cell s)) = f (bd (cell s)) + u (cell s)

theorem GoodUp.eqn (h : GoodUp X C d q f u) {i z} (hz : On X i z) (hi : i ≤ q) :
    bd (f z) = f (bd z) + u z := by
  apply hz.induct (P := fun w => bd (f w) = f (bd w) + u w)
  · simp [bd_zero]
  · intro a b ha hb
    rw [map_add,bd_add,ha,hb,bd_add,map_add,map_add]
    ac_rfl
  intro s hs cs
  exact (h hs (cs ▸ hi)).2

theorem Carrier.solve (h : Carrier X Y C) (d : ℕ) (u : Op m n)
    (cu : ∀ ⦃s⦄, X s → bd (u (cell s)) = u (bd (cell s)))
    (ou : ∀ ⦃s⦄, X s → s.card = q+1 → On (C s) (q+d) (u (cell s)))
    (a : Chain n) (base : ∃ f, GoodUp X C d q f u ∧ f (cell ∅) = a) :
    ∃ f, GoodUp X C d (q+1) f u ∧ f (cell ∅) = a := by
  classical
  obtain ⟨f,hf,ef⟩ := base
  have step (s : Face m) (hs : X s) (cs : s.card = q+1) :
      ∃ w, On (C s) (s.card+d) w ∧ bd w = f (bd (cell s)) + u (cell s) := by
    have hz := cell_on hs
    have hh : On (Simplex s) s.card (cell s) := cell_on (show Simplex s s from Subset.rfl)
    rw [cs] at hz hh
    have hb := hz.boundary h.down
    have sub := hh.boundary (fun _ _ p r => Subset.trans p r)
    have onf : On (C s) (q+d) (f (bd (cell s))) := by
      apply sub.map
      intro t ht ct
      rw [← ct]
      exact (hf (h.down ht hs) ct.le).1.mono fun _ r => h.mono ht hs r
    rw [cs,show q+1+d = q+d+1 by omega]
    apply h.ac hs (card_pos.mp (by omega)) _ _ (onf.add (ou hs cs))
    rw [bd_add,hf.eqn hb le_rfl,cu hs,bd_bd,map_zero,zero_add,twice]
  let g := fun s : Face m => if hs : X s ∧ s.card = q+1 then
    (step s hs.1 hs.2).choose else f (cell s)
  have prev (i) (z) (hz : On X i z) (hi : i ≤ q) : extendOp g z = f z := by
    apply hz.induct (P := fun w => extendOp g w = f w)
    · simp
    · intro a b ha hb; rw [map_add,map_add,ha,hb]
    intro s hs cs
    rw [extend_cell]
    exact dif_neg (show ¬ (X s ∧ s.card = q+1) by omega)
  refine ⟨extendOp g,?_,(prev _ _ (cell_on h.emp) (by simp)).trans ef⟩
  intro s hs cs
  rw [extend_cell]
  have eq : extendOp g (bd (cell s)) = f (bd (cell s)) := by
    rcases s.eq_empty_or_nonempty with rfl | ne
    · simp [bd_empty]
    have sz := card_pos.mpr ne
    have hz := cell_on hs
    rw [show s.card = (s.card - 1)+1 by omega] at hz
    exact prev _ _ (hz.boundary h.down) (by omega)
  rw [eq]
  by_cases b : s.card = q+1
  · simp only [g,dif_pos (And.intro hs b)]
    exact (step s hs b).choose_spec
  simp only [g,b, and_false,dif_neg,not_false_eq_true]
  exact hf hs (by omega)

theorem Carrier.all (h : Carrier X Y C) (d : ℕ) (u : Op m n)
    (cu : ∀ ⦃s⦄, X s → bd (u (cell s)) = u (bd (cell s)))
    (ou : ∀ ⦃q s⦄, X s → s.card = q+1 → On (C s) (q+d) (u (cell s)))
    (a : Chain n) (oa : On (C ∅) d a) (ca : bd a = u (cell ∅)) (q : ℕ) :
    ∃ f, GoodUp X C d q f u ∧ f (cell ∅) = a := by
  induction q with
  | succ q ih => exact h.solve d u cu (fun _ x e => ou x e) a ih
  | zero =>
    refine ⟨extendOp (fun _ => a),?_,extend_cell _ _⟩
    intro s _ cs
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero cs)
    subst s
    simp only [extend_cell,card_empty,zero_add,bd_empty,map_zero,ca,and_true]
    exact oa

theorem Carrier.build (h : Carrier X Y C) : ∃ f : Morph X Y, Carries C f := by
  obtain ⟨f,g,a⟩ := h.all 0 0 (by intros; exact bd_zero)
    (fun _ _ _ _ _ e => (e rfl).elim) (cell ∅) (cell_on h.bot) bd_empty m
  have k : ∀ ⦃s⦄, X s → On (C s) s.card (f (cell s)) :=
    fun s hs => (g hs (by simpa using card_le_univ s)).1
  refine ⟨⟨f,a,?_,?_⟩,k⟩
  · intro q z hz
    apply hz.map
    intro s hs cs
    rw [← cs]
    exact (k hs).mono fun _ r => h.into hs r
  intro q z hz
  apply hz.induct (P := fun w => bd (f w) = f (bd w))
  · simp [bd_zero]
  · intro a b ha hb; rw [map_add,bd_add,ha,hb,bd_add,map_add]
  intro s hs _
  simpa using (g hs (by simpa using card_le_univ s)).2

theorem Carrier.compare (h : Carrier X Y C) {f g : Morph X Y}
    (a : Carries C f) (b : Carries C g) : SameH f g := by
  intro q z hz cz
  obtain ⟨w,u,_⟩ := h.all 1 (f.op + g.op)
    (fun s hs => by simp [bd_add,f.comm (cell_on hs),g.comm (cell_on hs)])
    (fun i s hs cs => by rw [← cs]; exact (a hs).add (b hs)) 0
    (fun _ e => (e rfl).elim) (by simp [bd_zero,f.unit,g.unit,twice]) q
  refine ⟨w z,hz.map ?_,by rw [u.eqn hz le_rfl,cz,map_zero,zero_add]; rfl⟩
  intro s hs cs
  rw [← cs]
  exact (u hs cs.le).1.mono fun _ r => h.into hs r
end
end Reconstruction
open OMA.S_mo_354270 Finset
namespace Reconstruction
noncomputable section
variable {m n b : ℕ} {X : Kx m} {Y : Kx n} {Z : Kx b}

structure Valid (X : Kx m) : Prop where
  emp : X ∅
  down : Down X

def Maps (X : Kx m) (Y : Kx n) (f : Fin m → Fin n) :=
  ∀ ⦃s⦄, X s → Y (s.image f)

def Over (f : Morph X Y) (p : Fin m → Fin n) := Carries (fun s => Simplex (s.image p)) f

theorem box_carrier (a : Valid X) (b : Valid Y) (D : Face m → Face n)
    (mono : ∀ ⦃s t⦄, s ⊆ t → D s ⊆ D t) (into : ∀ ⦃s⦄, X s → Y (D s))
    (ne : ∀ ⦃s⦄, s.Nonempty → (D s).Nonempty) :
    Carrier X Y (fun s => Simplex (D s)) :=
  ⟨a.down,a.emp,empty_subset _,fun _ _ h _ _ g => Subset.trans g (mono h),
   fun _ h _ g => b.down g (into h),fun _ _ hs => simplex_acyclic (ne hs)⟩

theorem Maps.lift (a : Valid X) (b : Valid Y) {p} (h : Maps X Y p) :
    ∃ f : Morph X Y, Over f p :=
  (box_carrier a b _ (fun _ _ h => image_subset_image h) h (fun _ g => g.image p)).build

theorem Over.sub {f : Morph X Y} {p} (h : Over f p)
    {s} (hs : X s) {r} (hr : s.image p ⊆ r) : On (Simplex r) s.card (f.op (cell s)) :=
  (h hs).mono fun _ e => Subset.trans e hr

theorem over_id (X : Kx m) : Over (Morph.idC X) id := by
  intro s _
  simp only [image_id]
  exact cell_on (show Simplex s s from Subset.rfl)

theorem Over.comp {f : Morph X Y} {g : Morph Y Z} {p r}
    (a : Over f p) (b : Over g r) (y : Valid Y) (hp : Maps X Y p) :
    Over (f.thenC g) (r ∘ p) := by
  intro s hs
  change On _ _ (g.op (f.op (cell s)))
  apply (a hs).map
  intro t ht ct
  change On (Simplex (s.image (r ∘ p))) _ _
  rw [← ct,← image_image]
  exact b.sub (y.down ht (hp hs)) (image_subset_image ht)

def Adj (X : Kx m) (Y : Kx n) (p r : Fin m → Fin n) :=
  ∀ ⦃s⦄, X s → Y (s.image p ∪ s.image r)

theorem Adj.compare {p r} (h : Adj X Y p r) (x : Valid X) (y : Valid Y)
    {f g : Morph X Y} (a : Over f p) (b : Over g r) : SameH f g :=
  (box_carrier x y _ (fun _ _ h => union_subset_union (image_subset_image h) (image_subset_image h))
    h (fun _ ne => (ne.image p).mono subset_union_left)).compare
      (fun _ hs => a.sub hs subset_union_left) (fun _ hs => b.sub hs subset_union_right)

theorem path_compare (x : Valid X) (y : Valid Y) (p : ℕ → Fin m → Fin n)
    (N : ℕ) (h : ∀ i < N, Adj X Y (p i) (p (i+1))) (h0 : Maps X Y (p 0))
    {f g : Morph X Y} (a : Over f (p 0)) (b : Over g (p N)) : SameH f g := by
  induction N generalizing g with
  | zero =>
    have e : Adj X Y (p 0) (p 0) := fun s hs => by rw [union_idempotent]; exact h0 hs
    exact e.compare x y a b
  | succ N ih =>
    have e := h N (by omega)
    have hp : Maps X Y (p N) := fun s hs => y.down subset_union_left (e hs)
    obtain ⟨w,hw⟩ := hp.lift x y
    exact (ih (fun i l => h i (by omega)) hw).trans (e.compare x y hw b)

theorem contract (x : Valid X) (p : ℕ → Fin m → Fin m)
    (N : ℕ) (h : ∀ i < N, Adj X X (p i) (p (i+1))) (h0 : p 0 = id)
    (v : Fin m) (hv : X {v}) (hn : ∀ i, p N i = v) : Acyclic X := by
  have a : Maps X X (p 0) := by rw [h0]; intro s hs; simpa
  have b : Maps X X (p N) := by
    intro s _
    apply x.down _ hv
    exact image_subset_iff.mpr fun i _ => mem_singleton.mpr (hn i)
  obtain ⟨g,hg⟩ := b.lift x x
  have k := path_compare x x p N h a (f := Morph.idC X) (by rw [h0]; exact over_id _) hg
  intro q z hz cz
  obtain ⟨w,hw,ew⟩ := k hz cz
  have sub : On (Simplex {v}) q (g.op z) := by
    apply hz.map
    intro s hs cs
    rw [← cs]
    exact hg.sub hs (image_subset_iff.mpr fun i _ => mem_singleton.mpr (hn i))
  obtain ⟨t,ht,et⟩ := simplex_acyclic (singleton_nonempty _) _ _ sub
    (by rw [g.comm hz,cz,map_zero])
  refine ⟨_,hw.add (ht.mono fun _ hr => x.down hr hv),?_⟩
  rw [bd_add,ew,et,add_assoc,twice,add_zero]
  rfl
end
end Reconstruction

open OMA.S_mo_354270 Finset
namespace Reconstruction
noncomputable section
variable {m N M n : ℕ} {X : Kx m} {Y : Kx n}
abbrev countG (m N : ℕ) := Fintype.card (Fin m → Fin (N+1))
abbrev Pt (m N : ℕ) := Fin (countG m N)
def code (m N : ℕ) := Fintype.equivFin (Fin m → Fin (N+1))
def coord (x : Pt m N) (i : Fin m) := ((code m N).symm x i).val
def pack (f : Fin m → ℕ) (h : ∀ i, f i ≤ N) : Pt m N :=
  code m N (fun i => ⟨f i,Nat.lt_succ_of_le (h i)⟩)
theorem coord_pack (f : Fin m → ℕ) (h : ∀ i, f i ≤ N) (i) :
    coord (pack f h) i = f i := by simp [coord,pack]
theorem coord_le (x : Pt m N) (i) : coord x i ≤ N :=
  Nat.le_of_lt_succ ((code m N).symm x i).isLt
theorem pt_ext {x y : Pt m N} (h : ∀ i, coord x i = coord y i) : x = y :=
  (code m N).symm.injective (funext fun i => Fin.ext (h i))

def feet (x : Pt m N) := univ.filter (fun i => 0 < coord x i)
theorem feet_mem {x : Pt m N} {i} : i ∈ feet x ↔ 0 < coord x i := by simp [feet]
def Node (X : Kx m) (x : Pt m N) := X (feet x) ∧ ∃ i, coord x i = N
def Grid (X : Kx m) (N : ℕ) : Kx (countG m N) := fun s =>
  (∀ x ∈ s, Node X x) ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ i, coord x i ≤ coord y i + 1

theorem grid_valid (X : Kx m) (N : ℕ) : Valid (Grid X N) :=
  ⟨by simp [Grid],fun _ _ h g =>
    ⟨fun _ a => g.1 _ (h a),fun _ a _ b => g.2 _ (h a) _ (h b)⟩⟩

def clampG (v : Fin m) (t : ℕ) (x : Pt m N) : Pt m N :=
  pack (fun i => if i = v then max (coord x i) (min N t) else min (coord x i) (2*N-t))
    (fun i => by split <;> have := coord_le x i <;> omega)

theorem clamp_val (v : Fin m) (t : ℕ) (x : Pt m N) (i) :
    coord (clampG v t x) i =
    if i = v then max (coord x i) (min N t) else min (coord x i) (2*N-t) :=
  coord_pack _ _ _

theorem grid_acyclic (hN : 2 ≤ N) (a : Valid X) (v : Fin m)
    (hv : ∀ s, X s → X (insert v s)) : Acyclic (Grid X N) := by
  let w : Pt m N := pack (fun i => if i = v then N else 0) (by intro; split <;> omega)
  have ew (i) : coord w i = if i = v then N else 0 := coord_pack _ _ _
  have fw : feet w = {v} := by
    ext i
    rw [feet_mem,ew,mem_singleton]
    split <;> omega
  have hw : Grid X N {w} := by
    have hw' : Node X w := ⟨by rw [fw]; exact hv _ a.emp, v,by rw [ew,if_pos rfl]⟩
    simp [Grid,hw']
  refine contract (grid_valid _ _) (clampG v) (2*N) ?_ ?_ w hw ?_
  · intro t _ s hs
    have decomp (x) (hx : x ∈ s.image (clampG v t) ∪ s.image (clampG v (t+1))) :
        ∃ i, t ≤ i ∧ i ≤ t+1 ∧ ∃ z ∈ s, clampG v i z = x := by
      rcases mem_union.mp hx with h|h
      · exact ⟨t,le_rfl,by omega,mem_image.mp h⟩
      exact ⟨t+1,by omega,le_rfl,mem_image.mp h⟩
    constructor
    · intro x hx
      obtain ⟨r,_,_,z,hz,rfl⟩ := decomp x hx
      obtain ⟨f,i,hi⟩ := hs.1 z hz
      constructor
      · apply a.down _ (hv _ f)
        intro j hj
        rw [feet_mem,clamp_val] at hj
        rw [mem_insert,feet_mem]
        split at hj <;> omega
      by_cases e : N ≤ r
      · exact ⟨v,by rw [clamp_val,if_pos rfl]; have := coord_le z v; omega⟩
      exact ⟨i,by rw [clamp_val]; split <;> omega⟩
    intro x hx y hy i
    obtain ⟨r,_,_,z,hz,rfl⟩ := decomp x hx
    obtain ⟨u,_,_,b,hb,rfl⟩ := decomp y hy
    have := hs.2 z hz b hb i
    rw [clamp_val,clamp_val]
    split <;> omega
  · funext x
    apply pt_ext
    intro i; rw [clamp_val,id_eq]; have := coord_le x i; split <;> omega
  intro x
  apply pt_ext
  intro i; rw [clamp_val,ew]; have := coord_le x i; split <;> omega
end
end Reconstruction
open OMA.S_mo_354270 Finset
namespace Reconstruction
noncomputable section
variable {m N : ℕ} {X : Kx m}

theorem grid_mono {Y : Kx m} {s} (h : Grid X N s) (f : ∀ ⦃t⦄, X t → Y t) :
    Grid Y N s := ⟨fun i hi => ⟨f (h.1 i hi).1,(h.1 i hi).2⟩,h.2⟩

theorem subdivision (a : Valid X) (hN : 2 ≤ N) :
    ∃ f : Morph X (Grid X N), Carries (fun s => Grid (Simplex s) N) f := by
  apply Carrier.build
  refine ⟨a.down,a.emp,(grid_valid _ _).emp,?_,?_,?_⟩
  · exact fun _ _ h _ _ r => grid_mono r fun _ e => Subset.trans e h
  · exact fun _ hs _ r => grid_mono r fun _ e => a.down e hs
  intro s _ ne
  obtain ⟨v,hv⟩ := ne
  exact grid_acyclic hN ⟨empty_subset _,fun _ _ h g => Subset.trans h g⟩ v
    (fun _ => insert_subset hv)

def patch (s : Face (countG m N)) : Kx m := fun t =>
  t = ∅ ∨ ∃ x ∈ s, t ⊆ feet x

theorem patch_valid (s : Face (countG m N)) : Valid (patch (m := m) (N := N) s) := by
  refine ⟨Or.inl rfl,?_⟩
  rintro u t h (rfl|⟨x,hx,g⟩)
  · exact Or.inl (Subset.antisymm h (empty_subset _))
  exact Or.inr ⟨x,hx,h.trans g⟩

variable [NeZero m]

def peak (x : Pt m N) : Fin m :=
  if h : ∃ i, coord x i = N then h.choose else 0

theorem peak_eq {x : Pt m N} (h : Node X x) : coord x (peak x) = N := by
  rw [peak,dif_pos h.2]; exact h.2.choose_spec

theorem peak_sub (hN : 2 ≤ N) {s} (h : Grid X N s) {x} (hx : x ∈ s) :
    s.image peak ⊆ feet x := by
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  have := h.2 y hy x hx (peak y)
  rw [peak_eq (h.1 _ hy)] at this
  rw [feet_mem]
  omega

theorem peaks (a : Valid X) (hN : 2 ≤ N) : Maps (Grid X N) X peak := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · rw [image_empty]; exact a.emp
  exact a.down (peak_sub hN hs hx) (hs.1 _ hx).1

theorem grid_retract (a : Valid X) (hN : 2 ≤ N) :
    ∃ (f : Morph (Grid X N) X) (g : Morph X (Grid X N)),
      Over f peak ∧ SameH (f.thenC g) (Morph.idC _) := by
  obtain ⟨f,hf⟩ := (peaks a hN).lift (grid_valid _ _) a
  obtain ⟨g,hg⟩ := subdivision a hN
  let C := fun s : Face (countG m N) => Grid (patch (m := m) (N := N) s) N
  have car : Carrier (Grid X N) (Grid X N) C := by
    refine ⟨(grid_valid _ _).down,(grid_valid _ _).emp,(grid_valid _ _).emp,?_,?_,?_⟩
    · intro s t st _ r hr
      apply grid_mono hr
      rintro u (e|⟨x,hx,h⟩)
      · exact Or.inl e
      exact Or.inr ⟨x,st hx,h⟩
    · intro s hs r hr
      apply grid_mono hr
      rintro u (rfl|⟨x,hx,h⟩)
      · exact a.emp
      exact a.down h (hs.1 _ hx).1
    intro s hs ne
    obtain ⟨x,hx⟩ := ne
    have hv (y) (hy : y ∈ s) : peak x ∈ feet y :=
      peak_sub hN hs hy (mem_image_of_mem _ hx)
    apply grid_acyclic hN (patch_valid _) (peak x)
    rintro t (rfl|⟨y,hy,h⟩)
    · exact Or.inr ⟨x,hx,insert_subset (hv x hx) (empty_subset _)⟩
    exact Or.inr ⟨y,hy,insert_subset (hv y hy) h⟩
  refine ⟨f,g,hf,car.compare ?_ ?_⟩
  · intro s hs
    change On _ _ (g.op (f.op (cell s)))
    apply (hf hs).map
    intro t ht ct
    rw [← ct]
    apply (hg (a.down ht (peaks a hN hs))).mono
    intro r hr
    apply grid_mono hr
    intro u hu
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact Or.inl (Subset.antisymm (by simpa using (Subset.trans hu ht)) (empty_subset _))
    exact Or.inr ⟨x,hx,Subset.trans hu (Subset.trans ht (peak_sub hN hs hx))⟩
  intro s hs
  exact cell_on (show C s s from ⟨fun x hx =>
    ⟨Or.inr ⟨x,hx,Subset.rfl⟩,(hs.1 _ hx).2⟩,hs.2⟩)
end
end Reconstruction

open OMA.S_mo_354270 Finset Stacked
namespace Reconstruction
noncomputable section
variable {m n : ℕ} {X : Kx m} {Y : Kx n}

def shell (X : Kx m) : Set (Fin m → ℝ) :=
  {x | cone X x ∧ (∀ i, x i ≤ 1) ∧ ∃ i, x i = 1}
abbrev Shell (X : Kx m) := ↥(shell X)

theorem shell_compact (a : Valid X) : CompactSpace (Shell X) := by
  let D := ⋃ s : {s // X s}, ⋂ i : {i // i ∉ s.val}, {x : Fin m → ℝ | x i.val = 0}
  let E := ⋃ i, {x : Fin m → ℝ | x i = 1}
  have cd : IsClosed D := isClosed_iUnion_of_finite fun s => isClosed_iInter fun i =>
    isClosed_eq (continuous_apply i.val) continuous_const
  have ce : IsClosed E := isClosed_iUnion_of_finite fun i =>
    isClosed_eq (continuous_apply i) continuous_const
  have eq : shell X = Set.Icc 0 1 ∩ (D ∩ E) := by
    ext x
    simp only [shell,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Icc,D,E,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · rintro ⟨⟨nn,h⟩,l,i,e⟩
      refine ⟨⟨nn,l⟩,⟨⟨supp x,h⟩,fun j => ?_⟩,i,e⟩
      exact by_contradiction fun z => j.property (mem_supp.mpr z)
    rintro ⟨⟨nn,l⟩,⟨s,h⟩,e⟩
    exact ⟨⟨nn,a.down (fun i hi => by_contradiction fun g =>
      mem_supp.mp hi (h ⟨i,g⟩)) s.property⟩,l,e⟩
  apply isCompact_iff_compactSpace.mp
  rw [eq]
  exact isCompact_Icc.inter_right (cd.inter ce)

def pick (x : Shell X) := x.property.2.2.choose
theorem picked (x : Shell X) : x.val (pick x) = 1 := x.property.2.2.choose_spec

theorem sum_pos_shell (x : Shell X) : 0 < ∑ i, x.val i :=
  sum_pos' (fun i _ => x.property.1.1 i) ⟨_,mem_univ _,by rw [picked]; norm_num⟩

def shellTo (x : Shell X) : Realize X :=
  direction ⟨x.val,x.property.1⟩ (sum_pos_shell x)

theorem shellTo_cont (X : Kx m) : Continuous (shellTo (X := X)) :=
  direction_cont (f := fun x : Shell X => ⟨x.val,x.property.1⟩)
    (continuous_subtype_val.subtype_mk _) (sum_pos_shell (X := X))

variable [NeZero m]

def high (x : Fin m → ℝ) := univ.sup' univ_nonempty x

theorem high_pos (x : Realize X) : 0 < high x.val := by
  by_contra! h
  have g := sum_nonpos (s := univ) (f := x.val)
    (fun i _ => (le_sup' x.val (mem_univ i)).trans h)
  linarith [x.property.2.1]

def toShell (x : Realize X) : Shell X := by
  have hp := high_pos x
  refine ⟨(high x.val)⁻¹ • x.val, scaled (X := X) ⟨x.property.1,x.property.2.2⟩
    (inv_pos.mpr hp),?_,?_⟩
  · exact fun i => (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact le_sup' _ (mem_univ i))
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty x.val
  exact ⟨i,by change (high x.val)⁻¹ * x.val i = 1; rw [← show high _ = _ from hi,inv_mul_cancel₀ hp.ne']⟩

theorem toShell_cont (X : Kx m) : Continuous (toShell (X := X)) := by
  have ch : Continuous (fun x : Realize X => high x.val) := Continuous.finset_sup'_apply
    (f := fun i (x : Realize X) => x.val i) univ_nonempty fun i _ =>
      (continuous_apply i).comp continuous_subtype_val
  exact ((ch.inv₀ fun x => (high_pos x).ne').smul continuous_subtype_val).subtype_mk _

theorem shell_to (x : Realize X) : shellTo (toShell x) = x :=
  direction_ray x _ (inv_pos.mpr (high_pos x)) (sum_pos_shell (toShell x))

theorem to_shell (x : Shell X) : toShell (shellTo x) = x := by
  let r := (∑ i, x.val i)⁻¹
  have hr : 0 < r := inv_pos.mpr (sum_pos_shell _)
  have e : high (r • x.val) = r := by
    apply le_antisymm
    · apply sup'_le
      exact fun i _ => mul_le_of_le_one_right hr.le (x.property.2.1 i)
    have l := le_sup' (r • x.val) (mem_univ (pick x))
    simp only [Pi.smul_apply,smul_eq_mul,picked,mul_one] at l; exact l
  apply Subtype.ext
  change (high (r • x.val))⁻¹ • r • x.val = x.val
  rw [e,inv_smul_smul₀ hr.ne']

theorem shell_dom [NeZero n] (h : Dominated (Realize X) (Realize Y)) :
    Dominated (Shell X) (Shell Y) := by
  obtain ⟨f,g,H,cf,cg,cH,h0,h1⟩ := h
  refine ⟨toShell ∘ f ∘ shellTo,toShell ∘ g ∘ shellTo,
    fun z => toShell (H (z.1,shellTo z.2)),
    (toShell_cont _).comp (cf.comp (shellTo_cont _)),
    (toShell_cont _).comp (cg.comp (shellTo_cont _)),
    (toShell_cont _).comp (cH.comp (continuous_fst.prodMk ((shellTo_cont _).comp continuous_snd))),
    fun x => by simp [h0,to_shell],fun x => by simp [h1,shell_to]⟩
end
end Reconstruction
open OMA.S_mo_354270 Finset Stacked
namespace Reconstruction
noncomputable section
variable {m n N : ℕ} {X : Kx m} {Y : Kx n}

def stepSize (N : ℕ) : ℝ := 1 / N

theorem fine {r : ℝ} (h : 0 < r) : ∃ N, 2 ≤ N ∧ stepSize N < r := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt h
  refine ⟨k+2,by omega,lt_of_le_of_lt ?_ hk⟩
  unfold stepSize
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem npos (hN : 2 ≤ N) : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
theorem step_pos (hN : 2 ≤ N) : 0 < stepSize N := one_div_pos.mpr (npos hN)

def sample (N : ℕ) (x : Shell X) : Pt m N :=
  pack (fun i => ⌊(N : ℝ) * x.val i⌋₊)
    (fun i => Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) (x.property.2.1 i)))

theorem sample_val (N : ℕ) (x : Shell X) (i) :
    coord (sample N x) i = ⌊(N : ℝ) * x.val i⌋₊ := coord_pack _ _ _

theorem sample_node (a : Valid X) (N : ℕ) (x : Shell X) : Node X (sample N x) := by
  refine ⟨a.down ?_ x.property.1.2,pick x,by rw [sample_val,picked,mul_one,Nat.floor_natCast]⟩
  intro i hi
  rw [feet_mem,sample_val] at hi
  exact mem_supp.mpr fun e => by simp [e] at hi

theorem sample_close (hN : 2 ≤ N) {x y : Shell X} (h : dist x y < stepSize N) (i) :
    coord (sample N x) i ≤ coord (sample N y) i + 1 := by
  have d := (dist_pi_lt_iff (f := x.val) (g := y.val) (step_pos hN)).mp h i
  rw [Real.dist_eq,stepSize,abs_lt] at d
  have b := (lt_div_iff₀ (npos hN)).mp d.2
  rw [sample_val,sample_val]
  have l := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N (α := ℝ)) (x.property.1.1 i))
  have u := Nat.lt_floor_add_one ((N : ℝ) * y.val i)
  have e : (⌊(N : ℝ) * x.val i⌋₊ : ℝ) < (⌊(N : ℝ) * y.val i⌋₊ : ℝ) + 2 := by linarith
  have : ⌊(N : ℝ) * x.val i⌋₊ < ⌊(N : ℝ) * y.val i⌋₊ + 2 := by exact_mod_cast e
  omega

variable [Nonempty (Shell X)]

def readG (X : Kx m) [Nonempty (Shell X)] (hN : 2 ≤ N) (v : Pt m N) : Shell X := by
  classical
  by_cases hv : Node X v
  · let x := fun i => (coord v i : ℝ) / N
    have e : supp x = feet v := by
      ext i
      rw [mem_supp,feet_mem]
      simp [x,(npos hN).ne',Nat.pos_iff_ne_zero]
    have g := hv.1
    have hi := hv.2.choose_spec
    exact ⟨x,⟨fun j => div_nonneg (Nat.cast_nonneg _) (npos hN).le,by rwa [e]⟩,
      fun j => (div_le_one (npos hN)).mpr (by exact_mod_cast coord_le v j),
      hv.2.choose,by unfold x; rw [hi,div_self (npos hN).ne']⟩
  exact Classical.choice inferInstance

theorem read_val (hN : 2 ≤ N) {v : Pt m N} (h : Node X v) (i) :
    (readG X hN v).val i = (coord v i : ℝ) / N := by
  unfold readG
  rw [dif_pos h]

theorem read_dist (hN : 2 ≤ N) {s} (hs : Grid X N s) {v w} (hv : v ∈ s) (hw : w ∈ s) :
    dist (readG X hN v) (readG X hN w) ≤ stepSize N := by
  apply (dist_pi_le_iff (f := (readG X hN v).val) (g := (readG X hN w).val) (step_pos hN).le).mpr
  intro i
  rw [Real.dist_eq, read_val hN (hs.1 v hv),read_val hN (hs.1 w hw),← sub_div,abs_div,
    abs_of_pos (npos hN),stepSize,div_le_div_iff_of_pos_right (npos hN),abs_le]
  have l : (coord v i : ℝ) ≤ coord w i + 1 := by exact_mod_cast hs.2 v hv w hw i
  have r : (coord w i : ℝ) ≤ coord v i + 1 := by exact_mod_cast hs.2 w hw v hv i
  constructor <;> linarith

theorem read_sample (a : Valid X) (hN : 2 ≤ N) (x : Shell X) :
    dist (readG X hN (sample N x)) x ≤ stepSize N := by
  apply (dist_pi_le_iff (f := (readG X hN (sample N x)).val) (g := x.val) (step_pos hN).le).mpr
  intro i
  rw [Real.dist_eq,read_val hN (sample_node a _ _), sample_val,stepSize,abs_le]
  have l := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N (α := ℝ)) (x.property.1.1 i))
  have u := Nat.lt_floor_add_one ((N : ℝ) * x.val i)
  constructor <;> field_simp [npos hN] <;> linarith

theorem pick_mem {x y : Shell Y} (h : dist x y < 1) : pick x ∈ supp y.val := by
  have d := (dist_pi_lt_iff (f := x.val) (g := y.val) zero_lt_one).mp h (pick x)
  rw [Real.dist_eq,picked] at d
  exact mem_supp.mpr fun e => by simp [e] at d
end
end Reconstruction

open OMA.S_mo_354270 Finset Stacked
namespace Reconstruction
noncomputable section
variable {m n N M : ℕ} {X : Kx m} {Y : Kx n}

def tick (h : 2 ≤ N) (i : ℕ) : unitInterval :=
  ⟨(min i N : ℕ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) (npos h).le,
    (div_le_one (npos h)).mpr (by exact_mod_cast min_le_right i N)⟩

theorem tick_zero (h : 2 ≤ N) : tick h 0 = 0 := Subtype.ext (by simp [tick])
theorem tick_end (h : 2 ≤ N) : tick h N = 1 := Subtype.ext (by simp [tick,(npos h).ne'])
theorem tick_dist (h : 2 ≤ N) {i : ℕ} (hi : i < N) :
    dist (tick h (i+1)) (tick h i) ≤ stepSize N := by
  change dist ((tick h (i+1)).val) ((tick h i).val) ≤ _
  simp only [tick,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi),Real.dist_eq,← sub_div, Nat.cast_succ,
    add_sub_cancel_left,stepSize]
  exact le_of_eq (abs_of_pos (step_pos h))

theorem adj_picks (_a : Valid X) (b : Valid Y) (f g : Fin m → Shell Y)
    (near : ∀ ⦃s⦄, X s → ∀ i ∈ s, ∀ j ∈ s, dist (f i) (f j) < 1 ∧ dist (g i) (f j) < 1) :
    Adj X Y (pick ∘ f) (pick ∘ g) := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · simp [b.emp]
  apply b.down _ (f j).property.1.2
  exact union_subset (image_subset_iff.mpr fun i hi => pick_mem (near hs i hi j hj).1)
    (image_subset_iff.mpr fun i hi => pick_mem (near hs i hi j hj).2)

theorem Adj.leftM {f g} (h : Adj X Y f g) (a : Valid Y) : Maps X Y f :=
  fun _ hs => a.down subset_union_left (h hs)
theorem Adj.rightM {f g} (h : Adj X Y f g) (a : Valid Y) : Maps X Y g :=
  fun _ hs => a.down subset_union_right (h hs)

variable [Nonempty (Shell X)] [Nonempty (Shell Y)]

omit [Nonempty (Shell Y)] in
theorem sample_map (a : Valid Y) (hM : 2 ≤ M) (hN : 2 ≤ N)
    {f : Shell X → Shell Y}
    (hf : ∀ ⦃x y⦄, dist x y ≤ stepSize M → dist (f x) (f y) < stepSize N) :
    Maps (Grid X M) (Grid Y N) (sample N ∘ f ∘ readG X hM) := by
  intro s hs
  constructor
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact sample_node a _ _
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact sample_close hN (hf (read_dist hM hs hx hy))

theorem approximations [NeZero m] (a : Valid X) (b : Valid Y)
    (h : Dominated (Shell X) (Shell Y)) :
    ∃ M N, 2 ≤ M ∧ 2 ≤ N ∧ ∃ (p : Pt m M → Pt n N) (r : Pt n N → Fin m),
      Maps (Grid X M) (Grid Y N) p ∧ Maps (Grid Y N) X r ∧
      ∀ (f g : Morph (Grid X M) X), Over f peak → Over g (r ∘ p) → SameH f g := by
  have := shell_compact a
  have := shell_compact b
  obtain ⟨f,g,H,cf,cg,cH,h0,h1⟩ := h
  obtain ⟨d,hd,dg⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous cg)
    (1/2) (by norm_num)
  obtain ⟨N,hN,nd⟩ := fine hd
  obtain ⟨e,he,ef⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous cf)
    _ (step_pos hN)
  obtain ⟨k,hk,kh⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous cH)
    (1/2) (by norm_num)
  obtain ⟨M,hM,mk⟩ := fine (lt_min he hk)
  have ⟨me,mk'⟩ := lt_min_iff.mp mk
  let u := readG X hM
  let v := readG Y hN
  let p := sample N ∘ f ∘ u
  let r := pick ∘ g ∘ v
  have hp : Maps (Grid X M) (Grid Y N) p :=
    sample_map b hM hN (fun _ _ h => ef (h.trans_lt me))
  have hr : Maps (Grid Y N) X r := by
    apply (adj_picks (grid_valid Y N) a (g ∘ v) (g ∘ v) ?_).leftM a
    intro s hs i hi j hj
    have l := dg ((read_dist hN hs hi hj).trans_lt nd)
    exact ⟨l.trans (by norm_num),l.trans (by norm_num)⟩
  refine ⟨M,N,hM,hN,p,r,hp,hr,?_⟩
  intro F G hf hg
  let z := fun t (x : Pt m M) => H (tick hM t,u x)
  let L := fun t => pick ∘ z t
  have near (t) {s} (hs : Grid X M s) {i j} (hi : i ∈ s) (hj : j ∈ s) :
      dist (z t i) (z t j) < 1/2 :=
    kh (a := (tick hM t,u i)) (b := (tick hM t,u j)) (by
      rw [Prod.dist_eq,dist_self]; exact max_lt hk ((read_dist hM hs hi hj).trans_lt mk'))
  have adj : ∀ t < M, Adj (Grid X M) X (L t) (L (t+1)) := by
    intro t ht
    apply adj_picks (grid_valid _ _) a
    intro s hs i hi j hj
    refine ⟨(near t hs hi hj).trans (by norm_num),?_⟩
    exact (kh (a := (tick hM (t+1),u i)) (b := (tick hM t,u j))
      (by rw [Prod.dist_eq]; exact max_lt ((tick_dist hM ht).trans_lt mk') ((read_dist hM hs hi hj).trans_lt mk'))).trans (by norm_num)
  have start : Adj (Grid X M) X peak (L 0) := by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp [a.emp]
    apply a.down _ (hs.1 j hj).1
    apply union_subset (peak_sub hM hs hj)
    apply image_subset_iff.mpr
    intro i hi
    have h := pick_mem ((near 0 hs hi hj).trans (by norm_num))
    rw [mem_supp,show z 0 j = readG X hM j by simp [z,tick_zero,h0,u],read_val hM (hs.1 j hj)] at h
    exact feet_mem.mpr (Nat.pos_of_ne_zero fun e => h (by change (coord j (L 0 i) : ℝ) / _ = _; rw [e]; simp))
  have stop : Adj (Grid X M) X (L M) (r ∘ p) := by
    apply adj_picks (grid_valid _ _) a (z M) (g ∘ v ∘ p)
    intro s hs i hi j hj
    have l := near M hs hi hj
    refine ⟨l.trans (by norm_num),lt_of_le_of_lt (dist_triangle _ (z M i) _) ?_⟩
    have e : z M i = g (f (u i)) := by simp [z,tick_end,h1]
    have t : dist ((g ∘ v ∘ p) i) (z M i) < 1/2 := by
      rw [e]; exact dg ((read_sample b hN (f (u i))).trans_lt nd)
    linarith
  obtain ⟨A,hA⟩ := (start.rightM a).lift (grid_valid _ _) a
  obtain ⟨B,hB⟩ := (stop.leftM a).lift (grid_valid _ _) a
  exact ((start.compare (grid_valid _ _) a hf hA).trans
    (path_compare (grid_valid _ _) a L M adj (start.rightM a) hA hB)).trans
      (stop.compare (grid_valid _ _) a hB hg)
end
end Reconstruction
open OMA.S_mo_354270 Finset
namespace Reconstruction
noncomputable section
variable {m n N q : ℕ} {X : Kx m} {Y : Kx n}

def SplitsH (X : Kx m) (Y : Kx n) :=
  ∃ (f : Morph X Y) (g : Morph Y X), SameH (f.thenC g) (Morph.idC X)

theorem splits [NeZero m] [NeZero n] [Nonempty (Shell X)] [Nonempty (Shell Y)]
    (a : Valid X) (b : Valid Y) (h : Dominated (Realize X) (Realize Y)) : SplitsH X Y := by
  obtain ⟨M,N,hM,hN,p,r,hp,hr,k⟩ := approximations a b (shell_dom h)
  obtain ⟨P,u⟩ := hp.lift (grid_valid _ _) (grid_valid _ _)
  obtain ⟨R,v⟩ := hr.lift (grid_valid _ _) a
  obtain ⟨B,D,_,e⟩ := grid_retract b hN
  obtain ⟨A,t⟩ := (peaks a hM).lift (grid_valid _ _) a
  obtain ⟨S,s⟩ := subdivision a hM
  have j := k A (P.thenC R) t (u.comp v (grid_valid _ _) hp)
  have z : SameH (S.thenC A) (Morph.idC X) := by
    have c : Carrier X X Simplex :=
      box_carrier a a id (fun _ _ h => h) (fun _ h => h) (fun _ h => h)
    apply c.compare
    · intro σ hσ
      change On _ _ (A.op (S.op (cell σ)))
      apply (s hσ).map
      intro τ hτ ht
      have hy : Grid X M τ := grid_mono hτ fun _ g => a.down g hσ
      rw [← ht]
      apply t.sub hy
      apply image_subset_iff.mpr
      intro i hi
      apply (hτ.1 i hi).1
      rw [feet_mem,peak_eq (hy.1 i hi)]
      omega
    intro σ _
    exact cell_on (show Simplex σ σ from Subset.rfl)
  refine ⟨(S.thenC P).thenC B,D.thenC R,?_⟩
  have a1 := (e.pre (S.thenC P)).post R
  have a2 := j.symm.pre S
  exact SameH.trans (f := ((S.thenC P).thenC B).thenC (D.thenC R))
    (g := S.thenC (P.thenC R)) a1 (a2.trans z)

theorem SplitsH.fills (h : SplitsH X Y) (k : Fills Y q) : Fills X q := by
  obtain ⟨f,g,e⟩ := h
  intro z hz cz
  obtain ⟨w,hw,ew⟩ := e hz cz
  obtain ⟨b,hb,eb⟩ := k _ (f.onC hz) (by rw [f.comm hz,cz,map_zero])
  refine ⟨_,(g.onC hb).add hw,?_⟩
  change bd w = g.op (f.op z) + z at ew
  rw [bd_add,g.comm hb,eb,ew,← add_assoc,twice,zero_add]

theorem transfer_top (h : SplitsH X Y) (k : SplitsH Y X)
    (boundX : ∀ ⦃s⦄, X s → s.card ≤ q)
    (boundY : ∀ ⦃s⦄, Y s → s.card ≤ q)
    (u : UniqueTop Y q) : UniqueTop X q := by
  have nil {w} (hw : On X (q+1) w) : w = 0 := by
    funext s
    by_contra g
    obtain ⟨hs,cs⟩ := hw s g
    have := boundX hs
    omega
  obtain ⟨f,g,e⟩ := h
  have back {z} (hz : On X q z) (cz : bd z = 0) : g.op (f.op z) = z := by
    obtain ⟨w,hw,ew⟩ := e hz cz
    rw [nil hw,bd_zero] at ew
    exact add_right_cancel (ew.symm.trans (twice z).symm)
  have up {z} (hz : On X q z) (cz : bd z = 0) (nz : z ≠ 0) :
      On Y q (f.op z) ∧ bd (f.op z) = 0 ∧ f.op z ≠ 0 :=
    ⟨f.onC hz,by rw [f.comm hz,cz,map_zero], fun v => nz
      ((back hz cz).symm.trans (by rw [v,map_zero]))⟩
  obtain ⟨r,t,l⟩ := k
  obtain ⟨y,⟨hy,cy,ny⟩,_⟩ := id u
  have cr : bd (r.op y) = 0 := by rw [r.comm hy,cy,map_zero]
  by_cases n : r.op y = 0
  · obtain ⟨w,hw,ew⟩ := l hy cy
    change bd w = t.op (r.op y) + y at ew
    rw [n,map_zero,zero_add] at ew
    exact False.elim (by
      have : w = 0 := by
        funext s
        by_contra hs
        obtain ⟨a,b⟩ := hw s hs
        have := boundY a
        omega
      exact ny (ew.symm.trans (by rw [this,bd_zero])))
  refine ⟨_,⟨r.onC hy,cr,n⟩,?_⟩
  rintro z ⟨hz,cz,nz⟩
  exact (back hz cz).symm.trans ((congrArg g.op
    (ExistsUnique.unique u (up hz cz nz) (up (r.onC hy) cr n))).trans (back (r.onC hy) cr))
end
end Reconstruction

open OMA.S_mo_354270 Finset Stacked
namespace Reconstruction
noncomputable section
variable {m n : ℕ} {X : Kx m}

theorem border_valid (n : ℕ) : Valid (border n) :=
  ⟨border_empty n,fun _ _ h g e => g (e.trans h)⟩

theorem border_size {s} (h : border n s) : s.card ≤ n := by
  have p := card_lt_card (show s ⊂ univ from ⟨subset_univ _,h⟩)
  rw [card_univ,Fintype.card_fin] at p
  omega

theorem border_spherical (n : ℕ) : Spherical (border n) n := by
  let U : Face (n+1) := univ
  have cu : U.card = n+1 := by simp [U]
  have su : ∀ s : Face (n+1), s ⊆ U := fun s => subset_univ s
  have ac : Acyclic (Simplex U) := simplex_acyclic univ_nonempty
  have eq {s : Face (n+1)} (h : s.card = n+1) : s = U :=
    eq_of_subset_of_card_le (su s) (by omega)
  have less {s : Face (n+1)} (h : s.card ≠ n+1) : border n s :=
    fun g => h ((congrArg Finset.card (Subset.antisymm (su s) g)).trans cu)
  constructor
  · have hu := cell_on (show Simplex U U from Subset.rfl)
    rw [cu] at hu
    have d := hu.boundary (fun _ _ e g => Subset.trans e g)
    have nz : bd (cell U) ≠ 0 := by
      intro h
      obtain ⟨w,hw,ew⟩ := ac _ _ hu h
      have zw : w = 0 := by
        funext s
        by_contra ne
        have := (hw s ne).2
        have := card_le_card (su s)
        omega
      exact cell_ne U (ew.symm.trans (by rw [zw,bd_zero]))
    refine ⟨bd (cell U),⟨fun s h => ⟨less (by have := (d s h).2; omega),(d s h).2⟩,
      bd_bd _,nz⟩,?_⟩
    rintro z ⟨hz,cz,nz'⟩
    obtain ⟨w,hw,ew⟩ := ac _ z (hz.mono fun s _ => su s) cz
    have off (s) (h : s ≠ U) : w s = 0 := by
      by_contra g; exact h (eq (hw s g).2)
    have atU : w U ≠ 0 := by
      intro g
      have zero : w = 0 := by
        funext s
        by_cases hs : s = U
        · exact hs.symm ▸ g
        exact off s hs
      exact nz' (ew.symm.trans (by rw [zero,bd_zero]))
    have wc : w = cell U := by
      funext s
      by_cases hs : s = U
      · subst s; rw [cell,if_pos rfl]
        exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ atU
      exact (off s hs).trans (if_neg (Ne.symm hs)).symm
    rw [← ew,wc]
  intro q hq z hz cz
  obtain ⟨w,hw,ew⟩ := ac _ z (hz.mono fun s _ => su s) cz
  exact ⟨w,fun s g => ⟨less (by have := (hw s g).2; omega),(hw s g).2⟩,ew⟩

theorem border_nonempty (hn : 1 ≤ n) : Nonempty (Shell (border n)) := by
  let x := fun i : Fin (n+1) => if i = 0 then (1 : ℝ) else 0
  let j : Fin (n+1) := ⟨1,by omega⟩
  have ne : j ≠ 0 := by simp [j]
  exact ⟨x,⟨fun i => by unfold x; split <;> norm_num,
    fun h => mem_supp.mp (h (mem_univ j)) (if_neg ne)⟩,
    fun i => by unfold x; split <;> norm_num,0,if_pos rfl⟩

theorem rim_spherical (hn : 1 ≤ n) (h : IsClosedManifold X n)
    (T : Face m) (nt : T.Nonempty) (ht : X T) : Spherical (rim X T) n := by
  have : NeZero m := ⟨by obtain ⟨i,_⟩ := nt; have := i.isLt; omega⟩
  have a : Valid (rim X T) := ⟨rim_empty nt ht,rim_down h.1⟩
  have b := border_valid n
  let e := (euclideanTip nt ht h).trans (borderPair n)
  have u := e.dom
  have v := e.symm.dom
  have nb := border_nonempty hn
  have na : Nonempty (Shell (rim X T)) := by
    obtain ⟨f,_⟩ := v
    exact ⟨toShell (f (shellTo (Classical.choice nb)))⟩
  have f := splits a b u
  have g := splits b a v
  have z := border_spherical n
  exact ⟨transfer_top f g (fun _ r => rim_size h.1 r) (fun _ r => border_size r) z.top,
    fun i hi => f.fills (z.other i hi)⟩

theorem bridge (n m : ℕ) (X : Kx m) (hn : 3 ≤ n) (h : IsClosedManifold X n) :
    LocalHomology X n :=
  relative_of_rim h.1 (rim_spherical (by omega) h)

theorem manifold_links (h : IsClosedManifold X n) (hn : 1 ≤ n) : HomologyLinks X n :=
  links_of_local (relative_of_rim h.1 (rim_spherical hn h))
end
end Reconstruction

open OMA.S_mo_354270 Finset
namespace Reconstruction
theorem all_links {m n : ℕ} {X : Kx m} (h : IsClosedManifold X n) : HomologyLinks X n := by
  by_cases pos : 1 ≤ n
  · exact manifold_links h pos
  have z : n = 0 := by omega
  subst n
  apply links_of_local
  apply relative_of_rim h.1
  intro T nt ht
  have emp := rim_empty nt ht
  constructor
  · refine ⟨cell ∅,⟨cell_on emp,bd_empty,cell_ne _⟩,?_⟩
    rintro w ⟨hw,_,ne⟩
    have off (s) (hs : s ≠ ∅) : w s = 0 := by
      by_contra g; exact hs (card_eq_zero.mp (hw s g).2)
    obtain ⟨s,hs⟩ := Function.ne_iff.mp ne
    have e : s = ∅ := card_eq_zero.mp (hw s hs).2
    subst s
    funext s
    by_cases g : s = ∅
    · subst s
      rw [cell,if_pos rfl]
      exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hs
    exact (off s g).trans (if_neg (Ne.symm g)).symm
  intro q hq w hw _
  refine ⟨0,fun _ e => (e rfl).elim,?_⟩
  rw [bd_zero]
  funext s
  by_contra e
  obtain ⟨a,b⟩ := hw s (Ne.symm e)
  exact hq (b.symm.trans (Nat.eq_zero_of_le_zero (rim_size h.1 a)))

theorem closed_upper (n a b : ℕ) (X : Kx a) (Y : Kx b) (_hn : 1 ≤ n)
    (hx : IsClosedManifold X n) (hy : IsClosedManifold Y n)
    (sk : SkeletonIso X Y (n / 2 + 1)) : Iso X Y :=
  of_homology hx.1 hy.1 (all_links hx) (all_links hy) sk
end Reconstruction

theorem OMA.solution : type_of% @OMA.S_mo_354270.main :=
  ⟨Reconstruction.closed_upper, Stacked.lower⟩
