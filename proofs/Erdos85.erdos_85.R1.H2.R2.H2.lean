import OMAReductions.R_Erdos85_erdos_85_R1_H2_R2

/-
# Erdős 85. Square-field interval and gap components

Credit: @lastguru-net.

At a power of four, a separated regular witness cannot occur below the window.
The argument uses the trace of the sign of a rank-one adjustment of the
adjacency matrix, computed by polynomial interpolation.

This file formalizes the positive interval reported in Yi Yu,
Constant Intervals for the Minimum-Degree Threshold in Erdos Problem 85,
https://doi.org/10.5281/zenodo.24699876, in the lower-bound direction.
The determinant construction bounds the first occurrence of degree q.
The theorem square_endpoint is conditional on a lower bound for that order.
-/

/- A coordinate model of the affine determinant graph with ideal points of
non-subfield slopes. The interval construction keeps points outside the subplane. -/
namespace Square85
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F]

abbrev Point (F : Type) := (F × F) ⊕ F

def cross (u v : F × F) : F := u.1 * v.2 - u.2 * v.1

def Rel : Point F → Point F → Prop
  | .inl u, .inl v => cross u v = 1
  | .inl u, .inr a => u.1 ≠ 0 ∧ u.2 = a * u.1
  | .inr a, .inl u => u.1 ≠ 0 ∧ u.2 = a * u.1
  | .inr _, .inr _ => False

def Outside (K : Subfield F) : Point F → Prop
  | .inl u => ¬(u.1 ∈ K ∧ u.2 ∈ K)
  | .inr a => a ∉ K

def points [Fintype F] (K : Subfield F) : Finset (Point F) := univ.filter (Outside K)

@[simp] theorem mem_points [Fintype F] (K : Subfield F) (x : Point F) :
    x ∈ points K ↔ Outside K x := by simp [points]

end
end Square85

/- A quadratic finite-field extension in characteristic two. -/
namespace Square85
open scoped Classical

/-- Embed the field of order 2^r in the field of order (2^r)^2. -/
theorem withSquareField {P : Prop} {r : ℕ} (hr : 0 < r)
    (h : ∀ (F : Type) [Field F] [Fintype F] [CharP F 2] (K : Subfield F),
      Fintype.card F = (2 ^ r) ^ 2 → Fintype.card K = 2 ^ r → P) : P := by
  have hr₂ : r * 2 ≠ 0 := by omega
  obtain ⟨f⟩ : Nonempty (GaloisField 2 r →ₐ[ZMod 2] GaloisField 2 (r * 2)) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank 2 hr.ne', GaloisField.finrank 2 hr₂]
      exact dvd_mul_right r 2)
  let : Fintype (GaloisField 2 (r * 2)) := Fintype.ofFinite _
  apply h (GaloisField 2 (r * 2)) f.toRingHom.fieldRange
  · rw [Fintype.card_eq_nat_card, GaloisField.card 2 _ hr₂, pow_mul]
  · rw [Fintype.card_eq_nat_card,
      ← Nat.card_congr f.toRingHom.rangeRestrictFieldEquiv.toEquiv,
      GaloisField.card 2 _ hr.ne']

end Square85

/- Distinct points have at most one common neighbor in the determinant model. -/
namespace Square85
open Finset

variable {F : Type} [Field F]

theorem cross_coords {x y a : F × F}
    (hx : cross x a = 1) (hy : cross y a = 1) :
    cross y x * a.1 = x.1 - y.1 ∧ cross y x * a.2 = x.2 - y.2 := by
  unfold cross at *
  constructor
  · linear_combination x.1 * hy - y.1 * hx
  · linear_combination x.2 * hy - y.2 * hx

theorem aff_common {x y a b : F × F} (h : x ≠ y)
    (hxa : cross x a = 1) (hya : cross y a = 1)
    (hxb : cross x b = 1) (hyb : cross y b = 1) : a = b := by
  obtain ⟨ha, ha'⟩ := cross_coords hxa hya
  obtain ⟨hb, hb'⟩ := cross_coords hxb hyb
  have hn : cross y x ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at ha ha'
    exact h (Prod.ext (sub_eq_zero.mp ha.symm) (sub_eq_zero.mp ha'.symm))
  exact Prod.ext (mul_left_cancel₀ hn (ha.trans hb.symm))
    (mul_left_cancel₀ hn (ha'.trans hb'.symm))

theorem ideal_common {x : Point F} {a b : F}
    (ha : Rel x (.inr a)) (hb : Rel x (.inr b)) : a = b := by
  cases x with
  | inr _ => exact False.elim ha
  | inl x =>
    simp only [Rel] at ha hb
    exact mul_right_cancel₀ ha.1 (ha.2.symm.trans hb.2)

theorem mixed_common {x y : Point F} {a : F × F} {b : F}
    (hxa : Rel x (.inl a)) (hya : Rel y (.inl a))
    (hxb : Rel x (.inr b)) (hyb : Rel y (.inr b)) : x = y := by
  cases x with
  | inr _ => exact False.elim hxb
  | inl x =>
    cases y with
    | inr _ => exact False.elim hyb
    | inl y =>
      simp only [Rel] at hxa hya hxb hyb
      have hz : cross y x = 0 := by unfold cross; rw [hxb.2, hyb.2]; ring
      obtain ⟨ha, ha'⟩ := cross_coords hxa hya
      rw [hz, zero_mul] at ha ha'
      exact congrArg Sum.inl (Prod.ext (sub_eq_zero.mp ha.symm) (sub_eq_zero.mp ha'.symm))

theorem rel_irrefl (x : Point F) : ¬ Rel x x := by
  cases x with
  | inr _ => exact id
  | inl x => simp [Rel, cross, mul_comm]

variable [CharP F 2]

theorem rel_symm {x y : Point F} : Rel x y → Rel y x := by
  cases x with
  | inr _ => cases y <;> exact id
  | inl x =>
    cases y with
    | inr _ => exact id
    | inl y =>
      simp only [Rel]
      intro h
      have h₂ : (1 : F) + 1 = 0 := by simpa [one_add_one_eq_two] using CharP.cast_eq_zero F 2
      calc
        cross y x = -cross x y := by unfold cross; ring
        _ = 1 := by rw [h]; exact neg_eq_iff_add_eq_zero.mpr h₂

theorem rel_unique {x y a b : Point F} (h : x ≠ y) (hxa : Rel x a) (hya : Rel y a)
    (hxb : Rel x b) (hyb : Rel y b) : a = b := by
  cases a with
  | inr a =>
    cases b with
    | inr b => exact congrArg Sum.inr (ideal_common hxa hxb)
    | inl b => exact False.elim (h (mixed_common hxb hyb hxa hya))
  | inl a =>
    cases b with
    | inr b => exact False.elim (h (mixed_common hxa hya hxb hyb))
    | inl b =>
      cases x with
      | inr x =>
        cases y with
        | inr y => exact False.elim (h (congrArg Sum.inr (ideal_common (rel_symm hxa) (rel_symm hya))))
        | inl y => exact mixed_common (rel_symm hya) (rel_symm hyb) (rel_symm hxa) (rel_symm hxb)
      | inl x =>
        cases y with
        | inr y => exact mixed_common (rel_symm hxa) (rel_symm hxb) (rel_symm hya) (rel_symm hyb)
        | inl y =>
          exact congrArg Sum.inl (aff_common (fun hxy => h (congrArg Sum.inl hxy)) hxa hya hxb hyb)

end Square85

/- Counting the points outside a subplane and the degree of an exterior ideal point. -/
namespace Square85
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F]

theorem points_card (K : Subfield F) [Fintype K] :
    (points K).card + (Fintype.card K * Fintype.card K + Fintype.card K) =
      Fintype.card F * Fintype.card F + Fintype.card F := by
  let i : Point K → Point F := Sum.map (fun v => (v.1.val, v.2.val)) Subtype.val
  have hi : Function.Injective i := by
    rintro (⟨a,b⟩ | a) (⟨c,d⟩ | c) h <;> simp only [i, Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
      Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
    · exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · exact Subtype.ext h
  have hc : (univ.filter (fun x => ¬ Outside K x)).card = Fintype.card (Point K) := by
    rw [← card_univ]
    symm
    refine card_bij (fun u _ => i u) ?_ (fun _ _ _ _ h => hi h) ?_
    · rintro (⟨a,b⟩ | a) _ <;> simp [i, Outside]
    · rintro (⟨a,b⟩ | a) h
      · simp [Outside] at h
        exact ⟨.inl (⟨a,h.1⟩,⟨b,h.2⟩), mem_univ _, rfl⟩
      · simp [Outside] at h
        exact ⟨.inr ⟨a,h⟩, mem_univ _, rfl⟩
  have h := card_filter_add_card_filter_not (s := univ) (Outside K)
  rw [hc, card_univ] at h
  simpa only [points, Point, Fintype.card_sum, Fintype.card_prod] using h

theorem ideal_degree (K : Subfield F) {a : F} (ha : a ∉ K) :
    ((points K).filter (Rel (.inr a))).card = Fintype.card F - 1 := by
  classical
  have hs : (univ.erase (0 : F)).card = Fintype.card F - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  rw [← hs]
  symm
  refine card_bij (fun t _ => .inl (t, a*t)) ?_ ?_ ?_
  · intro t ht
    have ht0 := (mem_erase.mp ht).1
    refine mem_filter.mpr ⟨(mem_points ..).mpr ?_, ht0, rfl⟩
    rintro ⟨h, h'⟩
    exact ha (by simpa [ht0] using K.div_mem h' h)
  · intro t _ u _ h
    exact congrArg Prod.fst (Sum.inl.inj h)
  · rintro (⟨t,v⟩ | b) h
    · obtain ⟨_, ht, hv⟩ := mem_filter.mp h
      exact ⟨t, mem_erase.mpr ⟨ht, mem_univ _⟩, by rw [show v = a*t from hv]⟩
    · exact False.elim (mem_filter.mp h).2

end
end Square85

/- The affine degree bound by parametrizing a determinant-one line. -/
namespace Square85
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
/-- If a point on the polar line lies in the subplane, no nonzero multiple
of the pole can have both coordinates in the subfield. -/
theorem scalar_zero (K : Subfield F) (u v : F × F)
    (hu : Outside K (.inl u)) (hv : v.1 ∈ K ∧ v.2 ∈ K)
    (h : cross u v = 1) (t : F) (h₁ : t * u.1 ∈ K) (h₂ : t * u.2 ∈ K) : t = 0 := by
  have ht : t ∈ K := by
    have e : t * u.1 * v.2 - t * u.2 * v.1 = t := by
      rw [mul_assoc, mul_assoc t u.2, ← mul_sub]
      change t * cross u v = t
      rw [h, mul_one]
    rw [← e]
    exact K.sub_mem (K.mul_mem h₁ hv.2) (K.mul_mem h₂ hv.1)
  by_contra ht0
  apply hu
  constructor
  · simpa only [mul_comm t u.1, mul_div_cancel_right₀ _ ht0] using K.div_mem h₁ ht
  · simpa only [mul_comm t u.2, mul_div_cancel_right₀ _ ht0] using K.div_mem h₂ ht

omit [Fintype F] [CharP F 2] in
/-- When the affine line loses a point to the subplane, its ideal point
has a finite slope outside the subfield. -/
theorem affine_ideal (K : Subfield F) (u v : F × F)
    (hu : Outside K (.inl u)) (hv : v.1 ∈ K ∧ v.2 ∈ K)
    (h : cross u v = 1) : u.1 ≠ 0 ∧ u.2 / u.1 ∉ K := by
  have h₁ : u.1 ≠ 0 := by
    intro hz
    have h₂ : u.2 ≠ 0 := by
      intro hz'
      exact hu ⟨hz ▸ K.zero_mem, hz' ▸ K.zero_mem⟩
    apply inv_ne_zero h₂
    exact scalar_zero K u v hu hv h _ (by rw [hz, mul_zero]; exact K.zero_mem)
      (by rw [inv_mul_cancel₀ h₂]; exact K.one_mem)
  refine ⟨h₁, fun hm ↦ inv_ne_zero h₁ ?_⟩
  exact scalar_zero K u v hu hv h _ (by rw [inv_mul_cancel₀ h₁]; exact K.one_mem)
    (by rw [mul_comm, ← div_eq_mul_inv]; exact hm)

omit [CharP F 2] in
theorem affine_degree (K : Subfield F) (u : F × F) (hu : Outside K (.inl u)) :
    Fintype.card F ≤ ((points K).filter (Rel (.inl u))).card := by
  obtain ⟨w, hw⟩ : ∃ w : F × F, cross u w = 1 := by
    by_cases h : u.1 = 0
    · have h' : u.2 ≠ 0 := fun h₂ ↦ hu ⟨h ▸ K.zero_mem, h₂ ▸ K.zero_mem⟩
      exact ⟨(-u.2⁻¹, 0), by simp [cross, mul_inv_cancel₀ h']⟩
    · exact ⟨(0, u.1⁻¹), by simp [cross, mul_inv_cancel₀ h]⟩
  let v (t : F) : F × F := (w.1 + t * u.1, w.2 + t * u.2)
  have hv (t : F) : cross u (v t) = 1 := by
    calc
      _ = cross u w := by unfold cross v; dsimp; ring
      _ = 1 := hw
  let inside (t : F) := (v t).1 ∈ K ∧ (v t).2 ∈ K
  let f (t : F) : Point F := if inside t then .inr (u.2 / u.1) else .inl (v t)
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro t _
    change f t ∈ (points K).filter (Rel (.inl u))
    rw [mem_filter, mem_points]
    unfold f
    split
    · next ht =>
        obtain ⟨h₁, hs⟩ := affine_ideal K u (v t) hu ht (hv t)
        exact ⟨hs, h₁, (div_mul_cancel₀ _ h₁).symm⟩
    · next ht => exact ⟨ht, hv t⟩
  · intro s _ t _ he
    unfold f at he
    split at he <;> split at he
    · next hs ht =>
        apply sub_eq_zero.mp
        apply scalar_zero K u (v s) hu hs (hv s)
        · have e : (s - t) * u.1 = (v s).1 - (v t).1 := by dsimp [v]; ring
          rw [e]
          exact K.sub_mem hs.1 ht.1
        · have e : (s - t) * u.2 = (v s).2 - (v t).2 := by dsimp [v]; ring
          rw [e]
          exact K.sub_mem hs.2 ht.2
    · contradiction
    · contradiction
    · have e := Sum.inl.inj he
      by_cases h : u.1 = 0
      · have h' : u.2 ≠ 0 := fun h₂ ↦ hu ⟨h ▸ K.zero_mem, h₂ ▸ K.zero_mem⟩
        exact mul_right_cancel₀ h' (add_left_cancel (congrArg Prod.snd e))
      · exact mul_right_cancel₀ h (add_left_cancel (congrArg Prod.fst e))

end
end Square85

/- The interval construction and its consequence at the first record. -/
namespace Square85
open SimpleGraph Finset OMA.R_Erdos85_erdos_85_R1
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [CharP F 2]

/-- Relabel the retained points by the initial segment required by Erdős 85. -/
theorem realize (R : Finset (Point F)) {d n : ℕ} (hn : 0 < n) (hc : R.card = n)
    (hd : ∀ x ∈ R, d ≤ (R.filter (Rel x)).card) : d < Erdos85.f n := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card R = n by simpa using hc)).symm
  let f (i : Fin n) : Point F := (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let H : SimpleGraph (Fin n) :=
    { Adj := fun i j => Rel (f i) (f j)
      symm := ⟨fun _ _ => rel_symm⟩
      loopless := ⟨fun i => rel_irrefl (f i)⟩ }
  apply lt_threshold_iff.mpr
  refine ⟨H, ?_, ?_⟩
  · rintro ⟨p⟩
    have a := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
    have b := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
    have c := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
    have z := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)
    have u := inj.ne (p.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    have v := inj.ne (p.injective.ne (by decide : (1 : Fin 4) ≠ 3))
    exact v (rel_unique u a b.symm z.symm c)
  · have : NeZero n := ⟨hn.ne'⟩
    apply H.le_minDegree_of_forall_le_degree
    intro i
    rw [← H.card_neighborFinset_eq_degree i]
    apply (hd (f i) (e i).property).trans
    let l (x : Point F) : Fin n := if hx : x ∈ R then e.symm ⟨x,hx⟩ else i
    have lift {x : Point F} (hx : x ∈ R.filter (Rel (f i))) : f (l x) = x := by
      simp [l, f, (mem_filter.mp hx).1]
    apply card_le_card_of_injOn l
    · intro x hx
      apply (H.mem_neighborFinset _ _).mpr
      change Rel (f i) (f (l x))
      rw [lift hx]
      exact (mem_filter.mp hx).2
    · intro a ha b hb h
      exact (lift ha).symm.trans ((congrArg f h).trans (lift hb))

omit [CharP F 2] in
/-- The nonzero points in one direction have no edges between them. -/
theorem independent {a : F} {x y : Point F} (hx : Rel (.inr a) x)
    (hy : Rel (.inr a) y) : ¬ Rel x y := by
  cases x with
  | inr _ => exact False.elim hx
  | inl u =>
    cases y with
    | inr _ => exact False.elim hy
    | inl v =>
      have hz : cross u v = 0 := by
        unfold cross
        rw [hx.2, hy.2]
        ring
      exact fun he => zero_ne_one (hz.symm.trans he)

variable [Fintype F]

/-- Remove one exterior ideal point and any subset of its ray, or remove nothing. -/
theorem truncate (K : Subfield F) (a : F) (ha : a ∉ K) (h : ℕ)
    (hh : h ≤ Fintype.card F) :
    ∃ R ⊆ points K, R.card = (points K).card - h ∧
      ∀ x ∈ R, Fintype.card F - 1 ≤ (R.filter (Rel x)).card := by
  cases h with
  | zero =>
    refine ⟨points K, Subset.rfl, rfl, ?_⟩
    rintro (u | b) hx
    · exact (Nat.sub_le ..).trans (affine_degree K u ((mem_points ..).mp hx))
    · exact (ideal_degree K (a := b) ((mem_points ..).mp hx)).ge
  | succ h =>
    let v : Point F := .inr a
    have hv : v ∈ points K := (mem_points ..).mpr ha
    obtain ⟨T, ht, hc⟩ := exists_subset_card_eq
      (show h ≤ ((points K).filter (Rel v)).card by
        rw [ideal_degree K ha]
        omega)
    have ht' {x} (hx : x ∈ T) : Rel v x := (mem_filter.mp (ht hx)).2
    have hvT : v ∉ T := fun h' => rel_irrefl v (ht' h')
    let S := insert v T
    have hs : S ⊆ points K := insert_subset hv (ht.trans (filter_subset ..))
    refine ⟨points K \ S, sdiff_subset, ?_, ?_⟩
    · rw [card_sdiff_of_subset hs, show S.card = h+1 by
        rw [show S = insert v T from rfl, card_insert_of_notMem hvT, hc]]
    intro x hx
    obtain ⟨hxp,hxs⟩ := mem_sdiff.mp hx
    have hxv : x ≠ v := fun h' => hxs (h' ▸ mem_insert_self ..)
    let B := (points K).filter (Rel x)
    have hf : (points K \ S).filter (Rel x) = B \ S := by
      ext z
      simp only [B, mem_sdiff, mem_filter]
      tauto
    rw [hf]
    have hc' := card_sdiff_add_card_inter B S
    have hb {z} (hz : z ∈ B ∩ S) : Rel x z ∧ (z = v ∨ Rel v z) := by
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
      exact ⟨(mem_filter.mp h₁).2, (mem_insert.mp h₂).imp_right ht'⟩
    cases x with
    | inr b =>
      have hn : (B ∩ S).card = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hz', rfl | hz''⟩ := hb hz
        · exact hz'
        cases z with
        | inr _ => exact hz'
        | inl u =>
          have he : b * u.1 = a * u.1 := hz'.2.symm.trans hz''.2
          exact hxv (congrArg Sum.inr (mul_right_cancel₀ hz'.1 he))
      have hB : B.card = Fintype.card F - 1 :=
        ideal_degree K (a := b) ((mem_points ..).mp hxp)
      omega
    | inl u =>
      have hn : (B ∩ S).card ≤ 1 := by
        apply card_le_one.mpr
        intro y hy z hz
        obtain ⟨hy', hyv | hvy⟩ := hb hy <;> obtain ⟨hz', hzv | hvz⟩ := hb hz
        · exact hyv.trans hzv.symm
        · subst y
          exact (independent (rel_symm hy') hvz hz').elim
        · subst z
          exact (independent (rel_symm hz') hvy hy').elim
        · exact rel_unique hxv hy' hvy hz' hvz
      have hB : Fintype.card F ≤ B.card := affine_degree K u ((mem_points ..).mp hxp)
      omega

end
end Square85

/- An interval at square field orders, the determinant upper bound on the first
record, and the conditional endpoint for the parent step. -/
namespace Square85
open SimpleGraph Finset
open scoped Classical
noncomputable section

/-- Direct construction at every order of the single-subplane interval. -/
theorem square_interval {k q n : ℕ} (hk : 0 < k) (hq : q = (2^k)^2)
    (lo : q^2 - q - 2^k ≤ n) (hi : n ≤ q^2 - 2^k) :
    q - 1 < Erdos85.f n := by
  apply withSquareField hk
  intro F _ _ _ K hF hK
  rw [← hq] at hF
  have hs : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (n := 2) (by omega) hk
  have hsq : 2^k < q := by rw [hq]; nlinarith
  have h4 : 4 ≤ q := by rw [hq]; nlinarith
  have hl : 3*q ≤ q^2 := by nlinarith
  have hn : 0 < n := by omega
  obtain ⟨a, ha⟩ : ∃ a : F, a ∉ K := by
    by_contra! h
    have := Fintype.card_le_of_injective (fun a : F => (⟨a,h a⟩ : K))
      (fun a b e => congrArg Subtype.val e)
    omega
  have hc : (points K).card = q^2 - 2^k := by
    have := points_card K
    rw [hF, hK, ← pow_two, ← hq, ← pow_two] at this
    omega
  obtain ⟨R, _, hR, hd⟩ := truncate K a ha (q^2 - 2^k - n) (by omega)
  rw [hF] at hd
  exact realize R hn (by omega) hd

/-- The nonzero affine vectors support degree q at order q²-1. -/
theorem determinant (F : Type) [Field F] [Fintype F] [CharP F 2] {q : ℕ}
    (hF : Fintype.card F = q) : q < Erdos85.f (q^2 - 1) := by
  classical
  let R : Finset (Point F) := (univ.erase ((0,0) : F × F)).image Sum.inl
  have hq : 2 ≤ q := hF ▸ Fintype.one_lt_card
  have hn : 0 < q^2 - 1 := by
    have : 4 ≤ q^2 := by nlinarith
    omega
  have hc : R.card = q^2 - 1 := by
    unfold R
    rw [card_image_of_injective _ Sum.inl_injective, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_prod, hF, pow_two]
  apply realize R hn hc
  intro p hp
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
  have hne := (mem_erase.mp hu).1
  obtain ⟨w, hw⟩ : ∃ w : F × F, cross u w = 1 := by
    by_cases h : u.1 = 0
    · have h' : u.2 ≠ 0 := fun h₂ => hne (Prod.ext h h₂)
      exact ⟨(-u.2⁻¹, 0), by simp [cross, mul_inv_cancel₀ h']⟩
    · exact ⟨(0, u.1⁻¹), by simp [cross, mul_inv_cancel₀ h]⟩
  let v (t : F) : F × F := (w.1 + t * u.1, w.2 + t * u.2)
  have hv (t : F) : cross u (v t) = 1 := by
    calc
      _ = cross u w := by unfold cross v; dsimp; ring
      _ = 1 := hw
  rw [← hF, ← card_univ]
  refine card_le_card_of_injOn (fun t => Sum.inl (v t)) ?_ ?_
  · intro t _
    refine mem_filter.mpr ⟨mem_image.mpr ⟨v t, mem_erase.mpr ⟨?_, mem_univ _⟩, rfl⟩, hv t⟩
    intro ht
    have := hv t
    simp [ht, cross] at this
  · intro a _ b _ he
    have e := Sum.inl.inj he
    by_cases h : u.1 = 0
    · have h' : u.2 ≠ 0 := fun h₂ => hne (Prod.ext h h₂)
      exact mul_right_cancel₀ h' (add_left_cancel (congrArg Prod.snd e))
    · exact mul_right_cancel₀ h (add_left_cancel (congrArg Prod.fst e))

/-- The outstanding order in R1.H2 is attained if the first degree-q
witness is no earlier than q²-√q, for q a power of four. -/
theorem square_endpoint {k q M : ℕ} (hk : 0 < k) (hq : q = (2^k)^2)
    (first : ∀ j < M, Erdos85.f j ≤ q) (hl : q^2 - 2^k ≤ M) :
    q - 1 < Erdos85.f (M - q) := by
  have hu : M ≤ q^2 - 1 := by
    by_contra! h
    apply withSquareField hk
    intro F _ _ _ _ hF _
    exact (determinant F (hF.trans hq.symm)).not_ge (first _ h)
  have hs : 2 ^ k ≤ q := by rw [hq]; exact Nat.le_self_pow (by decide) _
  apply square_interval hk hq <;> omega

end
end Square85
/-
# An endpoint criterion from components of the missing common-neighbor relation

We prove a lower bound for regular graphs of degree a power of two if every
component of the missing-pair graph is independent in the original graph.
For powers of four, the required order in Erdős 85 R1.H2 follows if one
first witness has this property. No assumption of equal component sizes or
completeness is used in the main result.
-/

namespace Square85
open SimpleGraph Matrix
open scoped Classical
noncomputable section

def Gap {M : ℕ} (G : SimpleGraph (Fin M)) (x y : Fin M) : Prop :=
  x = y ∨ ¬∃ z, G.Adj x z ∧ G.Adj y z

abbrev Mat (M : ℕ) := Matrix (Fin M) (Fin M) ℝ

def Ones (M : ℕ) : Mat M := Matrix.of (fun _ _ => 1)

end
end Square85

namespace Square85
open Matrix
noncomputable section

/-- An idempotent matrix has the dimension of its image as its trace. -/
theorem proj_trace {M : ℕ} (C : Mat M) (hc : C * C = C) :
    ∃ t : ℕ, C.trace = t := by
  have he : IsIdempotentElem C.toLin' := by
    change C.toLin' * C.toLin' = C.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hc]
  refine ⟨Module.finrank ℝ (LinearMap.range C.toLin'), ?_⟩
  rw [← Matrix.trace_toLin'_eq]
  exact ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr he).trace

/-- On the image of C, the positive-eigenspace projection of V is (C + V)/2. -/
theorem split_trace {M : ℕ} (C V : Mat M) (hc : C * C = C) (hcv : C * V = V)
    (hvc : V * C = V) (hv : V * V = C) :
    ∃ t : ℕ, C.trace + V.trace = 2 * (t : ℝ) := by
  have hp : ((1 / 2 : ℝ) • (C + V)) * ((1 / 2 : ℝ) • (C + V)) =
      (1 / 2 : ℝ) • (C + V) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, hc, hcv, hvc, hv]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  obtain ⟨t, ht⟩ := proj_trace _ hp
  rw [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul] at ht
  exact ⟨t, by linarith⟩

end
end Square85

namespace Square85
open Matrix Finset

/-- A nonnegative matrix with constant row sum cannot have a larger real eigenvalue. -/
theorem diff_unit {M D a : ℕ} (P : Mat M) (hP : ∀ i j, 0 ≤ P i j)
    (hp : ∀ i, ∑ j, P i j = (a : ℝ)) (hlt : a < D) :
    IsUnit ((D : ℝ) • (1 : Mat M) - P) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hz
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at he
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j => |v j|) ⟨k, mem_univ _⟩
  have hpos : 0 < |v i| := (abs_pos.mpr hk).trans_le (hi k (mem_univ _))
  have hlt' : (a : ℝ) < D := by exact_mod_cast hlt
  apply (mul_lt_mul_of_pos_right hlt' hpos).not_ge
  calc
    (D : ℝ) * |v i| = |((D : ℝ) • v) i| := by simp
    _ = |∑ j, P i j * v j| := by rw [he]; rfl
    _ ≤ ∑ j, |P i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * |v i| := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [abs_mul, abs_of_nonneg (hP i j)]
      exact mul_le_mul_of_nonneg_left (hi j hj) (hP i j)
    _ = (a : ℝ) * |v i| := by rw [← sum_mul, hp]

end Square85

namespace Square85
open Matrix
open scoped Classical
noncomputable section

/-- Interpolate the inverse square root on the squared eigenvalues, with
one additional prescribed node at the square of a positive scalar. -/
theorem sign_interpolation {M : ℕ} (B : Mat M) (hB : B.IsHermitian) (hu : IsUnit B)
    (s : ℝ) (hs : 0 < s) :
    ∃ f : Polynomial ℝ, f.eval (s * s) = s⁻¹ ∧
      (B * Polynomial.aeval (B * B) f) * (B * Polynomial.aeval (B * B) f) = 1 := by
  let d := hB.eigenvalues
  have hd (i : Fin M) : d i ≠ 0 := by
    intro hi
    have hm : d i ∈ spectrum ℝ B := hB.eigenvalues_mem_spectrum_real i
    rw [hi] at hm
    exact (spectrum.zero_notMem_iff ℝ).mpr hu hm
  let nodes := insert (s * s) (Finset.univ.image fun i ↦ d i * d i)
  let f := Lagrange.interpolate nodes id (fun x ↦ (Real.sqrt x)⁻¹)
  have hf (x : ℝ) (hx : x ∈ nodes) : f.eval x = (Real.sqrt x)⁻¹ :=
    Lagrange.eval_interpolate_at_node (v := id) (fun y ↦ (Real.sqrt y)⁻¹)
      (fun _ _ _ _ he ↦ he) hx
  refine ⟨f, ?_, ?_⟩
  · rw [hf _ (Finset.mem_insert_self _ _), Real.sqrt_mul_self hs.le]
  have hp : (d * Polynomial.aeval (d * d) f) * (d * Polynomial.aeval (d * d) f) = 1 := by
    funext i
    have hi : d i * d i ∈ nodes :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp only [Pi.mul_apply, Polynomial.aeval_pi_apply₂, Polynomial.coe_aeval_eq_eval, Pi.one_apply]
    rw [hf _ hi, ← sq, mul_pow, inv_pow, Real.sq_sqrt (mul_self_nonneg _), sq,
      mul_inv_cancel₀ (mul_ne_zero (hd i) (hd i))]
  let φ : (Fin M → ℝ) →ₐ[ℝ] Mat M :=
    (Unitary.conjStarAlgAut ℝ _ hB.eigenvectorUnitary).toAlgEquiv.toAlgHom.comp
      (Matrix.diagonalAlgHom ℝ)
  have hφ : B = φ d := by
    have h := hB.spectral_theorem
    rw [RCLike.ofReal_real_eq_id, Function.id_comp] at h
    exact h
  rw [hφ, ← map_mul, Polynomial.aeval_algHom_apply, ← map_mul, ← map_mul, hp, map_one]

end
end Square85

namespace Square85
open Matrix Polynomial

/-- Polynomial evaluation preserves support in the reflexive transitive closure.
If the opposite support of A misses that closure, the product has zero diagonal. -/
theorem clean_trace {M : ℕ} (R : Fin M → Fin M → Prop) (A L : Mat M)
    (ha : ∀ i j, A i j ≠ 0 → ¬ Relation.ReflTransGen R i j)
    (hl : ∀ i j, L i j ≠ 0 → Relation.ReflTransGen R j i)
    (f : Polynomial ℝ) : (A * aeval L f).trace = 0 := by
  have vanish : ∀ i j, ¬ Relation.ReflTransGen R j i → (aeval L f) i j = 0 := by
    induction f using Polynomial.induction_on with
    | C a =>
      intro i j h
      have hne : i ≠ j := by rintro rfl; exact h .refl
      rw [aeval_C, Matrix.algebraMap_matrix_apply, if_neg hne]
    | add f g hf hg =>
      intro i j h
      rw [map_add, Matrix.add_apply, hf i j h, hg i j h, add_zero]
    | monomial n a ih =>
      intro i j h
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : L k j = 0
      · exact mul_eq_zero_of_right _ hk
      · exact mul_eq_zero_of_left (ih i k (fun hki => h ((hl k j hk).trans hki))) _
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : A i j = 0
  · exact mul_eq_zero_of_left h _
  · exact mul_eq_zero_of_right _ (vanish j i (ha i j h))

end Square85

namespace Square85
open SimpleGraph Matrix Finset
open scoped Classical
noncomputable section

-- Adapted from sw_unique_common in Erdos85.erdos_85.R1.H2.R2.
lemma gd_unique_common {V : Type*} (G : SimpleGraph V) (hG : ¬ cycleGraph 4 ⊑ G)
    {v x a b : V} (hvx : v ≠ x) (hva : G.Adj v a) (hxa : G.Adj x a)
    (hvb : G.Adj v b) (hxb : G.Adj x b) : a = b := by
  by_contra hab
  let p : Fin 4 → V := ![v, a, x, b]
  have hpair : ∀ i j : Fin 4, p i = p j → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, hvx, hvx.symm, hab, Ne.symm hab,
      hva.ne, hva.ne.symm, hxa.ne, hxa.ne.symm, hvb.ne, hvb.ne.symm, hxb.ne, hxb.ne.symm]
  apply hG
  refine ⟨⟨⟨p, ?_⟩, fun {i j} => hpair i j⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact hva | exact hva.symm | exact hxa | exact hxa.symm
    | exact hvb | exact hvb.symm | exact hxb | exact hxb.symm
    | exact False.elim ((by decide : ¬ _) hij)

variable {M D : ℕ}

def gapMatrix (G : SimpleGraph (Fin M)) : Mat M :=
  Matrix.of fun i j => if Gap G i j then 1 else 0

theorem gapSymm {G : SimpleGraph (Fin M)} {i j : Fin M} : Gap G i j → Gap G j i := by
  rintro (rfl | h)
  · exact Or.inl rfl
  · exact Or.inr fun ⟨u, hju, hiu⟩ => h ⟨u, hiu, hju⟩

theorem gd_row (G : SimpleGraph (Fin M)) (reg : G.IsRegularOfDegree D) (i : Fin M) :
    ∑ j, adjMatrix ℝ G i j = D := by
  have hn : G.neighborFinset i = univ.filter (G.Adj i) := by ext; simp
  rw [← reg i, ← card_neighborFinset_eq_degree, hn, Finset.card_filter]
  simp [adjMatrix_apply]

theorem gd_mul (G : SimpleGraph (Fin M)) (hf : ¬ cycleGraph 4 ⊑ G)
    (reg : G.IsRegularOfDegree D) :
    adjMatrix ℝ G * adjMatrix ℝ G = (D : ℝ) • (1 : Mat M) + Ones M - gapMatrix G := by
  ext i j
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    have hr : Gap G i i := Or.inl rfl
    simp only [Ones, gapMatrix, Matrix.of_apply, if_pos hr, if_true, mul_one,
      add_sub_cancel_right]
    rw [← gd_row G reg i]
    apply sum_congr rfl
    intro k _
    by_cases hk : G.Adj i k
    · simp [adjMatrix_apply, hk, hk.symm]
    · simp [adjMatrix_apply, hk]
  rw [if_neg h, mul_zero, zero_add]
  by_cases hg : Gap G i j
  · simp only [Ones, gapMatrix, Matrix.of_apply, if_pos hg, sub_self]
    apply sum_eq_zero
    intro k _
    by_cases hk : G.Adj i k
    · have hk' : ¬ G.Adj k j := fun e => hg.resolve_left h ⟨k, hk, e.symm⟩
      simp [adjMatrix_apply, hk']
    · simp [adjMatrix_apply, hk]
  · simp only [Ones, gapMatrix, Matrix.of_apply, if_neg hg, sub_zero]
    obtain ⟨z, hiz, hjz⟩ : ∃ z, G.Adj i z ∧ G.Adj j z :=
      Classical.byContradiction fun hn => hg (Or.inr hn)
    rw [sum_eq_single z]
    · simp [adjMatrix_apply, hiz, hjz.symm]
    · intro k _ hne
      by_cases hk : G.Adj i k
      · have hk' : ¬ G.Adj k j :=
          fun e => hne (gd_unique_common G hf h hk e.symm hiz hjz)
        simp [adjMatrix_apply, hk']
      · simp [adjMatrix_apply, hk]
    · simp

theorem gd_sizes (G : SimpleGraph (Fin M)) (hm : 0 < M) (hD : 0 < D)
    (aa : adjMatrix ℝ G * adjMatrix ℝ G = (D : ℝ) • (1 : Mat M) + Ones M - gapMatrix G)
    (aj : adjMatrix ℝ G * Ones M = (D : ℝ) • Ones M) :
    ∃ a : ℕ, M = D * (D - 1) + a ∧ 0 < a ∧ gapMatrix G * Ones M = (a : ℝ) • Ones M := by
  have jj : Ones M * Ones M = (M : ℝ) • Ones M := by
    ext i j
    simp [Ones, Matrix.mul_apply]
  have he := congrArg (fun T : Mat M => T * Ones M) aa
  rw [mul_assoc, aj, Matrix.mul_smul, aj, sub_mul, add_mul, Matrix.smul_mul, one_mul, jj] at he
  have hpx (i j : Fin M) :
      (gapMatrix G * Ones M) i j = (M : ℝ) - (D : ℝ) * ((D : ℝ) - 1) := by
    have hij := congrArg (fun T : Mat M => T i j) he
    have ho (u v : Fin M) : Ones M u v = 1 := rfl
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, ho,
      mul_one] at hij
    linarith
  let i : Fin M := ⟨0, hm⟩
  let a := (univ.filter (Gap G i)).card
  have hapos : 0 < a := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
  have ha : (a : ℝ) = (M : ℝ) - (D : ℝ) * ((D : ℝ) - 1) := by
    rw [← hpx i i]
    simp [a, gapMatrix, Ones, Matrix.mul_apply]
  refine ⟨a, ?_, hapos, ?_⟩
  · apply (Nat.cast_inj (R := ℝ)).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hD, Nat.cast_one, ha]
    ring
  · ext u v
    rw [hpx, ← ha, Matrix.smul_apply]
    simp [Ones]

theorem clean_data {M D : ℕ} (hm : 0 < M) (hD : 0 < D)
    (G : SimpleGraph (Fin M)) (hf : ¬ cycleGraph 4 ⊑ G) (reg : G.IsRegularOfDegree D)
    (clean : ∀ x y, G.Adj x y → ¬ Relation.ReflTransGen (Gap G) x y) :
    ∃ (a : ℕ) (A P : Mat M), M = D * (D - 1) + a ∧ 0 < a ∧ A.IsHermitian ∧
      A * A = (D : ℝ) • (1 : Mat M) + Ones M - P ∧
      A * Ones M = (D : ℝ) • Ones M ∧ Ones M * A = (D : ℝ) • Ones M ∧
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = (a : ℝ)) ∧
      (∀ x y, A x y ≠ 0 → ¬ Relation.ReflTransGen (Gap G) x y) ∧
      (∀ x y, P x y ≠ 0 → Gap G x y) := by
  have aa := gd_mul G hf reg
  have aj : adjMatrix ℝ G * Ones M = (D : ℝ) • Ones M := by
    ext i j
    simpa [Ones, Matrix.mul_apply] using gd_row G reg i
  obtain ⟨a, hsize, hapos, pj⟩ := gd_sizes G hm hD aa aj
  refine ⟨a, adjMatrix ℝ G, gapMatrix G, hsize, hapos, ?_, aa, aj, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    ext i j
    simp [Matrix.conjTranspose_apply, adjMatrix_apply, G.adj_comm j i]
  · ext i j
    have ht (k : Fin M) : adjMatrix ℝ G k j = adjMatrix ℝ G j k := by
      simp only [adjMatrix_apply, G.adj_comm k j]
    simp only [Ones, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      one_mul, mul_one, ht]
    exact gd_row G reg j
  · intro i j
    by_cases h : Gap G i j <;> simp [gapMatrix, h]
  · intro i
    have hh := congrArg (fun T : Mat M => T i i) pj
    simpa [Ones, Matrix.mul_apply] using hh
  · intro x y h
    apply clean x y
    by_contra hn
    exact h (by simp [adjMatrix_apply, hn])
  · intro x y h
    by_contra hn
    exact h (by simp [gapMatrix, hn])

end
end Square85

namespace Square85
open Matrix Polynomial
open scoped Classical
noncomputable section

variable {M : ℕ}

theorem ones_mul : Ones M * Ones M = (M : ℝ) • Ones M := by
  ext i j
  simp [Ones, Matrix.mul_apply]

theorem ones_trace : (Ones M).trace = M := by
  simp [Ones, Matrix.trace]

theorem ones_poly (L : Mat M) (z : ℝ) (hz : Ones M * L = z • Ones M)
    (f : Polynomial ℝ) : Ones M * aeval L f = f.eval z • Ones M := by
  induction f using Polynomial.induction_on with
  | C a => rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, eval_C]
  | add p q hp hq => rw [map_add, mul_add, hp, hq, eval_add, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, ← mul_assoc, ih, aeval_X, Matrix.smul_mul, hz,
      smul_smul]
    simp only [eval_mul, eval_X]

/-- Subtracting the constant part of A² gives a block diagonal matrix.
Replace the constant eigenvalue of A so its square becomes this matrix. -/
theorem adjust {D a : ℕ} (hm : 0 < M) (hd : 0 < D)
    (size : M = D*(D-1)+a) (A P : Mat M)
    (haa : A*A = (D : ℝ) • (1 : Mat M) + Ones M - P)
    (haj : A * Ones M = (D : ℝ) • Ones M)
    (hja : Ones M * A = (D : ℝ) • Ones M)
    (s : ℝ) (hs : s*s = (D : ℝ)-a) :
    let B := A + ((s-D)/M) • Ones M
    B * B = (D : ℝ) • (1 : Mat M) - P ∧ Ones M * B = s • Ones M := by
  have hm0 : (M : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have he : (M : ℝ) = D*((D : ℝ)-1)+a := by
    rw [size, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]
  let c := (s-D)/M
  have hc : c*(M : ℝ) = s-D := div_mul_cancel₀ _ hm0
  have h1 : 1 + (D : ℝ)*c + c*D + c*c*M = 0 := by
    dsimp [c]
    field_simp
    nlinarith
  dsimp only
  constructor
  · rw [add_mul, mul_add, mul_add, haa, Matrix.mul_smul, haj,
      Matrix.smul_mul, hja, Matrix.smul_mul, Matrix.mul_smul, ones_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    change 1 + (D : ℝ)*((s-D)/M) + (s-D)/M*D + (s-D)/M*((s-D)/M)*M = 0 at h1
    linear_combination Ones M i j * h1
  · rw [mul_add, hja, Matrix.mul_smul, ones_mul, smul_smul, div_mul_cancel₀ _ hm0,
      ← add_smul, add_sub_cancel]

theorem clean_signature {D a : ℕ} (hm : 0 < M) (hd : 0 < D) (ha : a < D)
    (size : M = D*(D-1)+a) (A P : Mat M) (hA : A.IsHermitian)
    (haa : A*A = (D : ℝ) • (1 : Mat M) + Ones M - P)
    (haj : A * Ones M = (D : ℝ) • Ones M)
    (hja : Ones M * A = (D : ℝ) • Ones M)
    (hu : IsUnit ((D : ℝ) • (1 : Mat M) - P))
    (ht : ∀ f : Polynomial ℝ, (A * aeval ((D : ℝ) • (1 : Mat M) - P) f).trace = 0) :
    ∃ t : ℕ, D*D = (D-a)*(t*t) ∧ Even (M+1-t) ∧ t ≤ M+1 := by
  have hm0 : (M : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  let s := Real.sqrt ((D : ℝ)-a)
  have hz : (0 : ℝ) < D-a := sub_pos.mpr (by exact_mod_cast ha)
  have hs : 0 < s := Real.sqrt_pos_of_pos hz
  have hs' : s*s = (D : ℝ)-a := Real.mul_self_sqrt hz.le
  let B := A + ((s-D)/M) • Ones M
  have hB : B.IsHermitian := by
    apply hA.add
    apply Matrix.IsHermitian.ext
    intro i j
    simp [Ones]
  obtain ⟨hb, hj⟩ := adjust hm hd size A P haa haj hja s hs'
  have hbu : IsUnit B := by
    have hu' : IsUnit (B^2) := by rw [pow_two, hb]; exact hu
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_pow, isUnit_iff_ne_zero] at hu'
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact fun h => hu' (by rw [h]; norm_num)
  obtain ⟨f, hf, he⟩ := sign_interpolation B hB hbu s hs
  have hv : Ones M * aeval (B*B) f = s⁻¹ • Ones M := by
    have hj' : Ones M * (B*B) = (s*s) • Ones M := by
      rw [← mul_assoc, hj, Matrix.smul_mul, hj, smul_smul]
    rw [ones_poly _ _ hj', hf]
  have htr : (B * aeval (B*B) f).trace = (s-D)/s := by
    have he' : (A * aeval (B*B) f).trace = 0 := by rw [hb]; apply ht
    conv_lhs => arg 1; lhs; unfold B
    rw [add_mul, trace_add, he', zero_add, Matrix.smul_mul, hv, trace_smul,
      trace_smul, ones_trace, smul_eq_mul, smul_eq_mul]
    field_simp
  obtain ⟨l,hl⟩ := split_trace 1 (B * aeval (B*B) f) (one_mul _) (one_mul _) (mul_one _) he
  rw [trace_one, Fintype.card_fin, htr] at hl
  have heq : (D : ℝ) = s*((M : ℝ)+1-2*l) := by
    field_simp at hl
    linarith
  have hlt : 2*l ≤ M+1 := by
    have ht' : 0 < (M : ℝ)+1-2*l := by
      by_contra! h
      have hh := mul_nonpos_of_nonneg_of_nonpos hs.le h
      have : (0 : ℝ) < D := by exact_mod_cast hd
      linarith
    exact_mod_cast (sub_pos.mp ht').le
  refine ⟨M+1-2*l, ?_, ⟨l, by omega⟩, by omega⟩
  have h : (D : ℝ)*D = ((D : ℝ)-a)*((M+1-2*l : ℕ) : ℝ)^2 := by
    rw [Nat.cast_sub hlt]
    push_cast
    calc
      _ = (s * ((M : ℝ) + 1 - 2*l))^2 := by rw [pow_two, ← heq]
      _ = _ := by rw [mul_pow, pow_two s, hs']
  rw [← Nat.cast_sub ha.le, pow_two] at h
  exact_mod_cast h

end
end Square85

namespace Square85
open SimpleGraph OMA.R_Erdos85_erdos_85_R1
open scoped Classical

/-- Components of the graph of pairs without a common neighbor are independent
in the original graph. The components need not be complete. -/
def Separated {M : ℕ} (G : SimpleGraph (Fin M)) : Prop :=
  ∀ x y, G.Adj x y → ¬ Relation.ReflTransGen (Gap G) x y

theorem odd_pow_two_dvd {a k : ℕ} (h : Odd a) (hd : a ∣ 2^k) : a = 1 := by
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  by_cases hi : i = 0
  · rw [hi, pow_zero]
  · exact ((Nat.not_even_iff_odd.mpr h) (even_two.pow_of_ne_zero hi)).elim

/-- In a regular graph of degree a power of two, separation forces at least
the order of the determinant graph. No triangle assumption is required. -/
theorem separated_bound {k D M : ℕ} (hD : D = 2^k) (hm : 0 < M)
    (G : SimpleGraph (Fin M)) (hf : ¬ cycleGraph 4 ⊑ G) (reg : G.IsRegularOfDegree D)
    (hc : Separated G) : D^2 - 1 ≤ M := by
  have hd : 0 < D := by rw [hD]; positivity
  obtain ⟨a,A,P,hsize,ha,hA,haa,haj,hja,hp,hr,hcA,hcP⟩ := clean_data hm hd G hf reg hc
  by_contra! hsmall
  have hh := hsize
  rw [Nat.mul_sub, Nat.mul_one, ← pow_two] at hh
  have hlt : a < D := by omega
  have hpL (i j : Fin M) (h : ((D : ℝ) • (1 : Mat M) - P) i j ≠ 0) :
      Relation.ReflTransGen (Gap G) j i := by
    by_cases he : i = j
    · subst j
      exact .refl
    have hg : Gap G i j := hcP i j (fun h₀ => h (by simp [he, h₀]))
    apply Relation.ReflTransGen.single
    exact Or.inr fun ⟨v,hj,hi⟩ => hg.resolve_left he ⟨v,hi,hj⟩
  have ht := clean_trace (Gap G) A ((D : ℝ) • (1 : Mat M) - P) hcA hpL
  obtain ⟨t, hs, he, ht'⟩ := clean_signature hm hd hlt hsize A P hA haa haj hja
    (diff_unit P hp hr hlt) ht
  have hpow : 2^(k+k) = (D-a)*(t*t) := by rw [pow_add, ← hD, hs]
  have hae : Even (D-a) := by
    by_contra! h
    have e := odd_pow_two_dvd (Nat.not_even_iff_odd.mp h) (show D-a ∣ 2^(k+k) from ⟨_,hpow⟩)
    omega
  have hk : k ≠ 0 := by intro h; rw [h,pow_zero] at hD; omega
  have heD : Even D := hD.symm ▸ even_two.pow_of_ne_zero hk
  have he' := heD.mul_right (D-1)
  have ho : Odd t := by
    rw [Nat.even_iff] at hae heD he he'
    rw [Nat.odd_iff]
    omega
  have et := odd_pow_two_dvd ho (show t ∣ 2^(k+k) by
    rw [hpow]; exact dvd_mul_of_dvd_right (dvd_mul_right t t) (D-a))
  rw [et, one_mul, mul_one] at hs
  have : D ≤ D*D := Nat.le_mul_of_pos_left D hd
  omega

/-- A single separated first witness suffices for the required order. -/
theorem separated_endpoint {k D M : ℕ} (hk : 0 < k) (hD : D = (2^k)^2)
    (first : ∀ j < M, Erdos85.f j ≤ D)
    (G : SimpleGraph (Fin M)) (hf : ¬ cycleGraph 4 ⊑ G) (hg : D ≤ G.minDegree)
    (hc : Separated G) : D-1 < Erdos85.f (M-D) := by
  have hd : 0 < D := by rw [hD]; positivity
  have hm : 0 < M := by
    by_contra! h
    obtain rfl : M = 0 := by omega
    simp at hg
    omega
  have : NeZero M := ⟨hm.ne'⟩
  have hlt : D < M := by simpa using hg.trans_lt G.minDegree_lt_card
  by_contra! hmiss
  have hs : D-1+1 = D := by omega
  obtain ⟨_, reg, _⟩ := obstruction (by omega) (by omega) (by omega) hmiss G hf
    (by rw [hs]; exact hg)
  rw [hs] at reg
  have he : D = 2^(k*2) := by rw [pow_mul, hD]
  have low := separated_bound he hm G hf reg hc
  have : 0 < 2 ^ k := by positivity
  exact hmiss.not_gt (square_endpoint hk hD first (by omega))
end Square85

theorem OMA.solution : OMA.R_Erdos85_erdos_85_R1_H2_R2.H2 := by
  intro k D M hk hd first G hf hg h
  rcases h with low | sep
  · exact Square85.square_endpoint hk hd first low
  · exact Square85.separated_endpoint hk hd first G hf hg sep
