import OMAStatements.S_mo_447584

open OMA.S_mo_447584

namespace OMA.Aux447584

variable {G : Type*} [Group G]

def factors (s : Set G) (x : G × {q : G // q ∈ s} × Bool) : G :=
  x.1 * (if x.2.2 = true then x.2.1.val else x.2.1.val⁻¹) * x.1⁻¹

lemma prod_normal {s : Set G} (c : List (G × {q : G // q ∈ s} × Bool)) :
    (c.map (factors s)).prod ∈ Subgroup.normalClosure s := by
  induction c with
  | nil => exact one_mem _
  | cons x c ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_mem (Subgroup.Normal.conj_mem (inferInstance : (Subgroup.normalClosure s).Normal) _ ?_ _) ih
    have h := Subgroup.subset_normalClosure x.2.1.property
    change (if x.2.2 = true then _ else _) ∈ Subgroup.normalClosure s
    split
    · exact h
    · exact inv_mem h

lemma normal_prod {s : Set G} {x : G} (hx : x ∈ Subgroup.normalClosure s) :
    ∃ c : List (G × {q : G // q ∈ s} × Bool), x = (c.map (factors s)).prod := by
  unfold Subgroup.normalClosure at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨q, hq, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨y, rfl⟩ := isConj_iff.mp hc
    exact ⟨[(y, ⟨q, hq⟩, true)], by simp [factors]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, rfl⟩ := ihx
    obtain ⟨b, rfl⟩ := ihy
    exact ⟨a ++ b, by simp⟩
  | inv x hx ih =>
    obtain ⟨a, rfl⟩ := ih
    clear hx
    induction a with
    | nil => exact ⟨[], by simp⟩
    | cons z a ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b ++ [(z.1, z.2.1, !z.2.2)], ?_⟩
      simp only [List.map_cons, List.prod_cons, mul_inv_rev, hb, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one]
      congr 1
      rcases z with ⟨g, q, b⟩
      cases b <;> simp [factors, mul_inv_rev, mul_assoc]

lemma presents {U V : Type*} (m : U → V → Option ℕ) (v : U) (n : ℕ)
    (ι : G →* Artin m) (hi : Function.Injective ι) (a : Window V v n → G)
    (ha : ∀ s, ι (a s) = PresentedGroup.mk (artinRelators m) (windowWord v s))
    (hgen : Subgroup.closure (Set.range a) = ⊤) : PresentsWindow m v n ι := by
  have hcomm : ι.comp (FreeGroup.lift a) =
      (PresentedGroup.mk (artinRelators m)).comp (FreeGroup.lift (windowWord v : Window V v n → _)) := by
    apply FreeGroup.ext_hom
    intro s
    simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of] using ha s
  have heq (r : FreeGroup (Window V v n)) : FreeGroup.lift a r = 1 ↔ r ∈ windowRelators m v n := by
    constructor
    · intro hr
      apply normal_prod
      apply PresentedGroup.mk_eq_one_iff.mp
      rw [← MonoidHom.comp_apply, ← hcomm, MonoidHom.comp_apply, hr, map_one]
    · intro hr
      obtain ⟨c, hc⟩ := hr
      apply hi
      rw [← MonoidHom.comp_apply, hcomm, MonoidHom.comp_apply, map_one]
      apply PresentedGroup.mk_eq_one_iff.mpr
      rw [hc]
      exact prod_normal c
  let f := PresentedGroup.toGroup (fun r hr => (heq r).mpr hr)
  have hf (s : Window V v n) : f (PresentedGroup.of s) = a s := PresentedGroup.toGroup.of _
  have hfi : Function.Injective f := by
    intro x y h
    apply eq_of_mul_inv_eq_one
    obtain ⟨r, hr⟩ := PresentedGroup.mk_surjective (windowRelators m v n) (x * y⁻¹)
    rw [← hr]
    apply PresentedGroup.one_of_mem
    apply (heq r).mp
    change f (PresentedGroup.mk (windowRelators m v n) r) = 1
    rw [hr, map_mul, map_inv, h, mul_inv_cancel]
  have hfs : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hgen]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨s, rfl⟩
    exact ⟨PresentedGroup.of s, hf s⟩
  refine ⟨MulEquiv.ofBijective f ⟨hfi, hfs⟩, ?_⟩
  intro s
  change ι (f (PresentedGroup.of s)) = _
  rw [hf, ha]

lemma gen_top {A : Type*} (a : A → G) (S : Subgroup G)
    (hS : S = Subgroup.closure (Set.range a)) (b : A → S)
    (hb : ∀ s, (b s : G) = a s) : Subgroup.closure (Set.range b) = ⊤ := by
  have hmap : (Subgroup.closure (Set.range b)).map S.subtype = S := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact (congrArg (fun f : A → G => Subgroup.closure (Set.range f)) (funext hb)).trans hS.symm
  apply top_unique
  intro x _
  have hx : (x : G) ∈ (Subgroup.closure (Set.range b)).map S.subtype := by rw [hmap]; exact x.property
  obtain ⟨y, hy, he⟩ := hx
  exact (Subtype.ext he : y = x) ▸ hy

lemma eq_ll (t x y : G) (hx : t * x * t⁻¹ = x) (hy : t * y * t⁻¹ = y) :
    (t * x) * (t * y) = (t * y) * (t * x) ↔ x * y = y * x := by
  have h (z w : G) (hz : t * z * t⁻¹ = z) :
      (t * z) * (t * w) = (t * t) * (z * w) := calc
    (t * z) * (t * w) = t * (t * z * t⁻¹) * (t * w) := by rw [hz]
    _ = (t * t) * (z * w) := by group
  rw [h x y hx, h y x hy, mul_left_cancel_iff]

lemma eq_rr (t x y : G) :
    (t⁻¹ * x) * (t⁻¹ * y) = (t⁻¹ * y) * (t⁻¹ * x) ↔
      (t * x * t⁻¹) * y = (t * y * t⁻¹) * x := by
  have h (z w : G) : (t⁻¹ * z) * (t⁻¹ * w) = (t⁻¹ * t⁻¹) * ((t * z * t⁻¹) * w) := by group
  rw [h x y, h y x, mul_left_cancel_iff]

lemma eq_lr (t x y : G) (hx : t * x * t⁻¹ = x) (k : ℕ) :
    ((t * x) * (t⁻¹ * y)) ^ k = ((t⁻¹ * y) * (t * x)) ^ k ↔
      (x * (t * y * t⁻¹)) ^ k = (y * x) ^ k := by
  have h₁ : (t * x) * (t⁻¹ * y) = x * y := calc
    _ = (t * x * t⁻¹) * y := by group
    _ = _ := by rw [hx]
  have h₂ : t * ((t⁻¹ * y) * (t * x)) * t⁻¹ = y * x := calc
    _ = y * (t * x * t⁻¹) := by group
    _ = _ := by rw [hx]
  rw [← (MulAut.conj t).injective.eq_iff, map_pow, map_pow, h₁]
  rw [show MulAut.conj t (x * y) = (t * x * t⁻¹) * (t * y * t⁻¹) from map_mul (MulAut.conj t) x y]
  rw [hx]
  exact iff_of_eq (congrArg (fun z : G => (x * (t * y * t⁻¹)) ^ k = z ^ k) h₂)

abbrev Letters (U V : Type*) (v : U) := {w : U // w ≠ v} ⊕ V

variable {U V : Type*} (m : U → V → Option ℕ)

lemma artin_eval (f : U ⊕ V → G)
    (hl : ∀ a b : U, f (Sum.inl a) * f (Sum.inl b) = f (Sum.inl b) * f (Sum.inl a))
    (hr : ∀ a b : V, f (Sum.inr a) * f (Sum.inr b) = f (Sum.inr b) * f (Sum.inr a))
    (hc : ∀ a b k, m a b = some k →
      (f (Sum.inl a) * f (Sum.inr b)) ^ k = (f (Sum.inr b) * f (Sum.inl a)) ^ k)
    (r : FreeGroup (U ⊕ V)) (h : r ∈ artinRelators m) : FreeGroup.lift f r = 1 := by
  rcases h with ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, k, hk, rfl⟩
  · simp [braidRelator, hl a b]
  · simp [braidRelator, hr a b]
  · simp [braidRelator, hc a b k hk]

lemma braid_eq (a b : U ⊕ V) (k : ℕ) (h : braidRelator a b k ∈ artinRelators m) :
    (vertex m a * vertex m b) ^ k = (vertex m b * vertex m a) ^ k := by
  have h' := PresentedGroup.one_of_mem h
  unfold braidRelator at h'
  simp only [map_mul, map_inv, map_pow] at h'
  exact eq_of_mul_inv_eq_one h'

def base (v : U) : Letters U V v → Artin m
  | Sum.inl w => (vertex m (Sum.inl v))⁻¹ * vertex m (Sum.inl w.val)
  | Sum.inr w => vertex m (Sum.inl v) * vertex m (Sum.inr w)

def evalWin (v : U) {n : ℕ} (s : Window V v n) : Artin m :=
  let p := (vertex m (Sum.inl v)) ^ s.1.val
  p * base m v s.2 * p⁻¹

lemma eval_eq (v : U) {n : ℕ} (s : Window V v n) :
    evalWin m v s = PresentedGroup.mk (artinRelators m) (windowWord v s) := by
  rcases s with ⟨i, w | w⟩ <;> simp only [evalWin, windowWord, base, map_mul, map_pow, map_inv, vertex, PresentedGroup.of]

lemma win_zero (v : U) {n : ℕ} (i : Fin n) (hi : i.val = 0) (s : Letters U V v) :
    evalWin m v (i,s) = base m v s := by simp [evalWin, hi]

lemma win_one (v : U) {n : ℕ} (i : Fin n) (hi : i.val = 1) (s : Letters U V v) :
    evalWin m v (i,s) = vertex m (Sum.inl v) * base m v s * (vertex m (Sum.inl v))⁻¹ := by
  simp [evalWin, hi]

set_option maxHeartbeats 1000000 in
lemma split_artin (v : U) (H : Subgroup (Artin m)) (a₀ a₁ : Letters U V v → H)
    (h₀ : ∀ s, (a₀ s : Artin m) = base m v s)
    (h₁ : ∀ s, (a₁ s : Artin m) = vertex m (Sum.inl v) * (a₀ s : Artin m) * (vertex m (Sum.inl v))⁻¹)
    (hg : Subgroup.closure (Set.range a₀ ∪ Set.range a₁) = ⊤) :
    ∃ (R : Subgroup H) (φ : Subgroup.closure (Set.range a₀) ≃* R)
      (e : HNNExtension H (Subgroup.closure (Set.range a₀)) R φ ≃* Artin m),
      e (HNNExtension.t (φ := φ)) = vertex m (Sum.inl v) ∧
      ∀ h : H, e (HNNExtension.of (φ := φ) h) = (h : Artin m) := by
  classical
  let t := vertex m (Sum.inl v)
  let L := Subgroup.closure (Set.range a₀)
  let c := (MulAut.conj t).toMonoidHom.comp H.subtype
  have hL : L ≤ H.comap c := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨s, rfl⟩
    change t * (a₀ s : Artin m) * t⁻¹ ∈ H
    rw [← h₁]
    exact (a₁ s).property
  let p : L →* H := (c.comp L.subtype).codRestrict H (fun l => hL l.property)
  have hp : Function.Injective p := by
    intro l l' h
    apply Subtype.ext
    apply Subtype.ext
    apply (MulAut.conj t).injective
    exact congrArg (fun h : H => (h : Artin m)) h
  let R := p.range
  let φ : L ≃* R := MonoidHom.ofInjective hp
  let E := HNNExtension H L R φ
  let τ : E := HNNExtension.t (φ := φ)
  let j : H →* E := HNNExtension.of (φ := φ)
  have hφ (l : L) : ((φ l : H) : Artin m) = t * ((l : H) : Artin m) * t⁻¹ := rfl
  have hLift (l : L) : t * ((l : H) : Artin m) = ((φ l : H) : Artin m) * t := by
    rw [hφ]
    group
  let F : E →* Artin m := HNNExtension.lift H.subtype t hLift
  have Ft : F τ = t := HNNExtension.lift_t _ _ _
  have Fj (h : H) : F (j h) = (h : Artin m) := HNNExtension.lift_of _ _ _ _
  have hshift (s : Letters U V v) : τ * j (a₀ s) * τ⁻¹ = j (a₁ s) := by
    let l : L := ⟨a₀ s, Subgroup.subset_closure ⟨s, rfl⟩⟩
    have h : (φ l : H) = a₁ s := Subtype.ext ((hφ l).trans (h₁ s).symm)
    exact (HNNExtension.equiv_eq_conj l).symm.trans (congrArg j h)
  let x (a : U) : H := if h : a = v then 1 else a₀ (Sum.inl ⟨a, h⟩)
  let y (b : V) : H := a₀ (Sum.inr b)
  let z (b : V) : H := a₁ (Sum.inr b)
  have hx (a : U) : (x a : Artin m) = t⁻¹ * vertex m (Sum.inl a) := by
    by_cases h : a = v
    · subst a
      simp [x, t]
    · simpa only [x, dif_neg h, base, t] using h₀ (Sum.inl ⟨a, h⟩)
  have hy (b : V) : (y b : Artin m) = t * vertex m (Sum.inr b) := h₀ (Sum.inr b)
  have ht₀ (a : U) : t * (x a : Artin m) = vertex m (Sum.inl a) := by rw [hx]; simp
  have ht₁ (b : V) : t⁻¹ * (y b : Artin m) = vertex m (Sum.inr b) := by rw [hy]; simp
  have hfix (a : U) : t * (x a : Artin m) * t⁻¹ = x a := by
    have hc : t * vertex m (Sum.inl a) = vertex m (Sum.inl a) * t := by
      simpa only [pow_one] using braid_eq m (Sum.inl v) (Sum.inl a) 1 (Or.inl ⟨v, a, rfl⟩)
    rw [ht₀, hx]
    simpa [mul_assoc] using congrArg (fun g : Artin m => t⁻¹ * g * t⁻¹) hc
  have hxfix (a : U) : τ * j (x a) * τ⁻¹ = j (x a) := by
    by_cases h : a = v
    · simp [x, h]
    · simp only [x, dif_neg h]
      rw [hshift]
      apply congrArg j
      apply Subtype.ext
      exact (h₁ _).trans (by simpa only [x, dif_neg h] using hfix a)
  have hyshift (b : V) : τ * j (y b) * τ⁻¹ = j (z b) := hshift (Sum.inr b)
  let f : U ⊕ V → E := Sum.elim (fun a => τ * j (x a)) (fun b => τ⁻¹ * j (y b))
  have hfL (a b : U) : f (Sum.inl a) * f (Sum.inl b) = f (Sum.inl b) * f (Sum.inl a) := by
    have he : x a * x b = x b * x a := by
      apply Subtype.ext
      apply (eq_ll t _ _ (hfix a) (hfix b)).mp
      simpa only [ht₀, pow_one] using braid_eq m (Sum.inl a) (Sum.inl b) 1 (Or.inl ⟨a, b, rfl⟩)
    apply (eq_ll τ _ _ (hxfix a) (hxfix b)).mpr
    simpa only [map_mul] using congrArg j he
  have hfR (a b : V) : f (Sum.inr a) * f (Sum.inr b) = f (Sum.inr b) * f (Sum.inr a) := by
    have he : z a * y b = z b * y a := by
      apply Subtype.ext
      change (z a : Artin m) * (y b : Artin m) = (z b : Artin m) * (y a : Artin m)
      rw [h₁ (Sum.inr a), h₁ (Sum.inr b)]
      apply (eq_rr t (y a : Artin m) (y b : Artin m)).mp
      simpa only [ht₁, pow_one] using braid_eq m (Sum.inr a) (Sum.inr b) 1 (Or.inr (Or.inl ⟨a, b, rfl⟩))
    apply (eq_rr τ (j (y a)) (j (y b))).mpr
    rw [hyshift, hyshift]
    simpa only [map_mul] using congrArg j he
  have hfC (a : U) (b : V) (k : ℕ) (hk : m a b = some k) :
      (f (Sum.inl a) * f (Sum.inr b)) ^ k = (f (Sum.inr b) * f (Sum.inl a)) ^ k := by
    have he : (x a * z b) ^ k = (y b * x a) ^ k := by
      apply Subtype.ext
      change ((x a : Artin m) * (z b : Artin m)) ^ k = ((y b : Artin m) * (x a : Artin m)) ^ k
      rw [h₁ (Sum.inr b)]
      apply (eq_lr t (x a : Artin m) (y b : Artin m) (hfix a) k).mp
      simpa only [ht₀, ht₁] using braid_eq m (Sum.inl a) (Sum.inr b) k (Or.inr (Or.inr ⟨a, b, k, hk, rfl⟩))
    apply (eq_lr τ (j (x a)) (j (y b)) (hxfix a) k).mpr
    rw [hyshift]
    simpa only [map_mul, map_pow] using congrArg j he
  let B : Artin m →* E := PresentedGroup.toGroup (artin_eval m f hfL hfR hfC)
  have Bv (s : U ⊕ V) : B (vertex m s) = f s := PresentedGroup.toGroup.of _
  have Bt : B t = τ := by
    rw [Bv (Sum.inl v)]
    change τ * j (x v) = τ
    simp [x]
  have B0 (s : Letters U V v) : B (a₀ s : Artin m) = j (a₀ s) := by
    rw [h₀]
    cases s with
    | inl a =>
      change B (t⁻¹ * vertex m (Sum.inl a.val)) = j (a₀ (Sum.inl a))
      rw [map_mul, map_inv, Bt, Bv]
      change τ⁻¹ * (τ * j (x a.val)) = j (a₀ (Sum.inl a))
      simp [x, a.property]
    | inr b =>
      change B (t * vertex m (Sum.inr b)) = j (a₀ (Sum.inr b))
      rw [map_mul, Bt, Bv]
      change τ * (τ⁻¹ * j (y b)) = j (y b)
      simp
  have B1 (s : Letters U V v) : B (a₁ s : Artin m) = j (a₁ s) := by
    rw [h₁, map_mul, map_mul, map_inv, Bt, B0, hshift]
  have Bof (h : H) : B (h : Artin m) = j h := by
    let K := (B.comp H.subtype).eqLocus j
    have hK : Subgroup.closure (Set.range a₀ ∪ Set.range a₁) ≤ K := by
      apply (Subgroup.closure_le _).mpr
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · exact B0 s
      · exact B1 s
    apply hK
    rw [hg]
    trivial
  have hFB : F.comp B = MonoidHom.id (Artin m) := by
    apply PresentedGroup.ext
    intro s
    change F (B (vertex m s)) = vertex m s
    rw [Bv]
    cases s with
    | inl a =>
      change F (τ * j (x a)) = _
      rw [map_mul, Ft, Fj, ht₀]
    | inr b =>
      change F (τ⁻¹ * j (y b)) = _
      rw [map_mul, map_inv, Ft, Fj, ht₁]
  have hBF : B.comp F = MonoidHom.id E := by
    apply HNNExtension.hom_ext
    · ext h
      change B (F (j h)) = j h
      rw [Fj, Bof]
    · change B (F τ) = τ
      rw [Ft, Bt]
  let e : E ≃* Artin m := MonoidHom.toMulEquiv F B hBF hFB
  exact ⟨R, φ, e, Ft, Fj⟩

end OMA.Aux447584

open OMA.Aux447584

theorem OMA.solution : type_of% @OMA.S_mo_447584.main := by
  classical
  intro U V _ _ m _ χ χU χV v
  let t := vertex m (Sum.inl v)
  let H := Subgroup.closure (Set.range (evalWin m v : Window V v 2 → Artin m))
  let a (s : Window V v 2) : H := ⟨evalWin m v s, Subgroup.subset_closure ⟨s, rfl⟩⟩
  let a₀ (s : Letters U V v) : H := a (0,s)
  let a₁ (s : Letters U V v) : H := a (1,s)
  have h₀ (s : Letters U V v) : (a₀ s : Artin m) = base m v s := win_zero m v 0 rfl s
  have h₁ (s : Letters U V v) : (a₁ s : Artin m) = t * (a₀ s : Artin m) * t⁻¹ := by
    rw [h₀]
    exact win_one m v 1 rfl s
  have hgen : Subgroup.closure (Set.range a) = ⊤ := gen_top _ H rfl a (fun _ => rfl)
  have hg : Subgroup.closure (Set.range a₀ ∪ Set.range a₁) = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨i,s⟩, rfl⟩
    apply Subgroup.subset_closure
    fin_cases i
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr ⟨s, rfl⟩
  have hH : H ≤ χ.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨i,s⟩, rfl⟩
    change χ (evalWin m v (i,s)) = 1
    have hh : χ (base m v s) = 1 := by
      cases s with
      | inl w => simp only [base, map_mul, map_inv, χU, inv_mul_cancel]
      | inr w => simp only [base, map_mul, χU, χV] <;> rfl
    simp [evalWin, hh]
  have hPH : PresentsWindow m v 2 H.subtype :=
    presents m v 2 H.subtype Subtype.val_injective a (eval_eq m v) hgen
  let L := Subgroup.closure (Set.range a₀)
  let b (s : Window V v 1) : L := ⟨a₀ s.2, Subgroup.subset_closure ⟨s.2, rfl⟩⟩
  have hb : Subgroup.closure (Set.range b) = ⊤ := by
    have he : Set.range a₀ = Set.range (fun s : Window V v 1 => a₀ s.2) := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨(0,s), rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨s.2, rfl⟩
    exact gen_top _ L (congrArg Subgroup.closure he) b (fun _ => rfl)
  have hPL : PresentsWindow m v 1 (H.subtype.comp L.subtype) := by
    refine presents m v 1 _ (Subtype.val_injective.comp Subtype.val_injective) b ?_ hb
    intro s
    change (a₀ s.2 : Artin m) = _
    rw [h₀, ← eval_eq, win_zero m v s.1 (by omega) s.2]
  obtain ⟨R, φ, e, ht, hof⟩ := split_artin m v H a₀ a₁ h₀ h₁ hg
  exact ⟨1, H, L, R, φ, e, Nat.zero_lt_one, hH, ht, hof, hPH, hPL⟩