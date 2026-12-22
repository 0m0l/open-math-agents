import OMAStatements.S_arxiv_2610_38819

open scoped Pointwise

namespace KantorParity

/-- Count common neighbors of a point and its image under the square of
an automorphism by an involution that exchanges the two points. -/
theorem exists_fixed_sq_of_odd_common_neighbors
    {P : Type*} [Fintype P] (adj : P → P → Prop) [DecidableRel adj]
    (q : Equiv.Perm P) (hq : ∀ x y, adj (q x) (q y) ↔ adj x y)
    (hdisplace : ∀ x, ¬ adj x (q x))
    (hodd : Odd (Fintype.card P))
    (hcommon : ∀ x, q (q x) ≠ x →
      Odd (Finset.univ.filter (fun y => adj x y ∧ adj y (q (q x)))).card) :
    ∃ x, q (q x) = x := by
  classical
  by_contra! hfree
  let S := {p : P × P // adj p.1 (q p.2) ∧ adj p.2 (q p.1)}
  let W (x : P) := {y : P // adj x y ∧ adj y (q (q x))}
  let : Fintype S := Fintype.ofFinite S
  let (x : P) : Fintype (W x) := Fintype.ofFinite (W x)
  let swap : Equiv.Perm S :=
    { toFun := fun p => ⟨(p.val.2, p.val.1), p.property.2, p.property.1⟩
      invFun := fun p => ⟨(p.val.2, p.val.1), p.property.2, p.property.1⟩
      left_inv := fun p => Subtype.ext (Prod.eta p.val)
      right_inv := fun p => Subtype.ext (Prod.eta p.val) }
  have hswap_sq : swap ^ 2 = 1 := by
    apply Equiv.ext
    intro p
    simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact swap.left_inv p
  have hswap_support : swap.support = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro p
    rw [Equiv.Perm.mem_support]
    intro heq
    have hxy : p.val.1 = p.val.2 := congrArg (fun a : S => a.val.2) heq
    apply hdisplace p.val.1
    simpa only [← hxy] using p.property.1
  have hEven : Even (Fintype.card S) := by
    have h := Equiv.Perm.two_dvd_card_support hswap_sq
    rwa [hswap_support, Finset.card_univ, ← even_iff_two_dvd] at h
  let fibers : S ≃ (Σ x, W x) :=
    { toFun := fun p =>
        ⟨p.val.1, q p.val.2, p.property.1, (hq _ _).mpr p.property.2⟩
      invFun := fun w =>
        ⟨(w.1, q.symm w.2.val), by
          constructor
          · simpa only [q.apply_symm_apply] using w.2.property.1
          · apply (hq _ _).mp
            simpa only [q.apply_symm_apply] using w.2.property.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (q.symm_apply_apply p.val.2))
      right_inv := by
        intro w
        rcases w with ⟨x, y⟩
        change (⟨x, ⟨q (q.symm y.val), _⟩⟩ : Σ z, W z) = ⟨x, y⟩
        refine Sigma.ext (by rfl) ?_
        exact heq_of_eq (Subtype.ext (q.apply_symm_apply y.val)) }
  have hEach (x : P) : Odd (Fintype.card (W x)) := by
    rw [Fintype.card_subtype]
    exact hcommon x (hfree x)
  have hOdd : Odd (Fintype.card S) := by
    rw [Fintype.card_congr fibers, Fintype.card_sigma, Finset.odd_sum_iff_odd_card_odd]
    simpa only [Finset.filter_true_of_mem (fun x _ => hEach x), Finset.card_univ] using hodd
  exact (Nat.not_even_iff_odd.mpr hOdd) hEven

/-- The common neighbors of noncollinear points are indexed by the lines
through the first point. The two incidence hypotheses are the corresponding
axioms in the canonical Kantor statement. -/
theorem ncard_common_neighbors {P L : Type*} (I : P → L → Prop)
    (lineUnique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m)
    (nearest : ∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m, I p m ∧ I q m)
    (x z : P) (hxz : x ≠ z) (hnonc : ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x z) :
    {y | (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y ∧ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) y z}.ncard = {l | I x l}.ncard := by
  classical
  let A := {l : L // I x l}
  let B := {y : P // (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y ∧ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) y z}
  have hzl (l : A) : ¬ I z l.val := fun hz => hnonc ⟨hxz, l.val, l.property, hz⟩
  let y (l : A) : P := Classical.choose (nearest z l.val (hzl l)).exists
  have hy (l : A) : I (y l) l.val ∧ ∃ m, I z m ∧ I (y l) m :=
    Classical.choose_spec (nearest z l.val (hzl l)).exists
  have hxy (l : A) : x ≠ y l := by
    intro h
    obtain ⟨m, hzm, hym⟩ := (hy l).2
    exact hnonc ⟨hxz, m, h ▸ hym, hzm⟩
  let f (l : A) : B := ⟨y l, by
    refine ⟨⟨hxy l, l.val, l.property, (hy l).1⟩, ?_⟩
    refine ⟨fun h => hzl l (h ▸ (hy l).1), ?_⟩
    obtain ⟨m, hzm, hym⟩ := (hy l).2
    exact ⟨m, hym, hzm⟩⟩
  have hf_inj : Function.Injective f := by
    intro a b h
    have hab : y a = y b := congrArg Subtype.val h
    apply Subtype.ext
    exact lineUnique x (y a) (hxy a) a.val b.val a.property (hy a).1 b.property
      (hab ▸ (hy b).1)
  have hf_surj : Function.Surjective f := by
    intro w
    obtain ⟨l, hxl, hwl⟩ := w.property.1.2
    let a : A := ⟨l, hxl⟩
    refine ⟨a, Subtype.ext ?_⟩
    apply (nearest z a.val (hzl a)).unique (hy a)
    obtain ⟨m, hwm, hzm⟩ := w.property.2.2
    exact ⟨hwl, m, hzm, hwm⟩
  change Nat.card B = Nat.card A
  exact Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

/-- Present each neighbor of a point by its unique line through the point. -/
theorem ncard_neighbors {P L : Type*} [Finite P] [Finite L] (I : P → L → Prop)
    (lineUnique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m)
    {s t : ℕ} (sizeLine : ∀ l : L, {p | I p l}.ncard = s + 1)
    (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1) (x : P) :
    {y | (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y}.ncard = s * (t + 1) := by
  classical
  let A := {l : L // I x l}
  let W (l : A) := {y : P // I y l.val ∧ x ≠ y}
  let B := {y : P // (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y}
  let : Fintype A := Fintype.ofFinite A
  let f (u : Σ l : A, W l) : B :=
    ⟨u.2.val, u.2.property.2, u.1.val, u.1.property, u.2.property.1⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨l, y⟩ ⟨l', y'⟩ h
    have hy : y.val = y'.val := congrArg Subtype.val h
    have hl : l = l' := Subtype.ext (lineUnique x y.val y.property.2 l.val l'.val
      l.property y.property.1 l'.property (hy ▸ y'.property.1))
    subst l'
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hy))
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy, l, hxl, hyl⟩
    exact ⟨⟨⟨l, hxl⟩, ⟨y, hyl, hy⟩⟩, rfl⟩
  have hW (l : A) : Nat.card (W l) = s := by
    let D : Set P := {p | I p l.val}
    have hDx : x ∈ D := l.property
    have hminus : (D \ {x}).ncard + 1 = s + 1 := by
      rw [Set.ncard_sdiff_singleton_add_one hDx]
      exact sizeLine l.val
    have hcount : Nat.card (W l) = (D \ {x}).ncard := by
      rw [← Nat.card_coe_set_eq]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
      change I y l.val ∧ x ≠ y ↔ I y l.val ∧ y ≠ x
      exact and_congr_right fun _ => ne_comm
    omega
  change Nat.card B = s * (t + 1)
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_sigma]
  simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  change {l | I x l}.ncard * s = s * (t + 1)
  rw [sizePencil, mul_comm]

/-- Count points by projection onto a fixed line. Exterior points are
parameterized by another line through the projection and a point of that
other line distinct from the projection. -/
theorem card_points {P L : Type*} [Finite P] [Finite L] (I : P → L → Prop)
    (lineUnique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m)
    (nearest : ∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m, I p m ∧ I q m)
    {s t : ℕ} (sizeLine : ∀ l : L, {p | I p l}.ncard = s + 1)
    (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1) (l : L) :
    Nat.card P = (s + 1) * (s * t + 1) := by
  classical
  let A := {x : P // I x l}
  let B (x : A) := {m : L // I x.val m ∧ m ≠ l}
  let C (x : A) (m : B x) := {y : P // I y m.val ∧ y ≠ x.val}
  let E := Σ x : A, Σ m : B x, C x m
  let : Fintype A := Fintype.ofFinite A
  let (x : A) : Fintype (B x) := Fintype.ofFinite (B x)
  have isExterior (x : A) (m : B x) (y : C x m) : ¬ I y.val l := by
    intro hy
    exact m.property.2 (lineUnique y.val x.val y.property.2 m.val l y.property.1
      m.property.1 hy x.property)
  let f : A ⊕ E → P := Sum.elim Subtype.val (fun a => a.2.2.val)
  have hinj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext hab)
      | inr b =>
        change a.val = b.2.2.val at hab
        exact (isExterior b.1 b.2.1 b.2.2 (hab ▸ a.property)).elim
    | inr a =>
      cases b with
      | inl b =>
        change a.2.2.val = b.val at hab
        exact (isExterior a.1 a.2.1 a.2.2 (hab ▸ b.property)).elim
      | inr b =>
        change a.2.2.val = b.2.2.val at hab
        have hxval : a.1.val = b.1.val :=
          (nearest a.2.2.val l (isExterior a.1 a.2.1 a.2.2)).unique
            ⟨a.1.property, a.2.1.val, a.2.2.property.1, a.2.1.property.1⟩
            ⟨b.1.property, b.2.1.val, hab ▸ b.2.2.property.1, b.2.1.property.1⟩
        rcases a with ⟨x, m, y⟩
        rcases b with ⟨x', m', y'⟩
        have hx : x = x' := Subtype.ext hxval
        subst x'
        have hm : m = m' := Subtype.ext (lineUnique y.val x.val y.property.2 m.val m'.val
          y.property.1 m.property.1 (hab ▸ y'.property.1) m'.property.1)
        subst m'
        have hy : y = y' := Subtype.ext hab
        subst y'
        rfl
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hy : I y l
    · exact ⟨Sum.inl ⟨y, hy⟩, rfl⟩
    obtain ⟨x, hx, m, hym, hxm⟩ := (nearest y l hy).exists
    have hml : m ≠ l := fun h => hy (h ▸ hym)
    have hyx : y ≠ x := fun h => hy (h ▸ hx)
    exact ⟨Sum.inr ⟨⟨x, hx⟩, ⟨m, hxm, hml⟩, ⟨y, hym, hyx⟩⟩, rfl⟩
  have hC (x : A) (m : B x) : Nat.card (C x m) = s := by
    let D : Set P := {y | I y m.val}
    change (D \ {x.val}).ncard = s
    have h := Set.ncard_sdiff_singleton_add_one (show x.val ∈ D from m.property.1)
    rw [show D.ncard = s + 1 from sizeLine m.val] at h
    omega
  have hB (x : A) : Nat.card (B x) = t := by
    let D : Set L := {m | I x.val m}
    change (D \ {l}).ncard = t
    have h := Set.ncard_sdiff_singleton_add_one (show l ∈ D from x.property)
    rw [show D.ncard = t + 1 from sizePencil x.val] at h
    omega
  have hE : Nat.card E = (s + 1) * (t * s) := by
    have hW (x : A) : Nat.card (Σ m : B x, C x m) = t * s := by
      rw [Nat.card_sigma]
      simp only [hC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card]
      exact congrArg (fun n : ℕ => n * s) (hB x)
    change Nat.card (Σ x : A, Σ m : B x, C x m) = (s + 1) * (t * s)
    rw [Nat.card_sigma]
    simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card]
    exact congrArg (fun n : ℕ => n * (t * s)) (sizeLine l)
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_sum, hE]
  rw [show Nat.card A = s + 1 from sizeLine l]
  ring

/-- In a proper invariant point partition, prime line size implies that
distinct points on each line belong to distinct parts. -/
theorem independent_fibers_of_prime_line_size {P L B : Type*} [Finite P] [Finite B]
    [Nontrivial B] (I : P → L → Prop) (π : P → B) (hπ : Function.Surjective π)
    {p : ℕ} (hp : p.Prime) (hsize : ∀ l : L, {x | I x l}.ncard = p)
    (hasLine : ∀ x : P, ∃ l, I x l)
    (nearest : ∀ (x : P) (l : L), ¬ I x l → ∃! y : P, I y l ∧ ∃ m, I x m ∧ I y m)
    (flags : ∀ x y l m, I x l → I y m →
      ∃ (gP : Equiv.Perm P) (gL : Equiv.Perm L) (gB : Equiv.Perm B),
        gP x = y ∧ gL l = m ∧
        (∀ x l, I (gP x) (gL l) ↔ I x l) ∧ ∀ x, π (gP x) = gB (π x)) :
    ∀ x y, π x = π y → ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y := by
  classical
  rintro x y hxy ⟨hdiff, l, hxl, hyl⟩
  let A := {z : P // I z l}
  let f (z : A) := π z.val
  let R := Set.range f
  let pr (z : A) : R := ⟨f z, ⟨z, rfl⟩⟩
  let D (b : B) : Set P := {z | I z l ∧ π z = b}
  let k := (D (π x)).ncard
  let : Fintype R := Fintype.ofFinite R
  have hcard (b : R) : Nat.card {a : A // pr a = b} = k := by
    have he : {a : A // pr a = b} ≃ ↥(D b.val) :=
      { toFun := fun a => ⟨a.val.val, a.val.property, congrArg Subtype.val a.property⟩
        invFun := fun a => ⟨⟨a.val, a.property.1⟩, Subtype.ext a.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    obtain ⟨z, hz⟩ := b.property
    obtain ⟨gP, gL, gB, hgP, hgL, hI, heqv⟩ := flags x z.val l l hxl z.property
    have hgB : gB (π x) = b.val := by rw [← heqv, hgP]; exact hz
    have he' : ↥(D (π x)) ≃ ↥(D b.val) := gP.subtypeEquiv (fun w => by
      change I w l ∧ π w = π x ↔ I (gP w) l ∧ π (gP w) = b.val
      have hiw : I (gP w) l ↔ I w l := by simpa only [hgL] using hI w l
      rw [hiw, heqv, ← hgB, gB.injective.eq_iff])
    exact (Nat.card_congr (he.trans he'.symm))
  have hlinecard : p = Nat.card R * k := by
    have h : Nat.card A = p := hsize l
    rw [← h, ← Nat.card_congr (Equiv.sigmaFiberEquiv pr), Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rfl
  have hkdvd : k ∣ p := ⟨Nat.card R, hlinecard.trans (mul_comm _ _)⟩
  have hk_nontrivial : (D (π x)).Nontrivial := ⟨x, ⟨hxl, rfl⟩, y, ⟨hyl, hxy.symm⟩, hdiff⟩
  have hk_big : 1 < k := Set.one_lt_ncard_iff_nontrivial.mpr hk_nontrivial
  have hkp : k = p := (Nat.dvd_prime hp).mp hkdvd |>.resolve_left hk_big.ne.symm
  have hD : D (π x) = {z | I z l} := by
    refine Set.eq_of_subset_of_ncard_le (fun z hz => hz.1) ?_
    exact (hsize l).le.trans hkp.ge
  have hmono (z : P) (hz : I z l) : π z = π x := by
    have hz' : z ∈ {z | I z l} := hz
    have hzD : z ∈ D (π x) := hD.symm ▸ hz'
    exact hzD.2
  have hall (m : L) (a b : P) (ha : I a m) (hb : I b m) : π a = π b := by
    obtain ⟨gP, gL, gB, hgP, hgL, hI, heqv⟩ := flags x a l m hxl ha
    have hpre : I (gP.symm b) l := (hI _ _).mp (by simpa only [gP.apply_symm_apply, hgL])
    rw [← hgP, heqv, ← gP.apply_symm_apply b, heqv, hmono _ hpre]
  have hconstant (a b : P) : π a = π b := by
    obtain ⟨m, hbm⟩ := hasLine b
    by_cases ham : I a m
    · exact hall m a b ham hbm
    obtain ⟨c, hcm, n, han, hcn⟩ := (nearest a m ham).exists
    exact (hall n a c han hcn).trans (hall m c b hcm hbm)
  obtain ⟨u, v, huv⟩ := exists_pair_ne B
  obtain ⟨a, rfl⟩ := hπ u
  obtain ⟨b, rfl⟩ := hπ v
  exact huv (hconstant a b)

/-- An incidence-preserving pair of permutations preserves collinearity. -/
theorem collinear_perm_iff {P L : Type*} (I : P → L → Prop)
    (qP : Equiv.Perm P) (qL : Equiv.Perm L) (hperm : ∀ x l, I (qP x) (qL l) ↔ I x l)
    (x y : P) : (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) (qP x) (qP y) ↔ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y := by
  constructor
  · rintro ⟨hxy, l, hx, hy⟩
    refine ⟨fun h => hxy (congrArg qP h), qL.symm l, (hperm _ _).mp ?_, (hperm _ _).mp ?_⟩
    · simpa only [qL.apply_symm_apply]
    · simpa only [qL.apply_symm_apply]
  · rintro ⟨hxy, l, hx, hy⟩
    exact ⟨fun h => hxy (qP.injective h), qL l, (hperm _ _).mpr hx, (hperm _ _).mpr hy⟩

/-- Give the pairing obstruction in incidence language. Both powers of the
point permutation preserve the independent parts in the intended application. -/
theorem exists_fixed_sq_of_even_parameter {P L : Type*} [Fintype P]
    (I : P → L → Prop)
    (lineUnique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m)
    (nearest : ∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m, I p m ∧ I q m)
    {t : ℕ} (hte : Even t) (hodd : Odd (Fintype.card P))
    (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1)
    (qP : Equiv.Perm P) (qL : Equiv.Perm L) (hperm : ∀ x l, I (qP x) (qL l) ↔ I x l)
    (hno : ∀ x, ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x (qP x))
    (hnoSq : ∀ x, ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x (qP (qP x))) :
    ∃ x, qP (qP x) = x := by
  classical
  apply exists_fixed_sq_of_odd_common_neighbors ((fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l)) qP
    (collinear_perm_iff I qP qL hperm) hno hodd
  intro x hfree
  have h := ncard_common_neighbors I lineUnique nearest x (qP (qP x)) hfree.symm (hnoSq x)
  rw [sizePencil] at h
  rw [← Set.ncard_coe_finset]
  have heq : (↑(Finset.univ.filter fun y => (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y ∧ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) y (qP (qP x))) : Set P) =
      {y | (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y ∧ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) y (qP (qP x))} := by
    ext y
    simp
  rw [heq, h]
  exact hte.add_one

/-- An automorphism in the kernel of both independent block partitions
is determined by the image of any point. -/
theorem eq_one_of_fixed_point_and_independent_fibers {P L B C : Type*}
    (I : P → L → Prop) (πP : P → B) (πL : L → C)
    (nearest : ∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m, I p m ∧ I q m)
    (hasPoint : ∀ l : L, ∃ x, I x l) (hasLine : ∀ x : P, ∃ l, I x l)
    (qP : Equiv.Perm P) (qL : Equiv.Perm L) (hperm : ∀ x l, I (qP x) (qL l) ↔ I x l)
    (hpresP : ∀ x, πP (qP x) = πP x) (hpresL : ∀ l, πL (qL l) = πL l)
    (hP : ∀ x y, πP x = πP y → ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y)
    (hL : ∀ l m, πL l = πL m → ¬ (fun l m => l ≠ m ∧ ∃ x, I x l ∧ I x m) l m)
    (x : P) (hx : qP x = x) : qP = 1 ∧ qL = 1 := by
  have fixLine (y : P) (l : L) (hy : qP y = y) (hyl : I y l) : qL l = l := by
    by_contra hl
    have hyl' := (hperm y l).mpr hyl
    rw [hy] at hyl'
    exact hL l (qL l) (hpresL l).symm ⟨fun h => hl h.symm, y, hyl, hyl'⟩
  have fixPoint (y : P) (l : L) (hl : qL l = l) (hyl : I y l) : qP y = y := by
    by_contra hy
    have hyl' := (hperm y l).mpr hyl
    rw [hl] at hyl'
    exact hP y (qP y) (hpresP y).symm ⟨fun h => hy h.symm, l, hyl, hyl'⟩
  have hall (y : P) : qP y = y := by
    obtain ⟨l, hyl⟩ := hasLine y
    by_cases hxl : I x l
    · exact fixPoint y l (fixLine x l hx hxl) hyl
    obtain ⟨z, hzl, m, hxm, hzm⟩ := (nearest x l hxl).exists
    exact fixPoint y l (fixLine z l (fixPoint z m (fixLine x m hx hxm) hzm) hzl) hyl
  refine ⟨Equiv.ext hall, Equiv.ext ?_⟩
  intro l
  obtain ⟨y, hyl⟩ := hasPoint l
  exact fixLine y l (hall y) hyl

/-- The two asymmetric axioms in the catalogue imply their dual counterparts. -/
theorem dual_axioms {P L : Type*} (I : P → L → Prop)
    (lineUnique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m)
    (nearest : ∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m, I p m ∧ I q m) :
    (∀ l m : L, l ≠ m → ∀ p q : P, I p l → I p m → I q l → I q m → p = q) ∧
      (∀ (l : L) (p : P), ¬ I p l → ∃! m : L, I p m ∧ ∃ q, I q l ∧ I q m) := by
  constructor
  · intro l m h p q hpl hpm hql hqm
    by_contra h'
    exact h (lineUnique p q h' l m hpl hql hpm hqm)
  · intro l p hpl
    obtain ⟨q, ⟨hql, m, hpm, hqm⟩, hq⟩ := nearest p l hpl
    refine ⟨m, ⟨hpm, q, hql, hqm⟩, ?_⟩
    rintro n ⟨hpn, q', hq'l, hq'n⟩
    have heq : q' = q := hq q' ⟨hq'l, n, hpn, hq'n⟩
    have hpq : p ≠ q := fun h => hpl (h ▸ hql)
    exact lineUnique p q hpq n m hpn (heq ▸ hq'n) hpm hqm

/-- For even parameters, the common kernel of independent point and line
partitions is trivial. The odd-order case uses the common-neighbor count.
The even-order case uses a nontrivial involution on an odd point set. -/
theorem no_nontrivial_common_kernel {P L B C : Type*} [Fintype P] [Finite L]
    (I : P → L → Prop) (πP : P → B) (πL : L → C)
    (lineUnique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m)
    (nearest : ∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m, I p m ∧ I q m)
    (hasPoint : ∀ l : L, ∃ x, I x l) (hasLine : ∀ x : P, ∃ l, I x l)
    {t : ℕ} (hte : Even t) (hodd : Odd (Fintype.card P))
    (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1)
    (hP : ∀ x y, πP x = πP y → ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y)
    (hL : ∀ l m, πL l = πL m → ¬ (fun l m => l ≠ m ∧ ∃ x, I x l ∧ I x m) l m)
    (g : Equiv.Perm P × Equiv.Perm L)
    (hperm : ∀ x l, I (g.1 x) (g.2 l) ↔ I x l)
    (hpresP : ∀ x, πP (g.1 x) = πP x) (hpresL : ∀ l, πL (g.2 l) = πL l) :
    g = 1 := by
  classical
  have powPreserves (n : ℕ) :
      (∀ x l, I ((g ^ n).1 x) ((g ^ n).2 l) ↔ I x l) ∧
      (∀ x, πP ((g ^ n).1 x) = πP x) ∧ ∀ l, πL ((g ^ n).2 l) = πL l := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      constructor
      · intro x l
        change I (g.1 ((g ^ n).1 x)) (g.2 ((g ^ n).2 l)) ↔ I x l
        rw [hperm, ih.1]
      · constructor
        · intro x
          change πP (g.1 ((g ^ n).1 x)) = πP x
          rw [hpresP, ih.2.1]
        · intro l
          change πL (g.2 ((g ^ n).2 l)) = πL l
          rw [hpresL, ih.2.2]
  have powerIdentity (n : ℕ) (x : P) (hx : (g ^ n).1 x = x) : g ^ n = 1 := by
    obtain ⟨hpoint, hline⟩ := eq_one_of_fixed_point_and_independent_fibers I πP πL nearest
      hasPoint hasLine (g ^ n).1 (g ^ n).2 (powPreserves n).1 (powPreserves n).2.1
      (powPreserves n).2.2 hP hL x hx
    exact Prod.ext hpoint hline
  rcases Nat.even_or_odd (orderOf g) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hpos : 0 < k := by have h := orderOf_pos g; omega
    have hlt : k < orderOf g := by omega
    have hmul : g ^ k * g ^ k = 1 := by rw [← pow_add, ← hk, pow_orderOf_eq_one]
    let q := (g ^ k).1
    have hinvol : q ^ 2 = 1 := by
      rw [pow_two]
      exact congrArg Prod.fst hmul
    by_cases hfix : ∃ x, q x = x
    · obtain ⟨x, hx⟩ := hfix
      have hdvd := orderOf_dvd_of_pow_eq_one (powerIdentity k x hx)
      exact (not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd)).elim
    have hsupport : q.support = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      exact Equiv.Perm.mem_support.mpr (fun hx => hfix ⟨x, hx⟩)
    have hEven := Equiv.Perm.two_dvd_card_support hinvol
    rw [hsupport, Finset.card_univ, ← even_iff_two_dvd] at hEven
    exact ((Nat.not_even_iff_odd.mpr hodd) hEven).elim
  · have hsum : (k + 1) + (k + 1) = orderOf g + 1 := by omega
    have hsquare : g ^ (k + 1) * g ^ (k + 1) = g := by
      rw [← pow_add, hsum, pow_succ, pow_orderOf_eq_one, one_mul]
    let q := g ^ (k + 1)
    have hq x : πP (q.1 x) = πP x := (powPreserves (k + 1)).2.1 x
    have noAdj x : ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x (q.1 x) := hP _ _ (hq x).symm
    have noAdjSq x : ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x (q.1 (q.1 x)) :=
      hP _ _ (Eq.trans (hq (q.1 x)) (hq x)).symm
    obtain ⟨x, hx⟩ := exists_fixed_sq_of_even_parameter I lineUnique nearest hte hodd sizePencil
      q.1 q.2 (powPreserves (k + 1)).1 noAdj noAdjSq
    have hfix : g.1 x = x := by
      rw [← hsquare]
      exact hx
    simpa using powerIdentity 1 x (by simpa using hfix)

/-- A proper block size and quotient degree factor the product of the two
prime factors of the number of points. -/
theorem prime_block_sizes {a p k b : ℕ} (ha : a.Prime) (hp : p.Prime)
    (hk : 1 < k) (hb : 1 < b) (hprod : k * b = a * p) :
    (k = a ∧ b = p) ∨ (k = p ∧ b = a) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show k ∣ a * p from ⟨b, hprod.symm⟩)
  rcases (Nat.dvd_prime ha).mp hu with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).mp hv with rfl | rfl
  · omega
  · right
    refine ⟨one_mul _, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    simpa only [one_mul, mul_comm a v] using hprod
  · left
    refine ⟨mul_one _, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left ha.pos (by simpa only [mul_one] using hprod)
  · have hc := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha.pos hp.pos)
      (hprod.trans (mul_one (u * v)).symm)
    omega

/-- A permutation of order dividing a prime larger than its degree is the identity. -/
theorem perm_eq_one_of_prime_pow_of_card_lt {X : Type*} [Finite X]
    (q : Equiv.Perm X) {p : ℕ} (hp : p.Prime) (hq : q ^ p = 1)
    (hcard : Nat.card X < p) : q = 1 := by
  classical
  by_contra hne
  have hd := orderOf_dvd_of_pow_eq_one hq
  have horder := ((Nat.dvd_prime hp).mp hd).resolve_left
    (fun h => hne (orderOf_eq_one_iff.mp h))
  let : Fintype X := Fintype.ofFinite X
  have hc : Nat.card (Equiv.Perm X) = (Nat.card X).factorial := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm]
  have hdiv := orderOf_dvd_natCard q
  rw [horder, hc] at hdiv
  exact (not_le_of_gt hcard) (hp.dvd_factorial.mp hdiv)

theorem perm_subtype_pow_eq_one {X : Type*} (q : Equiv.Perm X)
    {U : X → Prop} (hu : ∀ x, U (q x) ↔ U x) {n : ℕ}
    (hq : q ^ n = 1) : (q.subtypePerm hu) ^ n = 1 := by
  have h (k : ℕ) (x : Subtype U) :
      (((q.subtypePerm hu) ^ k) x).val = (q ^ k) x.val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change q ((((q.subtypePerm hu) ^ k) x).val) = q ((q ^ k) x.val)
      rw [ih]
  apply Equiv.ext
  intro x
  apply Subtype.ext
  rw [h n, hq]
  rfl

/-- A nonidentity permutation of prime degree and order dividing that prime
has no fixed point. Any fixed point would leave a strictly smaller complement. -/
theorem perm_eq_one_of_prime_pow_of_fixed {X : Type*} [Finite X]
    (q : Equiv.Perm X) {p : ℕ} (hp : p.Prime) (hq : q ^ p = 1)
    (hcard : Nat.card X = p) (x : X) (hx : q x = x) : q = 1 := by
  have hpres (y : X) : q y ≠ x ↔ y ≠ x := by
    constructor
    · intro h hy
      subst y
      exact h hx
    · intro h hy
      exact h (q.injective (hy.trans hx.symm))
  let q' : Equiv.Perm {y : X // y ≠ x} := q.subtypePerm hpres
  have hq' : q' ^ p = 1 := perm_subtype_pow_eq_one q (U := fun y => y ≠ x) hpres hq
  have hsmall : Nat.card {y : X // y ≠ x} < p := by
    have h := Set.ncard_add_ncard_compl ({x} : Set X)
    rw [Set.ncard_singleton, hcard] at h
    change Nat.card ↥(({x} : Set X)ᶜ) < p
    rw [Nat.card_coe_set_eq]
    omega
  have hq'_id : q' = 1 := perm_eq_one_of_prime_pow_of_card_lt q' hp hq' hsmall
  apply Equiv.ext
  intro y
  by_cases he : y = x
  · simpa only [he, Equiv.Perm.one_apply] using hx
  · exact congrArg (fun e : Equiv.Perm {y : X // y ≠ x} => (e ⟨y, he⟩).val) hq'_id

/-- If each partition part is a prime-size ovoid, a fixed point forces
an automorphism of that prime order to be the identity. -/
theorem eq_one_of_ovoid_fibers_and_fixed {P L B : Type*}
    [Finite P] [Finite L] [Finite B]
    (I : P → L → Prop) (π : P → B)
    (lineUnique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m)
    {p s t : ℕ} (hp : p.Prime) (hs : 0 < s) (htp : t + 1 < p)
    (hB : Nat.card B = s + 1)
    (sizeLine : ∀ l : L, {x | I x l}.ncard = s + 1)
    (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1)
    (sizeFiber : ∀ b : B, {x | π x = b}.ncard = p)
    (hP : ∀ x y, π x = π y → ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y)
    (qP : Equiv.Perm P) (qL : Equiv.Perm L) (hperm : ∀ x l, I (qP x) (qL l) ↔ I x l)
    (hpP : qP ^ p = 1) (hpL : qL ^ p = 1) (hpres : ∀ x, π (qP x) = π x)
    (x : P) (hx : qP x = x) : qP = 1 ∧ qL = 1 := by
  have hPencil (l : L) : I x (qL l) ↔ I x l := by simpa only [hx] using hperm x l
  have hpencilCard : Nat.card {l : L // I x l} < p := by
    change {l | I x l}.ncard < p
    rw [sizePencil]
    exact htp
  let pivot : Equiv.Perm {l : L // I x l} := qL.subtypePerm hPencil
  have hpivot : pivot ^ p = 1 := perm_subtype_pow_eq_one qL (U := I x) hPencil hpL
  have hpencilId := perm_eq_one_of_prime_pow_of_card_lt pivot hp hpivot hpencilCard
  have hnonempty : {l | I x l}.Nonempty := Set.nonempty_of_ncard_ne_zero
      (by rw [sizePencil]; exact Nat.succ_ne_zero _)
  obtain ⟨l, hxl⟩ := hnonempty
  have hl : qL l = l := congrArg (fun e : Equiv.Perm {l : L // I x l} => (e ⟨l, hxl⟩).val) hpencilId
  have fixedOnLine (y : P) (hy : I y l) : qP y = y := by
    by_contra h
    have hAdj : (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) y (qP y) := ⟨fun hr => h hr.symm, l, hy,
      by simpa only [hl] using (hperm y l).mpr hy⟩
    exact hP _ _ (hpres y).symm hAdj
  let f (a : {y : P // I y l}) := π a.val
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra h
    exact hP a.val b.val hab ⟨h, l, a.property, b.property⟩
  have hf_surj := ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, (sizeLine l).trans hB.symm⟩).2
  have fixesPoints (y : P) : qP y = y := by
    let b := π y
    obtain ⟨z, hz⟩ := hf_surj b
    have hStable (w : P) : π (qP w) = b ↔ π w = b := by rw [hpres]
    let q : Equiv.Perm {w : P // π w = b} := qP.subtypePerm hStable
    have hq : q ^ p = 1 := perm_subtype_pow_eq_one qP (U := fun w => π w = b) hStable hpP
    have hpivot : q ⟨z.val, hz⟩ = ⟨z.val, hz⟩ := Subtype.ext (fixedOnLine z.val z.property)
    have hqId := perm_eq_one_of_prime_pow_of_fixed q hp hq (sizeFiber b) _ hpivot
    exact congrArg (fun e : Equiv.Perm {w : P // π w = b} => (e ⟨y, rfl⟩).val) hqId
  refine ⟨Equiv.ext fixesPoints, Equiv.ext ?_⟩
  intro m
  have hmany : 1 < {y | I y m}.ncard := by rw [sizeLine]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Set.one_lt_ncard_iff_nontrivial.mp hmany
  have ha' := (hperm a m).mpr ha
  have hb' := (hperm b m).mpr hb
  rw [fixesPoints] at ha' hb'
  exact lineUnique a b hab (qL m) m ha' hb' ha hb

/-- The large-block case is impossible. An element of order `p` acts
trivially on the smaller block set and has a fixed point by parity. -/
theorem no_large_block_quotient {G P L B : Type*}
    [Group G] [Finite G] [Fintype P] [Finite L] [Finite B]
    (I : P → L → Prop) (π : P → B)
    (lineUnique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m)
    (nearest : ∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m, I p m ∧ I q m)
    {p s t : ℕ} (hp : p.Prime) (hs : 0 < s) (hte : Even t)
    (hsp : s + 1 < p) (htp : t + 1 < p)
    (hodd : Odd (Fintype.card P)) (hB : Nat.card B = s + 1) (hdvd : p ∣ Nat.card G)
    (sizeLine : ∀ l : L, {x | I x l}.ncard = s + 1)
    (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1)
    (sizeFiber : ∀ b : B, {x | π x = b}.ncard = p)
    (hP : ∀ x y, π x = π y → ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y)
    (ρP : G →* Equiv.Perm P) (ρL : G →* Equiv.Perm L) (ρB : G →* Equiv.Perm B)
    (hfaithful : ∀ g, ρP g = 1 → ρL g = 1 → g = 1)
    (hperm : ∀ g x l, I (ρP g x) (ρL g l) ↔ I x l)
    (heqv : ∀ g x, π (ρP g x) = ρB g (π x)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hgpow : g ^ p = 1 := by rw [← hg, pow_orderOf_eq_one]
  have hBpow : (ρB g) ^ p = 1 := by rw [← map_pow, hgpow, map_one]
  have hgB : ρB g = 1 := perm_eq_one_of_prime_pow_of_card_lt (ρB g) hp hBpow (hB.symm ▸ hsp)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  let q := g ^ (k + 1)
  have hqsq : q * q = g := by
    dsimp only [q]
    rw [← pow_add, show (k + 1) + (k + 1) = p + 1 by omega, pow_succ, hgpow, one_mul]
  have hqB : ρB q = 1 := by simp only [q, map_pow, hgB, one_pow]
  have hqπ (x : P) : π (ρP q x) = π x := by rw [heqv, hqB, Equiv.Perm.one_apply]
  obtain ⟨x, hx⟩ := exists_fixed_sq_of_even_parameter I lineUnique nearest hte hodd sizePencil
    (ρP q) (ρL q) (hperm q) (fun x => hP _ _ (hqπ x).symm)
    (fun x => hP _ _ ((hqπ (ρP q x)).trans (hqπ x)).symm)
  have hgfix : ρP g x = x := by
    rw [← hqsq, map_mul, Equiv.Perm.mul_apply]
    exact hx
  have hpP : (ρP g) ^ p = 1 := by rw [← map_pow, hgpow, map_one]
  have hpL : (ρL g) ^ p = 1 := by rw [← map_pow, hgpow, map_one]
  have hgπ (x : P) : π (ρP g x) = π x := by rw [heqv, hgB, Equiv.Perm.one_apply]
  obtain ⟨hidP, hidL⟩ := eq_one_of_ovoid_fibers_and_fixed I π lineUnique hp hs htp hB
      sizeLine sizePencil sizeFiber hP (ρP g) (ρL g) (hperm g) hpP hpL hgπ x hgfix
  have hgid : g = 1 := hfaithful g hidP hidL
  have hone : p = 1 := hg.symm.trans (by rw [hgid, orderOf_one])
  exact hp.ne_one hone

/-- A point set which meets each line exactly once has size determined by
the number of lines. -/
theorem card_lines_of_ovoid {P L : Type*} [Finite P] [Finite L]
    (I : P → L → Prop) (S : Set P) {t : ℕ}
    (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1)
    (meet : ∀ l : L, ∃! x, x ∈ S ∧ I x l) : Nat.card L = S.ncard * (t + 1) := by
  let A (x : S) := {l : L // I x.val l}
  let : Fintype S := Fintype.ofFinite S
  let f (z : Σ x : S, A x) : L := z.2.val
  have hinj : Function.Injective f := by
    rintro ⟨x, l⟩ ⟨y, m⟩ h
    change l.val = m.val at h
    have hxy : x = y := Subtype.ext ((meet l.val).unique ⟨x.property, l.property⟩
      ⟨y.property, h ▸ m.property⟩)
    subst y
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
  have hsurj : Function.Surjective f := by
    intro l
    obtain ⟨x, hS, hI⟩ := (meet l).exists
    exact ⟨⟨⟨x, hS⟩, ⟨l, hI⟩⟩, rfl⟩
  have hA (x : S) : Nat.card (A x) = t + 1 := sizePencil x.val
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_sigma]
  simp only [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  rfl

open MulAction in
/-- For a normal subgroup, translate its orbit equivalence by the ambient
action and take the induced permutation of the orbit quotient. -/
theorem exists_normalOrbitPerm {G X : Type*} [Group G] [MulAction G X]
    (N : Subgroup G) [N.Normal] (g : G) :
    ∃ e : Equiv.Perm (orbitRel.Quotient N X),
      ∀ a : X, e (Quotient.mk _ a) = Quotient.mk _ (g • a) := by
  let e : Equiv.Perm (orbitRel.Quotient N X) :=
    Quotient.congr (toPerm g)
      (fun a b => by
        change a ∈ orbit N b ↔ g • a ∈ orbit N (g • b)
        rw [← smul_orbit_eq_orbit_smul, Set.smul_mem_smul_set_iff])
  exact ⟨e, fun _ => rfl⟩

/-- A block-fixing kernel cannot act transitively on lines when the blocks
are smaller than an ovoid. Its line-orbit quotient is therefore nontrivial. -/
theorem not_line_transitive_small_block_kernel {G P L B : Type*}
    [Group G] [Finite P] [Finite L] (I : P → L → Prop) (π : P → B)
    (ρP : G →* Equiv.Perm P) (ρL : G →* Equiv.Perm L) (ρB : G →* Equiv.Perm B)
    (hperm : ∀ g x l, I (ρP g x) (ρL g l) ↔ I x l)
    (heqv : ∀ g x, π (ρP g x) = ρB g (π x))
    (hP : ∀ x y, π x = π y → ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y)
    {s t : ℕ} (hsp : s + 1 < s * t + 1)
    (hL : Nat.card L = (t + 1) * (s * t + 1))
    (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1)
    (sizeFiber : ∀ b : B, {x | π x = b}.ncard = s + 1)
    (x : P) (l : L) (hxl : I x l) : ¬ ∀ m : L, ∃ g : ρB.ker, ρL g.val l = m := by
  intro htrans
  have meet (m : L) : ∃! y, π y = π x ∧ I y m := by
    obtain ⟨g, hg⟩ := htrans m
    have hgB : ρB g.val = 1 := MonoidHom.mem_ker.mp g.property
    have hπ : π (ρP g.val x) = π x := by rw [heqv, hgB, Equiv.Perm.one_apply]
    have hI : I (ρP g.val x) m := by rw [← hg]; exact (hperm _ _ _).mpr hxl
    refine ⟨ρP g.val x, ⟨hπ, hI⟩, ?_⟩
    rintro y ⟨hy, hyI⟩
    by_contra h
    exact hP y _ (hy.trans hπ.symm) ⟨h, m, hyI, hI⟩
  have hcount := card_lines_of_ovoid I {y | π y = π x} sizePencil meet
  rw [hL, sizeFiber, mul_comm (s + 1)] at hcount
  have hbad := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ t) hcount
  omega

open MulAction in
/-- Send each point to its unique translate of a given block. -/
theorem exists_partition_of_block {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]
    (D : Set X) (hD : IsBlock G D) (hDnonempty : D.Nonempty) :
    ∃ π : X → orbit G D, Function.Surjective π ∧
      (∀ (g : G) x, π (g • x) = g • π x) ∧
        ∀ b, {x | π x = b}.ncard = D.ncard := by
  classical
  obtain ⟨d, hd⟩ := hDnonempty
  have hx (x : X) : ∃ b : orbit G D, x ∈ b.val := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G d x
    exact ⟨⟨g • D, mem_orbit _ _⟩, Set.smul_mem_smul_set hd⟩
  let π (x : X) : orbit G D := Classical.choose (hx x)
  have hπ (x : X) : x ∈ (π x).val := Classical.choose_spec (hx x)
  have hπ_unique (x : X) (b : orbit G D) (hb : x ∈ b.val) : π x = b := by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (π x).property
    obtain ⟨h, hh⟩ := mem_orbit_iff.mp b.property
    apply Subtype.ext
    rw [← hg, ← hh]
    exact hD.smul_eq_smul_of_nonempty ⟨x, hg ▸ hπ x, hh ▸ hb⟩
  refine ⟨π, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp b.property
    exact ⟨g • d, hπ_unique _ b (hg ▸ Set.smul_mem_smul_set hd)⟩
  · intro g x
    exact hπ_unique _ _ (Set.smul_mem_smul_set (hπ x))
  · intro b
    have hf : {x | π x = b} = b.val := by
      ext x
      exact ⟨fun h => h ▸ hπ x, hπ_unique x b⟩
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp b.property
    rw [hf, ← hg, Set.ncard_smul_set]

/-- Flag transitivity implies that the number of flags divides the group order. -/
theorem flag_count_dvd {G P L : Type*} [Group G] [Finite P] [Finite L]
    (I : P → L → Prop) (ρP : G →* Equiv.Perm P) (ρL : G →* Equiv.Perm L)
    (hperm : ∀ g x l, I (ρP g x) (ρL g l) ↔ I x l)
    (flags : ∀ x y l m, I x l → I y m → ∃ g, ρP g x = y ∧ ρL g l = m)
    {t : ℕ} (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1)
    (x : P) (l : L) (hxl : I x l) : Nat.card P * (t + 1) ∣ Nat.card G := by
  classical
  let F := {u : P × L // I u.1 u.2}
  let W (x : P) := {l : L // I x l}
  let : Fintype P := Fintype.ofFinite P
  let : MulAction G F :=
    { smul := fun g z => ⟨(ρP g z.val.1, ρL g z.val.2), (hperm _ _ _).mpr z.property⟩
      one_smul := fun z => Subtype.ext (by
        change (ρP 1 z.val.1, ρL 1 z.val.2) = z.val
        simp)
      mul_smul := fun g h z => Subtype.ext (by
        change (ρP (g * h) z.val.1, ρL (g * h) z.val.2) =
          (ρP g (ρP h z.val.1), ρL g (ρL h z.val.2))
        simp [Equiv.Perm.mul_apply]) }
  have : MulAction.IsPretransitive G F := ⟨fun a b => by
    obtain ⟨g, hgP, hgL⟩ := flags _ _ _ _ a.property b.property
    exact ⟨g, Subtype.ext (Prod.ext hgP hgL)⟩⟩
  let f : F := ⟨(x, l), hxl⟩
  have hd := (MulAction.stabilizer G f).index_dvd_card
  rw [MulAction.index_stabilizer_of_transitive] at hd
  have e : F ≃ (Σ x : P, W x) :=
    { toFun := fun z => ⟨z.val.1, z.val.2, z.property⟩
      invFun := fun z => ⟨(z.1, z.2.val), z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF : Nat.card F = Nat.card P * (t + 1) := by
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [show ∀ a, Nat.card (W a) = t + 1 from sizePencil,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rfl
  exact hF ▸ hd

theorem crossEdges_card_congr {P B : Type*} {adj : P → P → Prop} {π : P → B}
    (eP : Equiv.Perm P) (eB : Equiv.Perm B)
    (he : ∀ x, π (eP x) = eB (π x))
    (hadj : ∀ x y, adj (eP x) (eP y) ↔ adj x y) (a b : B) :
    Nat.card ((fun (a b : B) => {z : P × P // π z.1 = a ∧ π z.2 = b ∧ adj z.1 z.2}) a b) = Nat.card ((fun (a b : B) => {z : P × P // π z.1 = a ∧ π z.2 = b ∧ adj z.1 z.2}) (eB a) (eB b)) := by
  apply Nat.card_congr
  refine (eP.prodCongr eP).subtypeEquiv ?_
  intro x
  change π x.1 = a ∧ π x.2 = b ∧ adj x.1 x.2 ↔
    π (eP x.1) = eB a ∧ π (eP x.2) = eB b ∧ adj (eP x.1) (eP x.2)
  simp only [he, eB.injective.eq_iff, hadj]

/-- A source block of size `s+1` cannot send the same number of edges to each
other block when all blocks are independent and the quadrangle parameters
have the indicated parity. -/
theorem no_uniform_crossEdges {P B : Type*} [Finite P] [Finite B]
    (adj : P → P → Prop) (π : P → B) (b : B) {s t : ℕ}
    (hs : 0 < s) (hse : Even s) (hte : Even t)
    (hB : Nat.card B = s * t + 1)
    (hblock : {x | π x = b}.ncard = s + 1)
    (hdegree : ∀ x, {y | adj x y}.ncard = s * (t + 1))
    (hindependent : ∀ x y, π x = π y → ¬ adj x y) :
    ¬ ∃ e : ℕ, ∀ c, c ≠ b → Nat.card ((fun (a b : B) => {z : P × P // π z.1 = a ∧ π z.2 = b ∧ adj z.1 z.2}) b c) = e := by
  classical
  rintro ⟨e, he⟩
  let S := {x : P // π x = b}
  let T := {c : B // c ≠ b}
  let A (x : S) := {y : P // adj x.val y}
  let C (c : T) := (fun (a b : B) => {z : P × P // π z.1 = a ∧ π z.2 = b ∧ adj z.1 z.2}) b c.val
  let : Fintype S := Fintype.ofFinite S
  let : Fintype T := Fintype.ofFinite T
  have (c : T) : Finite (C c) := by dsimp [C]; infer_instance
  let count : (Σ x : S, A x) ≃ (Σ c : T, C c) :=
    { toFun := fun p =>
        ⟨⟨π p.2.val, fun h => hindependent p.1.val p.2.val (p.1.property.trans h.symm)
          p.2.property⟩,
          ⟨(p.1.val, p.2.val), p.1.property, rfl, p.2.property⟩⟩
      invFun := fun p => ⟨⟨p.2.val.1, p.2.property.1⟩, ⟨p.2.val.2, p.2.property.2.2⟩⟩
      left_inv := by rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; rfl
      right_inv := by
        rintro ⟨⟨c, hc⟩, ⟨⟨x, y⟩, hx, hy, ha⟩⟩
        change π y = c at hy
        subst c
        rfl }
  have hT : Nat.card T = s * t := by
    have hsum := Set.ncard_add_ncard_compl ({b} : Set B)
    rw [Set.ncard_singleton, hB] at hsum
    change Nat.card ↥(({b} : Set B)ᶜ) = s * t
    rw [Nat.card_coe_set_eq]
    omega
  have hfrom : Nat.card (Σ x : S, A x) = (s + 1) * (s * (t + 1)) := by
    have hc (x : S) : Nat.card (A x) = s * (t + 1) := hdegree x.val
    rw [Nat.card_sigma]
    simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card]
    exact congrArg (fun n : ℕ => n * (s * (t + 1))) hblock
  have hto : Nat.card (Σ c : T, C c) = (s * t) * e := by
    have hc (c : T) : Nat.card (C c) = e := he c.val c.property
    rw [Nat.card_sigma]
    simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card]
    exact congrArg (fun n : ℕ => n * e) hT
  have heq : (s + 1) * (s * (t + 1)) = (s * t) * e :=
    hfrom.symm.trans ((Nat.card_congr count).trans hto)
  have hcancel : (s + 1) * (t + 1) = t * e := by
    apply Nat.eq_of_mul_eq_mul_left hs
    simpa only [mul_left_comm (s + 1) s, mul_assoc] using heq
  have ho : Odd ((s + 1) * (t + 1)) := hse.add_one.mul hte.add_one
  have hv : Even (t * e) := hte.mul_right e
  exact (Nat.not_even_iff_odd.mpr ho) (hcancel.symm ▸ hv)

/-- Burnside's dichotomy and the edge count rule out a faithful quotient
whose independent blocks each have size `s+1` and have prime count
`st+1`. The group order need only be at least the number of flags. -/
theorem no_faithful_small_block_quotient
    (burnside :
  ∀ (G B : Type) [Group G] [Finite G] [Finite B] (ρ : G →* Equiv.Perm B),
    Function.Injective ρ → (Nat.card B).Prime →
    (∀ b c : B, ∃ g : G, ρ g b = c) →
    Nat.card G ≤ Nat.card B * (Nat.card B - 1) ∨
      ∀ a b c d : B, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d
  )
    {G P B : Type} [Group G] [Finite G] [Finite P] [Finite B]
    (ρP : G →* Equiv.Perm P) (ρB : G →* Equiv.Perm B)
    (hfaithful : Function.Injective ρB) (htrans : ∀ a b : B, ∃ g : G, ρB g a = b)
    (adj : P → P → Prop) (π : P → B)
    (heqv : ∀ g x, π (ρP g x) = ρB g (π x))
    (hpres : ∀ g x y, adj (ρP g x) (ρP g y) ↔ adj x y)
    {s t : ℕ} (hs : 0 < s) (hse : Even s) (hte : Even t)
    (hp : (s * t + 1).Prime) (hB : Nat.card B = s * t + 1)
    (hG : (s * t + 1) * ((s + 1) * (t + 1)) ≤ Nat.card G)
    (hblock : ∀ b, {x | π x = b}.ncard = s + 1)
    (hdegree : ∀ x, {y | adj x y}.ncard = s * (t + 1))
    (hindependent : ∀ x y, π x = π y → ¬ adj x y) : False := by
  classical
  rcases burnside G B ρB hfaithful (hB.symm ▸ hp) htrans with hsmall | hdouble
  · rw [hB, Nat.add_sub_cancel] at hsmall
    have hlt : s * t < (s + 1) * (t + 1) := by
      rw [add_mul, mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hstrict := Nat.mul_lt_mul_of_pos_left hlt (Nat.zero_lt_succ (s * t))
    exact (not_lt_of_ge (hG.trans hsmall)) hstrict
  · have hcard : 1 < Nat.card B := hB.symm ▸ hp.one_lt
    have : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨b, c, hbc⟩ := exists_pair_ne B
    apply no_uniform_crossEdges adj π b hs hse hte hB (hblock b) hdegree hindependent
    refine ⟨Nat.card ((fun (a b : B) => {z : P × P // π z.1 = a ∧ π z.2 = b ∧ adj z.1 z.2}) b c), fun d hdb => ?_⟩
    obtain ⟨g, hgb, hgc⟩ := hdouble b c b d hbc hdb.symm
    have h := crossEdges_card_congr (ρP g) (ρB g) (heqv g) (hpres g) b c
    rw [hgb, hgc] at h
    exact h.symm

open MulAction in
/-- The point action is primitive when the two local valencies and `st+1`
are prime. The same theorem applies to the dual incidence geometry. -/
theorem point_primitive_of_three_prime (burnside :
  ∀ (G B : Type) [Group G] [Finite G] [Finite B] (ρ : G →* Equiv.Perm B),
    Function.Injective ρ → (Nat.card B).Prime →
    (∀ b c : B, ∃ g : G, ρ g b = c) →
    Nat.card G ≤ Nat.card B * (Nat.card B - 1) ∨
      ∀ a b c d : B, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d
  )
    {G P L : Type} [Group G] [Finite G] [Fintype P] [Finite L] [Nonempty L]
    (I : P → L → Prop) (ρP : G →* Equiv.Perm P) (ρL : G →* Equiv.Perm L)
    {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hsP : (s + 1).Prime) (htP : (t + 1).Prime) (hp : (s * t + 1).Prime)
    (sizeLine : ∀ l : L, {x | I x l}.ncard = s + 1)
    (sizePencil : ∀ x : P, {l | I x l}.ncard = t + 1)
    (lineUnique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m)
    (nearest : ∀ (p : P) (l : L), ¬ I p l → ∃! q : P, I q l ∧ ∃ m, I p m ∧ I q m)
    (hfaithful : ∀ g, ρP g = 1 → ρL g = 1 → g = 1)
    (hI : ∀ g x l, I (ρP g x) (ρL g l) ↔ I x l)
    (flags : ∀ x y l m, I x l → I y m → ∃ g, ρP g x = y ∧ ρL g l = m) :
    @IsPreprimitive G P (MulAction.compHom P ρP).toSMul := by
  classical
  let : MulAction G P := MulAction.compHom P ρP
  let : MulAction G L := MulAction.compHom L ρL
  have dual := dual_axioms I lineUnique nearest
  have hasPoint (l : L) : ∃ x, I x l :=
    Set.nonempty_of_ncard_ne_zero (by
      change {x | I x l}.ncard ≠ 0
      rw [sizeLine]
      exact Nat.succ_ne_zero _)
  have hasLine (x : P) : ∃ l, I x l :=
    Set.nonempty_of_ncard_ne_zero (by
      change {l | I x l}.ncard ≠ 0
      rw [sizePencil]
      exact Nat.succ_ne_zero _)
  let l₀ : L := Classical.choice ‹Nonempty L›
  obtain ⟨x₀, hx₀⟩ := hasPoint l₀
  have hcardP := card_points I lineUnique nearest sizeLine sizePencil l₀
  have hcardL := card_points (Function.swap I) dual.1 dual.2 sizePencil sizeLine x₀
  rw [mul_comm t s] at hcardL
  have hdiv := flag_count_dvd I ρP ρL hI flags sizePencil x₀ l₀ hx₀
  rw [hcardP, show (s + 1) * (s * t + 1) * (t + 1) = (s * t + 1) * ((s + 1) * (t + 1)) by ring] at hdiv
  have hpdiv : s * t + 1 ∣ Nat.card G := (dvd_mul_right _ _).trans hdiv
  have hG := Nat.le_of_dvd Nat.card_pos hdiv
  have hse : Even s := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (hsP.odd_of_ne_two (by omega)))
  have hte : Even t := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (htP.odd_of_ne_two (by omega)))
  have hodd : Odd (Fintype.card P) := by
    rw [← Nat.card_eq_fintype_card, hcardP]
    exact hse.add_one.mul (hse.mul_right t).add_one
  have hsp : s + 1 < s * t + 1 := by
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < t by omega) (show 0 < s by omega)
    rw [Nat.mul_one] at h
    omega
  have htp : t + 1 < s * t + 1 := by
    have h := Nat.mul_lt_mul_of_pos_right (show 1 < s by omega) (show 0 < t by omega)
    rw [Nat.one_mul] at h
    omega
  have htrans : IsPretransitive G P := ⟨fun a b => by
    obtain ⟨l, hal⟩ := hasLine a
    obtain ⟨m, hbm⟩ := hasLine b
    obtain ⟨g, hg, _⟩ := flags a b l m hal hbm
    exact ⟨g, hg⟩⟩
  refine { toIsPretransitive := htrans, isTrivialBlock_of_isBlock := ?_ }
  intro D hD
  by_contra hnontrivial
  have hDne : D ≠ Set.univ := fun h => hnontrivial (Or.inr h)
  have hDlarge : 1 < D.ncard := by
    by_contra! h
    exact hnontrivial (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h))
  have hDnonempty := Set.nonempty_of_ncard_ne_zero (ne_of_gt (by omega : 0 < D.ncard))
  let B := orbit G D
  let ρB : G →* Equiv.Perm B := MulAction.toPermHom G B
  have hproduct := hD.ncard_block_mul_ncard_orbit_eq hDnonempty
  change D.ncard * Nat.card B = Nat.card P at hproduct
  have hBlarge : 1 < Nat.card B := by
    by_contra! h
    have hlt := Set.ncard_lt_card hDne
    have hle := Nat.mul_le_mul_left D.ncard h
    rw [hproduct, mul_one] at hle
    omega
  have : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp hBlarge
  obtain ⟨π, hπ, heqv, sizeFiber⟩ := exists_partition_of_block D hD hDnonempty
  have heqv' (g : G) (x : P) : π (ρP g x) = ρB g (π x) := heqv g x
  have hP : ∀ x y, π x = π y → ¬ (fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l) x y :=
    independent_fibers_of_prime_line_size I π hπ hsP sizeLine hasLine nearest
      (fun x y l m hx hy => by
        obtain ⟨g, hgP, hgL⟩ := flags x y l m hx hy
        exact ⟨ρP g, ρL g, ρB g, hgP, hgL, hI g, heqv' g⟩)
  rw [hcardP] at hproduct
  rcases prime_block_sizes hsP hp hDlarge hBlarge hproduct with ⟨hDsize, hBsize⟩ | ⟨hDsize, hBsize⟩
  · have sizeFiber' (b : B) : {x | π x = b}.ncard = s + 1 := (sizeFiber b).trans hDsize
    let N := ρB.ker
    let C := orbitRel.Quotient N L
    let qL : L → C := Quotient.mk _
    have hCsurj : Function.Surjective qL := Quotient.mk_surjective
    have hNo := not_line_transitive_small_block_kernel I π ρP ρL ρB hI heqv' hP hsp hcardL
      sizePencil sizeFiber' x₀ l₀ hx₀
    obtain ⟨l, hl⟩ := not_forall.mp hNo
    have hneq : qL l ≠ qL l₀ := by
      intro h
      exact hl (mem_orbit_iff.mp (Quotient.exact h))
    have : Nontrivial C := ⟨qL l, qL l₀, hneq⟩
    have hLine : ∀ l m, qL l = qL m → ¬ (fun l m => l ≠ m ∧ ∃ x, I x l ∧ I x m) l m :=
      independent_fibers_of_prime_line_size (Function.swap I) qL hCsurj htP sizePencil
        hasPoint dual.2 (fun l m x y hx hy => by
          obtain ⟨g, hgP, hgL⟩ := flags x y l m hx hy
          obtain ⟨gC, hgC⟩ := exists_normalOrbitPerm (X := L) N g
          exact ⟨ρL g, ρP g, gC, hgL, hgP, fun l x => hI g x l, fun l => (hgC l).symm⟩)
    have hinj : Function.Injective ρB := by
      apply (MonoidHom.ker_eq_bot_iff ρB).mp
      apply bot_unique
      intro g hg
      have hgB : ρB g = 1 := MonoidHom.mem_ker.mp hg
      have hgfixP (x : P) : π (ρP g x) = π x := by rw [heqv', hgB, Equiv.Perm.one_apply]
      have hgfixL (l : L) : qL (ρL g l) = qL l := Quotient.sound ⟨⟨g, hg⟩, rfl⟩
      have hid := no_nontrivial_common_kernel I π qL lineUnique nearest hasPoint hasLine
        hte hodd sizePencil hP hLine (ρP g, ρL g) (hI g) hgfixP hgfixL
      exact Subgroup.mem_bot.mpr (hfaithful g (congrArg Prod.fst hid) (congrArg Prod.snd hid))
    exact no_faithful_small_block_quotient burnside ρP ρB hinj
      (fun a b => exists_smul_eq G a b) ((fun x y => x ≠ y ∧ ∃ l, I x l ∧ I y l)) π heqv'
      (fun g => collinear_perm_iff I _ _ (hI g)) (by omega) hse hte hp hBsize hG
      sizeFiber' (ncard_neighbors I lineUnique sizeLine sizePencil) hP
  · exact no_large_block_quotient I π lineUnique nearest hp (by omega) hte hsp htp hodd hBsize
      hpdiv sizeLine sizePencil (fun b => (sizeFiber b).trans hDsize) hP ρP ρL ρB
      hfaithful hI heqv'

end KantorParity

namespace OMA.R_arxiv_2610_38819_R1

open OMA.S_arxiv_2610_38819 KantorParity

/-- Burnside's dichotomy for transitive groups of prime degree. -/
def H1 : Prop :=
  ∀ (G B : Type) [Group G] [Finite G] [Finite B] (ρ : G →* Equiv.Perm B),
    Function.Injective ρ → (Nat.card B).Prime →
    (∀ b c : B, ∃ g : G, ρ g b = c) →
    Nat.card G ≤ Nat.card B * (Nat.card B - 1) ∨
      ∀ a b c d : B, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d

/-- Theorem 1 of Burness, Feng, and Lu. The same flag-transitive group acts
primitively on both sorts. -/
def H2 : Prop :=
  ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop), IsThickGQ I →
    ∀ (G : Type) [Group G] [Finite G]
      (ρP : G →* Equiv.Perm P) (ρL : G →* Equiv.Perm L),
      (∀ g, ρP g = 1 → ρL g = 1 → g = 1) →
      (∀ g x l, I (ρP g x) (ρL g l) ↔ I x l) →
      (∀ x y l m, I x l → I y m → ∃ g, ρP g x = y ∧ ρL g l = m) →
      @MulAction.IsPreprimitive G P (MulAction.compHom P ρP).toSMul →
      @MulAction.IsPreprimitive G L (MulAction.compHom L ρL).toSMul →
      IsClassical I ∨ IsClassical (Function.swap I)

/-- The imprimitive residual, where the chosen flag group fails simultaneous
primitivity and at least one of the three prime conditions fails. -/
def H3 : Prop :=
  ∀ (P L : Type) [Finite P] [Finite L] (I : P → L → Prop),
    IsThickGQ I →
    ∀ (G : Type) [Group G] [Finite G]
      (ρP : G →* Equiv.Perm P) (ρL : G →* Equiv.Perm L),
      (∀ g, ρP g = 1 → ρL g = 1 → g = 1) →
      (∀ g x l, I (ρP g x) (ρL g l) ↔ I x l) →
      (∀ x y l m, I x l → I y m → ∃ g, ρP g x = y ∧ ρL g l = m) →
      ¬ (@MulAction.IsPreprimitive G P (MulAction.compHom P ρP).toSMul ∧
        @MulAction.IsPreprimitive G L (MulAction.compHom L ρL).toSMul) →
      ∀ s t : ℕ, 2 ≤ s → 2 ≤ t →
        (∀ l : L, {x | I x l}.ncard = s + 1) →
        (∀ x : P, {l | I x l}.ncard = t + 1) →
        ¬ ((s + 1).Prime ∧ (t + 1).Prime ∧ (s * t + 1).Prime) →
        IsClassical I ∨ IsSporadic I ∨ IsClassical (Function.swap I) ∨ IsSporadic (Function.swap I)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2610_38819.main := by
  classical
  intro burnside published residual P L _ _ I hGeometry hGroup
  obtain ⟨hP, hL, s, t, hs, ht, hsizeL, hsizeP, huniq, hnear⟩ := hGeometry
  have hGeometry' : IsThickGQ I := ⟨hP, hL, s, t, hs, ht, hsizeL, hsizeP, huniq, hnear⟩
  obtain ⟨G, hpres, hflags⟩ := hGroup
  let ρP : G →* Equiv.Perm P := (MonoidHom.fst (Equiv.Perm P) (Equiv.Perm L)).comp G.subtype
  let ρL : G →* Equiv.Perm L := (MonoidHom.snd (Equiv.Perm P) (Equiv.Perm L)).comp G.subtype
  have faithful (g : G) (hp : ρP g = 1) (hl : ρL g = 1) : g = 1 :=
    Subtype.ext (Prod.ext hp hl)
  by_cases hPrimitive :
    @MulAction.IsPreprimitive G P (MulAction.compHom P ρP).toSMul ∧
      @MulAction.IsPreprimitive G L (MulAction.compHom L ρL).toSMul
  · rcases published P L I hGeometry' G ρP ρL faithful hpres hflags hPrimitive.1 hPrimitive.2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · apply residual P L I hGeometry' G ρP ρL faithful hpres hflags hPrimitive
        s t hs ht hsizeL hsizeP
    intro hprime
    let : Fintype P := Fintype.ofFinite P
    let : Fintype L := Fintype.ofFinite L
    have pPrimitive := point_primitive_of_three_prime burnside I ρP ρL hs ht
      hprime.1 hprime.2.1 hprime.2.2 hsizeL hsizeP huniq hnear faithful hpres hflags
    have hdual := dual_axioms I huniq hnear
    have lPrimitive := point_primitive_of_three_prime burnside (Function.swap I) ρL ρP
      ht hs hprime.2.1 hprime.1 (by simpa only [mul_comm t s] using hprime.2.2)
      hsizeP hsizeL hdual.1 hdual.2 (fun g hl hp => faithful g hp hl)
      (fun g l x => hpres g x l) (fun l m x y hx hy => by
        obtain ⟨g, hpg, hlg⟩ := hflags x y l m hx hy
        exact ⟨g, hlg, hpg⟩)
    exact hPrimitive ⟨pPrimitive, lPrimitive⟩

end OMA.R_arxiv_2610_38819_R1
