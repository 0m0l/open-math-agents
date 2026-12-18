import OMAStatements.S_mo_164484
open OMA.S_mo_164484
universe u v w

lemma oma_fixed_comm {A : Type u} [Group A] [Fintype A]
    {G : Type v} [CommGroup G] [Finite G]
    (h : (Fintype.card A).Coprime (Nat.card G))
    (r : A →* MulAut G) (z : A → G)
    (hz : ∀ a b, z (a * b) = z a * r a (z b)) :
    ∃ x, ∀ a, z a * r a x = x := by
  classical
  have hk : ∀ x : G, x ^ Fintype.card A = 1 → x = 1 := by
    intro x hx
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes h (orderOf_dvd_iff_pow_eq_one.mpr hx) (orderOf_dvd_natCard x)
  have hi : Function.Injective (fun x : G => x ^ Fintype.card A) := by
    intro x y he
    change x ^ Fintype.card A = y ^ Fintype.card A at he
    exact div_eq_one.mp (hk (x / y) (by rw [div_pow, he]; simp))
  let t := ∏ a : A, z a
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hi) t
  refine ⟨x, fun a => hi ?_⟩
  have ht : (∏ b : A, z (a * b)) = t := by
    exact Fintype.prod_equiv (Equiv.mulLeft a) _ _ (fun b => rfl)
  change (z a * r a x) ^ Fintype.card A = x ^ Fintype.card A
  simp only [hz, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_prod] at ht
  change z a ^ Fintype.card A * r a t = t at ht
  rw [← hx, map_pow] at ht
  simpa only [mul_pow] using ht

def oma_centerAct {A : Type u} [Group A] {G : Type v} [Group G]
    (r : A →* MulAut G) : A →* MulAut (Subgroup.center G) where
  toFun a :=
    { toFun := fun x => ⟨r a x, by
        apply Subgroup.mem_center_iff.mpr
        intro g
        obtain ⟨y, rfl⟩ := (r a).surjective g
        exact (Commute.map ((Subgroup.mem_center_iff.mp x.property) y) (r a).toMonoidHom)⟩
      invFun := fun x => ⟨r a⁻¹ x, by
        apply Subgroup.mem_center_iff.mpr
        intro g
        obtain ⟨y, rfl⟩ := (r a⁻¹).surjective g
        exact (Commute.map ((Subgroup.mem_center_iff.mp x.property) y) (r a⁻¹).toMonoidHom)⟩
      left_inv := fun x => Subtype.ext (show r a⁻¹ (r a (x:G)) = (x:G) by rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun x => Subtype.ext (show r a (r a⁻¹ (x:G)) = (x:G) by rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
      map_mul' := fun x y => Subtype.ext (map_mul (r a) (x:G) (y:G)) }
  map_one' := by ext x; change r 1 (x:G) = (x:G); simp
  map_mul' := fun a b => by ext x; change r (a*b) (x:G) = r a (r b (x:G)); simp [MulAut.mul_apply]

def oma_quotAct {A : Type u} [Group A] {G : Type v} [Group G]
    (r : A →* MulAut G) : A →* MulAut (G ⧸ Subgroup.center G) := by
  let f := fun a : A => QuotientGroup.map (Subgroup.center G) (Subgroup.center G)
    (r a).toMonoidHom (fun x hx => (oma_centerAct r a ⟨x,hx⟩).property)
  have hm (a b : A) (x : G ⧸ Subgroup.center G) : f (a*b) x = f a (f b x) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    change QuotientGroup.mk' _ (r (a*b) x) = QuotientGroup.mk' _ (r a (r b x))
    rw [map_mul, MulAut.mul_apply]
  have ho (x : G ⧸ Subgroup.center G) : f 1 x = x := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    change QuotientGroup.mk' _ (r 1 x) = QuotientGroup.mk' _ x
    simp
  exact
    { toFun := fun a =>
        { toFun := f a
          invFun := f a⁻¹
          left_inv := fun x => by rw [← hm, inv_mul_cancel, ho]
          right_inv := fun x => by rw [← hm, mul_inv_cancel, ho]
          map_mul' := map_mul (f a) }
      map_one' := by ext x; exact ho x
      map_mul' := fun a b => by ext x; exact hm a b x }

lemma oma_fixed {A : Type u} [Group A] [Fintype A]
    {p : ℕ} [Fact p.Prime] (h : (Fintype.card A).Coprime p)
    {G : Type v} [Group G] [Finite G] (hp : IsPGroup p G)
    (r : A →* MulAut G) (z : A → G)
    (hz : ∀ a b, z (a * b) = z a * r a (z b)) :
    ∃ x, ∀ a, z a * r a x = x := by
  classical
  by_cases hn : Subsingleton G
  · exact ⟨1, fun _ => Subsingleton.elim _ _⟩
  haveI : Nontrivial G := not_subsingleton_iff_nontrivial.mp hn
  haveI : Nontrivial (Subgroup.center G) := hp.center_nontrivial
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hlt : Nat.card (G ⧸ Subgroup.center G) < Nat.card G := by
    have hh := (Subgroup.center G).index_mul_card
    change Nat.card (G ⧸ Subgroup.center G) * Nat.card (Subgroup.center G) = Nat.card G at hh
    have h₁ : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card
    have h₂ : 0 < Nat.card (G ⧸ Subgroup.center G) := Nat.card_pos
    nlinarith
  obtain ⟨y, hy⟩ := oma_fixed h (hp.to_quotient (Subgroup.center G)) (oma_quotAct r) (q ∘ z)
    (fun a b => by change q (z (a*b)) = q (z a) * q (r a (z b)); rw [hz, map_mul])
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
  let w (a : A) : Subgroup.center G := ⟨g⁻¹ * z a * r a g, by
    have hh := hy a
    change q (z a) * q (r a g) = q g at hh
    exact (QuotientGroup.eq_one_iff _).mp (show q _ = 1 by rw [map_mul, map_mul, map_inv, mul_assoc, hh, inv_mul_cancel])⟩
  have hw (a b : A) : w (a*b) = w a * oma_centerAct r a (w b) := by
    apply Subtype.ext
    change g⁻¹ * z (a*b) * r (a*b) g = (g⁻¹ * z a * r a g) * r a (g⁻¹ * z b * r b g)
    rw [hz, map_mul r, MulAut.mul_apply]
    simp only [map_mul, map_inv]
    group
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card.mp (hp.to_subgroup (Subgroup.center G)))
  letI : CommGroup (Subgroup.center G) :=
    { (inferInstance : Group (Subgroup.center G)) with
      mul_comm := fun x y => Subtype.ext (((Subgroup.mem_center_iff.mp x.property) (y:G)).symm) }
  obtain ⟨x, hx⟩ := oma_fixed_comm (by rw [hk]; exact h.pow_right _) (oma_centerAct r) w hw
  refine ⟨g * x, fun a => ?_⟩
  have he := congrArg Subtype.val (hx a)
  change (g⁻¹ * z a * r a g) * r a (x : G) = (x : G) at he
  rw [map_mul]
  calc
    z a * (r a g * r a (x : G)) = g * ((g⁻¹ * z a * r a g) * r a (x : G)) := by group
    _ = _ := by rw [he]
termination_by Nat.card G

lemma oma_conj {A : Type u} [Group A] [Fintype A] {E : Type v} [Group E]
    {p : ℕ} [Fact p.Prime] (h : (Fintype.card A).Coprime p)
    (K : Subgroup E) [K.Normal] [Finite K] (hp : IsPGroup p K)
    (f g : A →* E) (he : ∀ a, f a * (g a)⁻¹ ∈ K) :
    ∃ k : K, ∀ a, f a * k = k * g a := by
  let r : A →* MulAut K :=
    { toFun := fun a =>
        { toFun := fun x => ⟨g a * x * (g a)⁻¹, Subgroup.Normal.conj_mem (inferInstance : K.Normal) (x:E) x.property (g a)⟩
          invFun := fun x => ⟨(g a)⁻¹ * x * g a, by simpa using
            (Subgroup.Normal.conj_mem (inferInstance : K.Normal) (x:E) x.property (g a)⁻¹)⟩
          left_inv := fun x => Subtype.ext (by change (g a)⁻¹ * (g a * (x:E) * (g a)⁻¹) * g a = x; group)
          right_inv := fun x => Subtype.ext (by change g a * ((g a)⁻¹ * (x:E) * g a) * (g a)⁻¹ = x; group)
          map_mul' := fun x y => Subtype.ext (by change g a * ((x:E) * y) * (g a)⁻¹ = (g a * (x:E) * (g a)⁻¹) * (g a * (y:E) * (g a)⁻¹); group) }
      map_one' := by ext x; change g 1 * (x:E) * (g 1)⁻¹ = x; simp
      map_mul' := fun a b => by
        ext x
        change g (a*b) * (x:E) * (g (a*b))⁻¹ = g a * (g b * (x:E) * (g b)⁻¹) * (g a)⁻¹
        rw [map_mul]; group }
  let z : A → K := fun a => ⟨f a * (g a)⁻¹, he a⟩
  have hz (a b : A) : z (a*b) = z a * r a (z b) := by
    apply Subtype.ext
    change f (a*b) * (g (a*b))⁻¹ = (f a * (g a)⁻¹) * (g a * (f b * (g b)⁻¹) * (g a)⁻¹)
    simp only [map_mul]
    group
  obtain ⟨k, hk⟩ := oma_fixed h hp r z hz
  refine ⟨k, fun a => ?_⟩
  have hh := congrArg Subtype.val (hk a)
  change (f a * (g a)⁻¹) * (g a * (k:E) * (g a)⁻¹) = k at hh
  calc
    f a * (k:E) = ((f a * (g a)⁻¹) * (g a * (k:E) * (g a)⁻¹)) * g a := by group
    _ = _ := by rw [hh]

def oma_desc {A : Type u} [Group A] {G : Type v} [Group G]
    (r : A →* MulAut G) (N : Subgroup G) [N.Normal]
    (h : ∀ a x, x ∈ N → r a x ∈ N) : A →* MulAut (G ⧸ N) := by
  let f := fun a : A => QuotientGroup.map N N (r a).toMonoidHom (h a)
  have hm (a b : A) (x : G ⧸ N) : f (a*b) x = f a (f b x) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N x
    change QuotientGroup.mk' N (r (a*b) x) = QuotientGroup.mk' N (r a (r b x))
    rw [map_mul, MulAut.mul_apply]
  have ho (x : G ⧸ N) : f 1 x = x := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N x
    change QuotientGroup.mk' N (r 1 x) = QuotientGroup.mk' N x
    simp
  exact
    { toFun := fun a =>
        { toFun := f a
          invFun := f a⁻¹
          left_inv := fun x => by rw [← hm, inv_mul_cancel, ho]
          right_inv := fun x => by rw [← hm, mul_inv_cancel, ho]
          map_mul' := map_mul (f a) }
      map_one' := by ext x; exact ho x
      map_mul' := fun a b => by ext x; exact hm a b x }

def oma_descAut {G : Type v} [Group G] (N : Subgroup G) [N.Normal]
    (h : ∀ (a : MulAut G) x, x ∈ N → a x ∈ N) : MulAut G →* MulAut (G ⧸ N) :=
  oma_desc (MonoidHom.id _) N h

lemma oma_char {G : Type u} [Group G] (N : Subgroup G) [N.Characteristic]
    (a : MulAut G) (x : G) (hx : x ∈ N) : a x ∈ N := by
  have he := Subgroup.characteristic_iff_map_eq.mp (inferInstance : N.Characteristic) a
  rw [← he]
  exact ⟨x, hx, rfl⟩

lemma oma_fixlift {A : Type u} [Group A] [Fintype A] {G : Type v} [Group G]
    {p : ℕ} [Fact p.Prime] (h : (Fintype.card A).Coprime p)
    (N : Subgroup G) [Finite N] (hp : IsPGroup p N)
    (r : A →* MulAut G) (hr : ∀ a x, x ∈ N → r a x ∈ N)
    (y : G) (hy : ∀ a, y⁻¹ * r a y ∈ N) :
    ∃ x : N, ∀ a, r a (y * x) = y * x := by
  let s : A →* MulAut N :=
    { toFun := fun a =>
        { toFun := fun x => ⟨r a x, hr a x x.property⟩
          invFun := fun x => ⟨r a⁻¹ x, hr a⁻¹ x x.property⟩
          left_inv := fun x => Subtype.ext (show r a⁻¹ (r a (x:G)) = (x:G) by rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
          right_inv := fun x => Subtype.ext (show r a (r a⁻¹ (x:G)) = (x:G) by rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
          map_mul' := fun x y => Subtype.ext (map_mul (r a) (x:G) (y:G)) }
      map_one' := by ext x; change r 1 (x:G) = (x:G); simp
      map_mul' := fun a b => by ext x; change r (a*b) (x:G) = r a (r b (x:G)); simp [MulAut.mul_apply] }
  let z (a : A) : N := ⟨y⁻¹ * r a y, hy a⟩
  have hz (a b : A) : z (a*b) = z a * s a (z b) := by
    apply Subtype.ext
    change y⁻¹ * r (a*b) y = (y⁻¹ * r a y) * r a (y⁻¹ * r b y)
    rw [map_mul r, MulAut.mul_apply]
    simp only [map_mul, map_inv]
    group
  obtain ⟨x, hx⟩ := oma_fixed h hp s z hz
  refine ⟨x, fun a => ?_⟩
  have he := congrArg Subtype.val (hx a)
  change (y⁻¹ * r a y) * r a (x:G) = x at he
  rw [map_mul]
  calc
    _ = y * ((y⁻¹ * r a y) * r a (x:G)) := by group
    _ = _ := by rw [he]

lemma oma_frattini_kernel {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p G) :
    IsPGroup p (oma_descAut (frattini G) (oma_char (frattini G))).ker := by
  classical
  let N := frattini G
  let q := QuotientGroup.mk' N
  let d := oma_descAut N (oma_char N)
  apply IsPGroup.of_card
  apply Nat.eq_prime_pow_of_unique_prime_dvd (Ne.symm (Nat.ne_of_lt Nat.card_pos))
  intro l hl hd
  by_contra hn
  letI : Fact l.Prime := ⟨hl⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' l hd
  let b : MulAut G := a.val
  have hb : orderOf b = l := by
    rw [← ha]
    exact orderOf_injective (Subgroup.subtype d.ker) Subtype.val_injective a
  let C := Subgroup.zpowers b
  letI := Fintype.ofFinite C
  have hC : (Fintype.card C).Coprime p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hb]
    exact hl.coprime_iff_not_dvd.mpr (fun hh => hn ((Nat.prime_dvd_prime_iff_eq hl Fact.out).mp hh))
  have hq (c : C) : d c = 1 := by
    have hc : C ≤ d.ker := Subgroup.zpowers_le.mpr a.property
    exact hc c.property
  let H : Subgroup G :=
    { carrier := {x | b x = x}
      one_mem' := map_one b
      mul_mem' := fun hx hy => by change b (_ * _) = _; rw [map_mul, hx, hy]
      inv_mem' := fun hx => by change b (_⁻¹) = _; rw [map_inv, hx] }
  have htop : H ⊔ N = ⊤ := by
    apply top_unique
    intro y _
    have hy (c : C) : y⁻¹ * (c : MulAut G) y ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      have hh := DFunLike.congr_fun (hq c) (q y)
      change q ((c : MulAut G) y) = q y at hh
      change q (y⁻¹ * (c : MulAut G) y) = 1
      rw [map_mul, map_inv, hh, inv_mul_cancel]
    obtain ⟨x, hx⟩ := oma_fixlift hC N (hp.to_subgroup N) C.subtype
      (fun a z hz => oma_char N a z hz) y hy
    have hmem : y * (x:G) ∈ H := hx ⟨b, Subgroup.mem_zpowers b⟩
    have hm := (H ⊔ N).mul_mem (show y * (x:G) ∈ H ⊔ N from (le_sup_left : H ≤ H ⊔ N) hmem)
      (show (x:G)⁻¹ ∈ H ⊔ N from (le_sup_right : N ≤ H ⊔ N) (N.inv_mem x.property))
    rwa [mul_inv_cancel_right] at hm
  have ht := frattini_nongenerating htop
  have he : b = 1 := by
    ext x
    exact (show x ∈ H from ht ▸ Subgroup.mem_top x)
  rw [he, orderOf_one] at hb
  exact hl.ne_one hb.symm

lemma oma_finite_group (T : Type u) [Finite T] : Finite (Group T) := by
  apply Finite.of_injective (fun g : Group T => g.mul)
  intro g h e
  exact Group.ext e

structure oma_carrier (n : ℕ) where
  val : Fin n

def oma_finEquiv (n : ℕ) : Fin n ≃ oma_carrier n :=
  ⟨oma_carrier.mk, oma_carrier.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩

instance (n : ℕ) : Finite (oma_carrier n) :=
  Finite.of_injective _ (oma_finEquiv n).symm.injective

instance (n : ℕ) : TopologicalSpace (oma_carrier n) := ⊥

instance (n : ℕ) : DiscreteTopology (oma_carrier n) := ⟨rfl⟩

abbrev oma_chom (P : ProfiniteGrp.{u}) (n : ℕ) (g : Group (oma_carrier n)) :=
  letI := g
  {f : P →* oma_carrier n // Continuous f}

abbrev oma_maps (P : ProfiniteGrp.{u}) (k : ℕ) :=
  Σ i : Fin (k+1), Σ g : Group (oma_carrier i.val), oma_chom P i.val g

lemma oma_hom_eq {P : ProfiniteGrp.{u}} {T : Type v} [Group T]
    [TopologicalSpace T] [T2Space T] {s : Finset P}
    (hs : (Subgroup.closure (s : Set P)).topologicalClosure = ⊤)
    (f g : P →* T) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ s, f x = g x) : f = g := by
  let H := f.eqLocus g
  have hc : IsClosed (H : Set P) := isClosed_eq hf hg
  have hh : Subgroup.closure (s : Set P) ≤ H := (Subgroup.closure_le H).mpr he
  have ht := Subgroup.topologicalClosure_minimal _ hh hc
  rw [hs] at ht
  ext x
  exact ht (Subgroup.mem_top x)

lemma oma_maps_finite (P : ProfiniteGrp.{u}) {s : Finset P}
    (hs : (Subgroup.closure (s : Set P)).topologicalClosure = ⊤) (k : ℕ) :
    Finite (oma_maps P k) := by
  classical
  letI (i : Fin (k+1)) : Finite (Group (oma_carrier i.val)) := oma_finite_group _
  letI (i : Fin (k+1)) (g : Group (oma_carrier i.val)) :
      Finite (oma_chom P i.val g) := by
    letI := g
    apply Finite.of_injective (fun f : {f : P →* oma_carrier i.val // Continuous f} => fun x : s => f.val x)
    intro f h he
    apply Subtype.ext
    apply oma_hom_eq hs _ _ f.property h.property
    intro x hx
    exact congrFun he ⟨x,hx⟩
  unfold oma_maps
  infer_instance

abbrev oma_ker {P : ProfiniteGrp.{u}} {k : ℕ} (f : oma_maps P k) : Subgroup P :=
  letI := f.2.1
  f.2.2.val.ker

instance {P : ProfiniteGrp.{u}} {k : ℕ} (f : oma_maps P k) : (oma_ker f).Normal := by
  letI := f.2.1
  exact MonoidHom.normal_ker f.2.2.val

abbrev oma_N (P : ProfiniteGrp.{u}) (k : ℕ) : Subgroup P :=
  ⨅ f : oma_maps P k, oma_ker f

instance oma_N_normal (P : ProfiniteGrp.{u}) (k : ℕ) : (oma_N P k).Normal := by
  constructor
  intro x hx y
  apply Subgroup.mem_iInf.mpr
  intro f
  exact Subgroup.Normal.conj_mem (inferInstance : (oma_ker f).Normal) x (Subgroup.mem_iInf.mp hx f) y

lemma oma_N_open {P : ProfiniteGrp.{u}} {s : Finset P}
    (hs : (Subgroup.closure (s : Set P)).topologicalClosure = ⊤) (k : ℕ) :
    IsOpen (oma_N P k : Set P) := by
  letI := oma_maps_finite P hs k
  rw [oma_N, Subgroup.coe_iInf]
  apply isOpen_iInter_of_finite
  intro f
  letI := f.2.1
  exact (isOpen_discrete {1}).preimage f.2.2.property

abbrev oma_Q (P : ProfiniteGrp.{u}) (k : ℕ) := P ⧸ oma_N P k

abbrev oma_q (P : ProfiniteGrp.{u}) (k : ℕ) : P →* oma_Q P k :=
  QuotientGroup.mk' _

lemma oma_N_le {P : ProfiniteGrp.{u}} {m n : ℕ} (hm : m ≤ n) : oma_N P n ≤ oma_N P m := by
  intro x hx
  apply Subgroup.mem_iInf.mpr
  rintro ⟨i, g, f⟩
  exact Subgroup.mem_iInf.mp hx ⟨⟨i.val, by omega⟩, g, f⟩

lemma oma_N_pres {P : ProfiniteGrp.{u}} (k : ℕ) (a : MulAut P)
    (ha : Continuous a) (x : P) (hx : x ∈ oma_N P k) : a x ∈ oma_N P k := by
  apply Subgroup.mem_iInf.mpr
  rintro ⟨i,g,f⟩
  letI := g
  exact Subgroup.mem_iInf.mp hx ⟨i,g,⟨f.val.comp a.toMonoidHom, f.property.comp ha⟩⟩

lemma oma_N_le_ker {P : ProfiniteGrp.{u}} {T : Type v} [Group T] [Finite T]
    [TopologicalSpace T] [DiscreteTopology T]
    {k : ℕ} (hk : Nat.card T ≤ k) (f : P →* T) (hf : Continuous f) :
    oma_N P k ≤ f.ker := by
  classical
  letI := Fintype.ofFinite T
  let e : T ≃ oma_carrier (Nat.card T) := ((Fintype.equivFin T).trans
    (finCongr Nat.card_eq_fintype_card.symm)).trans (oma_finEquiv _)
  let g : Group (oma_carrier (Nat.card T)) := e.symm.group
  letI := g
  let E : T ≃* oma_carrier (Nat.card T) := e.symm.mulEquiv.symm
  intro x hx
  have he := Subgroup.mem_iInf.mp hx
    (⟨⟨Nat.card T, by omega⟩, g,
      ⟨E.toMonoidHom.comp f, (continuous_of_discreteTopology : Continuous (e : T → _)).comp hf⟩⟩ : oma_maps P k)
  apply E.injective
  change E (f x) = E 1
  rw [map_one]
  exact he

lemma oma_sep {P : ProfiniteGrp.{u}} (x y : P)
    (h : ∀ k, oma_q P k x = oma_q P k y) : x = y := by
  by_contra hn
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := {x / y}ᶜ) isClosed_singleton.isOpen_compl (by
      exact fun hh => hn (div_eq_one.mp (Eq.symm hh)))
  letI := QuotientGroup.discreteTopology U.isOpen'
  letI : Finite (P ⧸ U.toSubgroup) := finite_of_compact_of_discrete
  have hh := oma_N_le_ker (P := P) (le_refl (Nat.card (P ⧸ U.toSubgroup)))
    (QuotientGroup.mk' U.toSubgroup) QuotientGroup.continuous_mk
  have hm := hh (QuotientGroup.eq_iff_div_mem.mp (h _))
  have hu : x / y ∈ U.toSubgroup := (QuotientGroup.eq_one_iff _).mp hm
  exact (hU hu) rfl

lemma oma_max_card {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p G) (M : Subgroup G) (hm : IsCoatom M) :
    ∃ h : M.Normal, letI := h; Nat.card (G ⧸ M) = p := by
  letI := hp.isNilpotent
  have hN : M.Normal := Subgroup.normalizer_eq_top_iff.mp
    (hm.lt_iff.mp (Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.mpr hm.1)))
  letI := hN
  let q := QuotientGroup.mk' M
  have hsur := QuotientGroup.mk'_surjective M
  have ht (H : Subgroup (G ⧸ M)) (h : H ≠ ⊥) : H = ⊤ := by
    apply Subgroup.comap_injective hsur
    rw [Subgroup.comap_top]
    apply hm.lt_iff.mp
    apply lt_of_le_of_ne (Subgroup.ker_le_comap q H |> fun h => by simpa [q] using h)
    intro he
    apply h
    apply Subgroup.comap_injective hsur
    exact he.symm.trans (QuotientGroup.ker_mk' M).symm
  have hn : Nontrivial (G ⧸ M) := by
    obtain ⟨x,hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hm.1)
    exact ⟨⟨q x, 1, fun h => hx.2 ((QuotientGroup.eq_one_iff _).mp h)⟩⟩
  letI := hn
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (hp.to_quotient M)
  have hk0 : k ≠ 0 := by
    intro he
    have hh : 1 < Nat.card (G ⧸ M) := Finite.one_lt_card
    simp [hk, he] at hh
  have hd : p ∣ Nat.card (G ⧸ M) := by
    rw [hk]
    exact dvd_pow_self p hk0
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' p hd
  have hne : Subgroup.zpowers a ≠ ⊥ := by
    intro he
    have hx : a ∈ Subgroup.zpowers a := Subgroup.mem_zpowers a
    rw [he, Subgroup.mem_bot] at hx
    rw [hx, orderOf_one] at ha
    exact (Fact.out : p.Prime).ne_one ha.symm
  refine ⟨hN, ?_⟩
  calc
    Nat.card (G ⧸ M) = Nat.card (⊤ : Subgroup (G ⧸ M)) := (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
    _ = Nat.card (Subgroup.zpowers a) := by rw [ht _ hne]
    _ = p := (Nat.card_zpowers a).trans ha

def oma_Qmap {P : ProfiniteGrp.{u}} {m n : ℕ} (hm : m ≤ n) : oma_Q P n →* oma_Q P m :=
  QuotientGroup.map _ _ (MonoidHom.id P) (oma_N_le hm)

def oma_action {P : ProfiniteGrp.{u}} {A : Type v} [Group A]
    (r : A →* MulAut P) (hr : ∀ a, Continuous (r a)) (n : ℕ) :
    A →* MulAut (oma_Q P n) :=
  oma_desc r _ (fun a => oma_N_pres n (r a) (hr a))

lemma oma_phi {P : ProfiniteGrp.{u}} {p n : ℕ} [Fact p.Prime] [Finite (oma_Q P n)]
    [DiscreteTopology (oma_Q P n)] (hp : IsPGroup p (oma_Q P n))
    {x : P} (hx : x ∈ oma_N P p) : oma_q P n x ∈ frattini (oma_Q P n) := by
  unfold frattini
  apply Subgroup.mem_iInf.mpr
  intro M
  apply Subgroup.mem_iInf.mpr
  intro hM
  change IsCoatom M at hM
  obtain ⟨hN,hc⟩ := oma_max_card hp M hM
  letI := hN
  letI := QuotientGroup.discreteTopology (isOpen_discrete (M : Set (oma_Q P n)))
  have hh := oma_N_le_ker hc.le ((QuotientGroup.mk' M).comp (oma_q P n))
    (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk) hx
  exact (QuotientGroup.eq_one_iff _).mp hh

lemma oma_phi_agree {P : ProfiniteGrp.{u}} {p n : ℕ} [Fact p.Prime] [Finite (oma_Q P n)]
    [DiscreteTopology (oma_Q P n)] (hp : IsPGroup p (oma_Q P n))
    (f g : MulAut (oma_Q P n)) (h : ∀ x : P, ∃ y z : P,
      oma_q P n y = f (oma_q P n x) ∧ oma_q P n z = g (oma_q P n x) ∧
        oma_q P p y = oma_q P p z) :
    oma_descAut (frattini (oma_Q P n)) (oma_char _) f =
      oma_descAut (frattini (oma_Q P n)) (oma_char _) g := by
  ext t
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ t
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  obtain ⟨y,z,hy,hz,he⟩ := h x
  change QuotientGroup.mk' _ (f (oma_q P n x)) = QuotientGroup.mk' _ (g (oma_q P n x))
  rw [← hy, ← hz]
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [← map_div]
  exact oma_phi hp (QuotientGroup.eq_iff_div_mem.mp he)

lemma oma_level {P : ProfiniteGrp.{u}} {A : Type v} [Group A] [Fintype A]
    {p : ℕ} [Fact p.Prime] (ha : (Fintype.card A).Coprime p)
    (r s : A →* MulAut P) (hr : ∀ a, Continuous (r a)) (hs : ∀ a, Continuous (s a))
    (he : oma_action r hr p = oma_action s hs p) (n : ℕ)
    [Finite (oma_Q P n)] [DiscreteTopology (oma_Q P n)] (hp : IsPGroup p (oma_Q P n)) :
    ∃ k : MulAut (oma_Q P n), ∀ a, oma_action r hr n a * k = k * oma_action s hs n a := by
  let d := oma_descAut (frattini (oma_Q P n)) (oma_char _)
  have hh (a : A) : d (oma_action r hr n a) = d (oma_action s hs n a) := by
    apply oma_phi_agree hp
    intro x
    exact ⟨r a x, s a x, rfl, rfl, DFunLike.congr_fun (DFunLike.congr_fun he a) (oma_q P p x)⟩
  obtain ⟨k,hk⟩ := oma_conj ha d.ker (oma_frattini_kernel hp)
    (oma_action r hr n) (oma_action s hs n) (fun a => by
      change d (_ * _) = 1
      rw [map_mul, map_inv, hh, mul_inv_cancel])
  exact ⟨k, hk⟩

lemma oma_base_inj {P : ProfiniteGrp.{u}} {A : Type v} [Group A] [Fintype A]
    {p : ℕ} [Fact p.Prime] (ha : (Fintype.card A).Coprime p)
    (r : A →* MulAut P) (hr : ∀ a, Continuous (r a)) (hi : Function.Injective r)
    [∀ n, Finite (oma_Q P n)] [∀ n, DiscreteTopology (oma_Q P n)]
    (hp : ∀ n, IsPGroup p (oma_Q P n)) : Function.Injective (oma_action r hr p) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro a h
  have he : oma_action r hr p a = 1 := h
  suffices hh : r a = 1 by
    exact Subgroup.mem_bot.mpr (hi (hh.trans (map_one r).symm))
  ext x
  apply oma_sep
  intro n
  let d := oma_descAut (frattini (oma_Q P n)) (oma_char _)
  let k := oma_action r hr n a
  have hk : k ∈ d.ker := by
    change d k = 1
    rw [← map_one d]
    apply oma_phi_agree (hp n)
    intro y
    exact ⟨r a y, y, rfl, rfl, DFunLike.congr_fun he (oma_q P p y)⟩
  let b : d.ker := ⟨k,hk⟩
  have hb : b ^ Fintype.card A = 1 := by
    apply Subtype.ext
    change k ^ Fintype.card A = 1
    rw [← map_pow, pow_card_eq_one, map_one]
  obtain ⟨j,hj⟩ := (IsPGroup.iff_card.mp (oma_frattini_kernel (hp n)))
  have hc : (Fintype.card A).Coprime (Nat.card d.ker) := by
    change Nat.Coprime _ (Nat.card (oma_descAut (frattini (oma_Q P n)) (oma_char _)).ker)
    rw [hj]
    exact ha.pow_right _
  have hb1 : b = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_iff_pow_eq_one.mpr hb) (orderOf_dvd_natCard b))
  exact DFunLike.congr_fun (congrArg Subtype.val hb1) (oma_q P n x)

lemma oma_Qmap_pres {P : ProfiniteGrp.{u}} {m n : ℕ} (hm : m ≤ n)
    [DiscreteTopology (oma_Q P n)] (k : MulAut (oma_Q P n)) :
    ∀ x, x ∈ (oma_Qmap hm (P := P)).ker → k x ∈ (oma_Qmap hm (P := P)).ker := by
  intro y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
  obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective (oma_N P n) (k (oma_q P n x))
  have hx : x ∈ oma_N P m := (QuotientGroup.eq_one_iff _).mp hy
  have ht : z ∈ oma_N P m := by
    apply Subgroup.mem_iInf.mpr
    rintro ⟨i,g,f⟩
    letI := g
    let l := QuotientGroup.lift (oma_N P n) f.val (fun a ha =>
      Subgroup.mem_iInf.mp (oma_N_le hm ha) ⟨i,g,f⟩)
    have hcont : Continuous (l.comp (k.toMonoidHom.comp (oma_q P n))) :=
      (continuous_of_discreteTopology : Continuous l).comp
        ((continuous_of_discreteTopology : Continuous k).comp QuotientGroup.continuous_mk)
    have hh := Subgroup.mem_iInf.mp hx (⟨i,g,⟨_,hcont⟩⟩ : oma_maps P m)
    change l (k (oma_q P n x)) = 1 at hh
    rw [← hz] at hh
    exact hh
  change oma_Qmap hm (k (oma_q P n x)) = 1
  rw [← hz]
  exact (QuotientGroup.eq_one_iff _).mpr ht

lemma oma_Qmap_surj {P : ProfiniteGrp.{u}} {m n : ℕ} (hm : m ≤ n) :
    Function.Surjective (oma_Qmap (P := P) hm) := by
  intro t
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ t
  exact ⟨oma_q P n x, rfl⟩

lemma oma_lower {P : ProfiniteGrp.{u}} {m n : ℕ} (hm : m ≤ n) [DiscreteTopology (oma_Q P n)] :
    ∃ l : MulAut (oma_Q P n) →* MulAut (oma_Q P m), ∀ k x,
      l k (oma_Qmap hm x) = oma_Qmap hm (k x) := by
  let f := oma_Qmap (P := P) hm
  let e := QuotientGroup.quotientKerEquivOfSurjective f (oma_Qmap_surj hm)
  refine ⟨(MulAut.congr e).toMonoidHom.comp (oma_descAut f.ker (oma_Qmap_pres hm)), ?_⟩
  intro k x
  change e ((oma_descAut f.ker (oma_Qmap_pres hm) k) (e.symm (f x))) = _
  have hx : e (QuotientGroup.mk' _ x) = f x := rfl
  rw [← hx, MulEquiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 1000000 in
lemma oma_compact_conj {P : ProfiniteGrp.{u}} {A : Type v} [Group A]
    (r s : A →* MulAut P) (hr : ∀ a, Continuous (r a)) (hs : ∀ a, Continuous (s a))
    [∀ n, Finite (oma_Q P n)] [∀ n, DiscreteTopology (oma_Q P n)]
    (hex : ∀ n, ∃ k : MulAut (oma_Q P n),
      ∀ a, oma_action r hr n a * k = k * oma_action s hs n a) :
    ∃ k : P ≃ₜ* P, ∀ a x, r a (k x) = k (s a x) := by
  classical
  let X := (P → P) × (P → P)
  let q := oma_q P
  let good (n : ℕ) := {k : MulAut (oma_Q P n) //
      ∀ a, oma_action r hr n a * k = k * oma_action s hs n a}
  let T (n : ℕ) (k : MulAut (oma_Q P n)) : Set X :=
    {z | ∀ x : P, q n (z.1 x) = k (q n x) ∧ q n (z.2 x) = k.symm (q n x)}
  let S (n : ℕ) : Set X := ⋃ k : good n, T n k.val
  have hcq (n : ℕ) : Continuous (q n) := QuotientGroup.continuous_mk
  have hclosed (n : ℕ) : IsClosed (S n) := by
    apply isClosed_iUnion_of_finite
    intro k
    change IsClosed (T n k.val)
    have hT : T n k.val = ⋂ x : P,
        {z : X | q n (z.1 x) = k.val (q n x)} ∩
        {z : X | q n (z.2 x) = k.val.symm (q n x)} := by
      ext z
      simp [T]
    rw [hT]
    apply isClosed_iInter
    intro x
    exact (isClosed_eq ((hcq n).comp ((continuous_apply x).comp continuous_fst))
      continuous_const).inter
      (isClosed_eq ((hcq n).comp ((continuous_apply x).comp continuous_snd)) continuous_const)
  have hne (n : ℕ) : (S n).Nonempty := by
    obtain ⟨k,hk⟩ := hex n
    have hsur := QuotientGroup.mk'_surjective (oma_N P n)
    choose l hl using hsur
    refine ⟨⟨fun x => l (k (q n x)), fun x => l (k.symm (q n x))⟩, ?_⟩
    exact Set.mem_iUnion.mpr ⟨⟨k,hk⟩, fun x => ⟨hl _, hl _⟩⟩
  have hle {m n : ℕ} (hm : m ≤ n) : S n ⊆ S m := by
    intro z hz
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hz
    obtain ⟨l,hlapply⟩ := oma_lower (P := P) hm
    have hl (a : A) : oma_action r hr m a * l k.val = l k.val * oma_action s hs m a := by
      ext t
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ t
      change oma_action r hr m a (l k.val (oma_Qmap hm (q n x))) =
        l k.val (oma_Qmap hm (q n (s a x)))
      rw [hlapply, hlapply]
      obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective _ (k.val (q n x))
      rw [← hy]
      change oma_Qmap hm (q n (r a y)) = oma_Qmap hm (k.val (q n (s a x)))
      apply congrArg (oma_Qmap hm)
      have hh := DFunLike.congr_fun (k.property a) (q n x)
      change oma_action r hr n a (k.val (q n x)) = k.val (q n (s a x)) at hh
      rw [← hy] at hh
      exact hh
    refine Set.mem_iUnion.mpr ⟨⟨l k.val, hl⟩, fun x => ⟨?_,?_⟩⟩
    · change oma_Qmap hm (q n (z.1 x)) = l k.val (oma_Qmap hm (q n x))
      rw [hlapply, (hk x).1]
    · change oma_Qmap hm (q n (z.2 x)) = (l k.val).symm (oma_Qmap hm (q n x))
      rw [show (l k.val).symm = l k.val⁻¹ from (map_inv l k.val).symm, hlapply, (hk x).2]
      rfl
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun m n => ⟨max m n, hle (le_max_left _ _), hle (le_max_right _ _)⟩)
    hne (fun n => (hclosed n).isCompact) hclosed
  have hz' (n : ℕ) := Set.mem_iUnion.mp (Set.mem_iInter.mp hz n)
  choose k hk using hz'
  let j : P → ∀ n, oma_Q P n := fun x n => q n x
  have hj : Continuous j := continuous_pi hcq
  have hji : Function.Injective j := fun x y h => oma_sep x y (congrFun h)
  have hcont (f : P → P) (g : ∀ n, oma_Q P n → oma_Q P n)
      (hg : ∀ n x, q n (f x) = g n (q n x)) : Continuous f := by
    apply (hj.isClosedEmbedding hji).isEmbedding.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro n
    have he : (fun x => (j ∘ f) x n) = g n ∘ q n := funext (hg n)
    rw [he]
    exact continuous_of_discreteTopology.comp (hcq n)
  let e : P ≃* P :=
    { toFun := z.1
      invFun := z.2
      left_inv := fun x => oma_sep _ _ (fun n => by rw [(hk n _).2, (hk n _).1, MulEquiv.symm_apply_apply])
      right_inv := fun x => oma_sep _ _ (fun n => by rw [(hk n _).1, (hk n _).2, MulEquiv.apply_symm_apply])
      map_mul' := fun x y => oma_sep _ _ (fun n => by
        change q n (z.1 (x*y)) = q n (z.1 x * z.1 y)
        rw [(hk n _).1, map_mul (q n) x y, map_mul (q n), map_mul, (hk n x).1, (hk n y).1]) }
  refine ⟨{ toMulEquiv := e, continuous_toFun := hcont z.1 (fun n => (k n).val) (fun n x => (hk n x).1)
            continuous_invFun := hcont z.2 (fun n => (k n).val.symm) (fun n x => (hk n x).2) }, ?_⟩
  intro a x
  apply oma_sep
  intro n
  change oma_action r hr n a (q n (z.1 x)) = q n (z.1 (s a x))
  rw [(hk n x).1, (hk n (s a x)).1]
  exact DFunLike.congr_fun ((k n).property a) (q n x)

lemma oma_sd {P : ProfiniteGrp.{u}} {A : Type v} [Group A] [TopologicalSpace A]
    (r s : A →* MulAut P) (k : P ≃ₜ* P) (hk : ∀ a x, r a (k x) = k (s a x)) :
    letI : TopologicalSpace (SemidirectProduct P A s) :=
      TopologicalSpace.induced (SemidirectProduct.equivProd (φ := s)) (inferInstance : TopologicalSpace (P × A))
    letI : TopologicalSpace (SemidirectProduct P A r) :=
      TopologicalSpace.induced (SemidirectProduct.equivProd (φ := r)) (inferInstance : TopologicalSpace (P × A))
    Nonempty (SemidirectProduct P A s ≃ₜ* SemidirectProduct P A r) := by
  letI : TopologicalSpace (SemidirectProduct P A s) :=
    TopologicalSpace.induced (SemidirectProduct.equivProd (φ := s)) (inferInstance : TopologicalSpace (P × A))
  letI : TopologicalSpace (SemidirectProduct P A r) :=
    TopologicalSpace.induced (SemidirectProduct.equivProd (φ := r)) (inferInstance : TopologicalSpace (P × A))
  let e : SemidirectProduct P A s ≃* SemidirectProduct P A r :=
    { toFun := fun x => ⟨k x.left, x.right⟩
      invFun := fun x => ⟨k.symm x.left, x.right⟩
      left_inv := fun x => SemidirectProduct.ext (k.symm_apply_apply _) rfl
      right_inv := fun x => SemidirectProduct.ext (k.apply_symm_apply _) rfl
      map_mul' := fun x y => SemidirectProduct.ext (by
        change k (x.left * s x.right y.left) = k x.left * r x.right (k y.left)
        rw [map_mul, hk]) rfl }
  have hs : Continuous (SemidirectProduct.equivProd (φ := s)) := continuous_induced_dom
  have hr : Continuous (SemidirectProduct.equivProd (φ := r)) := continuous_induced_dom
  refine ⟨{ toMulEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }⟩
  · apply continuous_induced_rng.mpr
    exact (k.continuous.comp hs.fst).prodMk hs.snd
  · apply continuous_induced_rng.mpr
    exact (k.symm.continuous.comp hr.fst).prodMk hr.snd

abbrev oma_keyType (P : ProfiniteGrp.{u}) (p : ℕ) :=
  Σ i : Fin (Nat.card (MulAut (oma_Q P p)) + 1),
    Group (Fin i.val) × (Fin i.val → MulAut (oma_Q P p))

def oma_key {P : ProfiniteGrp.{u}} {p : ℕ} [Fact p.Prime]
    [∀ n, Finite (oma_Q P n)] [∀ n, DiscreteTopology (oma_Q P n)]
    (hp : ∀ n, IsPGroup p (oma_Q P n)) (A : CoprimeAction p P) : oma_keyType P p := by
  letI := A.group
  have hi := oma_base_inj (by simpa using A.coprime) A.action A.continuous A.faithful hp
  have hc := Nat.card_le_card_of_injective _ hi
  exact ⟨⟨A.size, by simpa using Nat.lt_succ_of_le hc⟩, A.group, oma_action A.action A.continuous p⟩

set_option maxHeartbeats 1000000 in
lemma oma_key_eq {P : ProfiniteGrp.{u}} {p : ℕ} [Fact p.Prime]
    [∀ n, Finite (oma_Q P n)] [∀ n, DiscreteTopology (oma_Q P n)]
    (hp : ∀ n, IsPGroup p (oma_Q P n)) (A B : CoprimeAction p P)
    (he : oma_key hp A = oma_key hp B) : SemidirectIsomorphic A B := by
  rcases A with ⟨n,g,h,r,hi,hr⟩
  rcases B with ⟨m,j,h',s,hi',hs⟩
  have hn : n = m := congrArg (fun k : oma_keyType P p => k.1.val) he
  subst m
  have hd := eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hj : g = j := congrArg Prod.fst hd
  subst j
  letI := g
  have hact : oma_action s hs p = oma_action r hr p :=
    DFunLike.ext _ _ (fun a => (congrFun (congrArg Prod.snd hd) a).symm)
  obtain ⟨k,hk⟩ := oma_compact_conj s r hs hr
    (fun t => oma_level (by simpa using h) s r hs hr hact t (hp t))
  exact oma_sd s r k hk

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_164484.main := by
  classical
  intro p hprime P hP hfg
  obtain ⟨s,hs⟩ := hfg
  letI : Fact p.Prime := ⟨hprime⟩
  letI (n : ℕ) : DiscreteTopology (oma_Q P n) := QuotientGroup.discreteTopology (oma_N_open hs n)
  letI (n : ℕ) : Finite (oma_Q P n) := finite_of_compact_of_discrete
  have hp (n : ℕ) : IsPGroup p (oma_Q P n) := hP _ (oma_N_open hs n)
  letI (i : Fin (Nat.card (MulAut (oma_Q P p)) + 1)) : Finite (Group (Fin i.val)) := oma_finite_group _
  letI : Finite (oma_keyType P p) := by unfold oma_keyType; infer_instance
  let R := SemidirectIsomorphic (p := p) (P := P)
  have he (x : Quot R) : ∃ a : CoprimeAction p P, Quot.mk R a = x := Quot.exists_rep x
  choose a ha using he
  apply Finite.of_injective (fun x : Quot R => oma_key hp (a x))
  intro x y hxy
  rw [← ha x, ← ha y]
  exact Quot.sound (oma_key_eq hp _ _ hxy)
