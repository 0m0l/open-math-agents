import OMAStatements.S_mo_407675
-- Problem: Localization of the injective hull of a commutative non-Noetherian ring
-- Upstream: formal-conjectures statements/mo-407675.lean:0 (declaration OMA.S_mo_407675.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace H407675

open Filter

/-- The local Frobenius algebra `ℚ ⊕ ℚⁿ ⊕ ℚ`. -/
structure A (n : ℕ) where
  a : ℚ
  v : Fin n → ℚ
  c : ℚ

namespace A
variable {n : ℕ}

lemma ext' {x y : A n} (h1 : x.a = y.a) (h2 : ∀ i, x.v i = y.v i) (h3 : x.c = y.c) : x = y := by
  cases x; cases y
  have : _ = _ := funext h2
  simp_all

instance : Zero (A n) := ⟨⟨0, 0, 0⟩⟩
instance : One (A n) := ⟨⟨1, 0, 0⟩⟩
instance : Add (A n) := ⟨fun x y => ⟨x.a + y.a, x.v + y.v, x.c + y.c⟩⟩
instance : Neg (A n) := ⟨fun x => ⟨-x.a, -x.v, -x.c⟩⟩
instance : Mul (A n) :=
  ⟨fun x y => ⟨x.a * y.a, x.a • y.v + y.a • x.v, x.a * y.c + y.a * x.c + x.v ⬝ᵥ y.v⟩⟩

@[simp] lemma zero_a : (0 : A n).a = 0 := rfl
@[simp] lemma zero_v : (0 : A n).v = 0 := rfl
@[simp] lemma zero_c : (0 : A n).c = 0 := rfl
@[simp] lemma one_a : (1 : A n).a = 1 := rfl
@[simp] lemma one_v : (1 : A n).v = 0 := rfl
@[simp] lemma one_c : (1 : A n).c = 0 := rfl
@[simp] lemma add_a (x y : A n) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_v (x y : A n) : (x + y).v = x.v + y.v := rfl
@[simp] lemma add_c (x y : A n) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : A n) : (-x).a = -x.a := rfl
@[simp] lemma neg_v (x : A n) : (-x).v = -x.v := rfl
@[simp] lemma neg_c (x : A n) : (-x).c = -x.c := rfl
@[simp] lemma mul_a (x y : A n) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_v (x y : A n) : (x * y).v = x.a • y.v + y.a • x.v := rfl
@[simp] lemma mul_c (x y : A n) : (x * y).c = x.a * y.c + y.a * x.c + x.v ⬝ᵥ y.v := rfl

instance : CommRing (A n) := CommRing.ofMinimalAxioms
  (by intro x y z; apply A.ext' <;> simp [add_assoc])
  (by intro x; apply A.ext' <;> simp)
  (by intro x; apply A.ext' <;> simp)
  (by
    intro x y z
    refine A.ext' ?_ (fun i => ?_) ?_
    · simp [mul_assoc]
    · simp; ring
    · simp [add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul]; ring)
  (by
    intro x y
    refine A.ext' ?_ (fun i => ?_) ?_
    · simp [mul_comm]
    · simp; ring
    · simp [dotProduct_comm x.v y.v]; ring)
  (by intro x; apply A.ext' <;> simp)
  (by
    intro x y z
    refine A.ext' ?_ (fun i => ?_) ?_
    · simp [mul_add]
    · simp; ring
    · simp [dotProduct_add]; ring)

@[simp] lemma sub_a (x y : A n) : (x - y).a = x.a - y.a := by simp [sub_eq_add_neg]
@[simp] lemma sub_v (x y : A n) : (x - y).v = x.v - y.v := by simp [sub_eq_add_neg]
@[simp] lemma sub_c (x y : A n) : (x - y).c = x.c - y.c := by simp [sub_eq_add_neg]

def scalar (n : ℕ) : ℚ →+* A n where
  toFun q := ⟨q, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by apply A.ext' <;> simp
  map_mul' x y := by apply A.ext' <;> simp

@[simp] lemma scalar_a (q : ℚ) : (scalar n q).a = q := rfl
@[simp] lemma scalar_v (q : ℚ) : (scalar n q).v = 0 := rfl
@[simp] lemma scalar_c (q : ℚ) : (scalar n q).c = 0 := rfl

instance : Algebra ℚ (A n) := (scalar n).toAlgebra

lemma smul_def' (q : ℚ) (x : A n) : q • x = scalar n q * x := rfl
@[simp] lemma smul_a (q : ℚ) (x : A n) : (q • x).a = q * x.a := by simp [smul_def']
@[simp] lemma smul_v (q : ℚ) (x : A n) : (q • x).v = q • x.v := by simp [smul_def']
@[simp] lemma smul_c (q : ℚ) (x : A n) : (q • x).c = q * x.c := by simp [smul_def']

/-- Every `ℚ`-functional on `A n` is `x ↦ (y * x).c` for some `y`. -/
lemma repr (ψ : A n →ₗ[ℚ] ℚ) : ∃ y : A n, ∀ x, ψ x = (y * x).c := by
  refine ⟨⟨ψ ⟨0, 0, 1⟩, fun i => ψ ⟨0, Pi.single i 1, 0⟩, ψ ⟨1, 0, 0⟩⟩, fun x => ?_⟩
  have hv : ∀ w : Fin n → ℚ, ψ ⟨0, w, 0⟩ = ∑ i, ψ ⟨0, Pi.single i 1, 0⟩ * w i := by
    intro w
    let φ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun w => ψ ⟨0, w, 0⟩
        map_add' := fun u w => by rw [← map_add]; congr 1; apply A.ext' <;> simp
        map_smul' := fun q w => by rw [RingHom.id_apply, ← map_smul]; congr 1; apply A.ext' <;> simp }
    have : φ w = ∑ i, φ (Pi.single i 1) * w i := by
      conv_lhs => rw [pi_eq_sum_univ' w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    exact this
  have hx : x = x.a • (⟨1, 0, 0⟩ : A n) + ⟨0, x.v, 0⟩ + x.c • (⟨0, 0, 1⟩ : A n) := by
    apply A.ext' <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, hv]
  simp [dotProduct]
  ring

lemma nondeg (x : A n) (h : ∀ r : A n, (r * x).c = 0) : x = 0 := by
  refine A.ext' ?_ (fun i => ?_) ?_
  · simpa using h ⟨0, 0, 1⟩
  · simpa [single_dotProduct] using h ⟨0, Pi.single i 1, 0⟩
  · simpa using h 1

lemma eq_zero_of_mul {u y : A n} (hu : u.a ≠ 0) (h : u * y = 0) : y = 0 := by
  have ha : y.a = 0 := by
    have := congrArg A.a h; simpa [hu] using this
  have hv : y.v = 0 := by
    have := congrArg A.v h; simpa [hu, ha] using this
  have hc : y.c = 0 := by
    have := congrArg A.c h; simpa [hu, ha, hv] using this
  apply A.ext' <;> simp [ha, hv, hc]

end A

abbrev R := ∀ n : ℕ, A n

lemma baer : Module.Baer R R := by
  classical
  intro I f
  have hmem : ∀ (n : ℕ) (x : R), x ∈ I → Pi.single n (x n) ∈ I := by
    intro n x hx
    have : (Pi.single n (x n) : R) = Pi.single n 1 * x := by
      ext1 k
      by_cases hk : k = n
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [this]; exact I.mul_mem_left _ hx
  have key : ∀ n : ℕ, ∃ y : A n, ∀ x (hx : x ∈ I), f ⟨x, hx⟩ n = y * x n := by
    intro n
    let J : Submodule ℚ (A n) :=
      { carrier := {x | (Pi.single n x : R) ∈ I}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq] at *
          rw [Pi.single_add]; exact I.add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun q x hx => by
          simp only [Set.mem_ofPred_eq] at *
          have : (Pi.single n (q • x) : R) = Pi.single n (A.scalar n q) * Pi.single n x := by
            rw [← Pi.single_mul]; rfl
          rw [this]; exact I.mul_mem_left _ hx }
    have hJ : ∀ x, x ∈ J ↔ (Pi.single n x : R) ∈ I := fun x => Iff.rfl
    -- `f` commutes with multiplication by `single n r`
    have hf : ∀ (r : A n) (x : R) (hx : x ∈ I) (hrx : (Pi.single n (r * x n) : R) ∈ I),
        f ⟨Pi.single n (r * x n), hrx⟩ n = r * f ⟨x, hx⟩ n := by
      intro r x hx hrx
      have : (⟨Pi.single n (r * x n), hrx⟩ : I) = (Pi.single n r : R) • ⟨x, hx⟩ := by
        apply Subtype.ext
        ext1 k
        by_cases hk : k = n
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      rw [this, map_smul]
      simp
    let ψ : J →ₗ[ℚ] ℚ :=
      { toFun := fun x => (f ⟨Pi.single n x.1, x.2⟩ n).c
        map_add' := fun x y => by
          have : (⟨Pi.single n (x + y).1, (x + y).2⟩ : I)
              = ⟨Pi.single n x.1, x.2⟩ + ⟨Pi.single n y.1, y.2⟩ := by
            apply Subtype.ext; simp [Pi.single_add]
          rw [this, map_add]; simp
        map_smul' := fun q x => by
          have h1 : (Pi.single n (A.scalar n q * (Pi.single n x.1 : R) n) : R) ∈ I := by
            rw [Pi.single_eq_same, ← A.smul_def']; exact (q • x).2
          have h2 := hf (A.scalar n q) (Pi.single n x.1) x.2 h1
          have h3 : (⟨Pi.single n (q • x).1, (q • x).2⟩ : I) = ⟨_, h1⟩ := by
            apply Subtype.ext; simp [A.smul_def']
          rw [h3, h2]; simp }
    obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend ψ
    obtain ⟨y, hy⟩ := A.repr Ψ
    refine ⟨y, fun x hx => ?_⟩
    rw [← sub_eq_zero]
    apply A.nondeg
    intro r
    have hrx : (Pi.single n (r * x n) : R) ∈ I := by
      have : (Pi.single n (r * x n) : R) = Pi.single n r * Pi.single n (x n) := by
        rw [← Pi.single_mul]
      rw [this]; exact I.mul_mem_left _ (hmem n x hx)
    have h1 : Ψ (r * x n) = (f ⟨Pi.single n (r * x n), hrx⟩ n).c := by
      have := congrArg (fun g => g ⟨r * x n, hrx⟩) hΨ
      simpa [ψ] using this
    rw [hf r x hx hrx, hy] at h1
    rw [mul_sub, A.sub_c, ← h1, sub_eq_zero]
    congr 1; ring
  choose y hy using key
  refine ⟨LinearMap.toSpanSingleton R R y, fun x hx => ?_⟩
  ext1 n
  rw [hy n x hx]
  simp [mul_comm]

/-- An ultrafilter maximal ideal. -/
def m : Ideal R where
  carrier := {x | ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (x n).a = 0}
  add_mem' := fun {x y} hx hy => by
    filter_upwards [hx, hy] with n h1 h2
    simp [h1, h2]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    filter_upwards [hx] with n h1
    simp [h1]

lemma mem_m (x : R) : x ∈ m ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (x n).a = 0 := Iff.rfl

lemma not_mem_m (x : R) : x ∉ m ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (x n).a ≠ 0 := by
  rw [mem_m, Ultrafilter.eventually_not]

instance m_max : m.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_m]
    simp [Filter.NeBot.ne]
  · intro J x hmJ hx hxJ
    rw [not_mem_m] at hx
    let y : R := fun n => ⟨(x n).a⁻¹, 0, 0⟩
    have h1 : 1 - y * x ∈ m := by
      rw [mem_m]
      filter_upwards [hx] with n hn
      simp [y, hn]
    have h2 : (1 : R) = (1 - y * x) + y * x := by ring
    rw [h2]
    exact J.add_mem (hmJ h1) (J.mul_mem_left _ hxJ)

lemma not_noeth : ¬ IsNoetherianRing R := by
  classical
  intro h
  have h' : IsNoetherian R R := h
  rw [← monotone_stabilizes_iff_noetherian] at h'
  let f : ℕ →o Submodule R R :=
    { toFun := fun k =>
        { carrier := {x | ∀ n, k ≤ n → x n = 0}
          add_mem' := fun {x y} hx hy n hn => by simp [hx n hn, hy n hn]
          zero_mem' := fun n _ => rfl
          smul_mem' := fun r x hx n hn => by simp [hx n hn] }
      monotone' := fun k l hkl x hx n hn => hx n (hkl.trans hn) }
  obtain ⟨k, hk⟩ := h' f
  have h1 : (Pi.single k 1 : R) ∈ f (k + 1) := by
    intro n hn
    exact Pi.single_eq_of_ne (by omega) _
  rw [← hk (k + 1) (by omega)] at h1
  have h2 := h1 k le_rfl
  rw [Pi.single_eq_same] at h2
  have := congrArg A.a h2
  simp at this

/-- Annihilator obstruction to injectivity. -/
lemma obstruction {L M : Type} [CommRing L] [AddCommGroup M] [Module L M]
    (hM : Module.Injective L M) (I : Ideal L) (o : L) (x : M)
    (h1 : ∀ a : M, (∀ i ∈ I, i • a = 0) → o • a = 0)
    (h2 : ∀ y ∈ I, y ∈ Ideal.span {o} → y • x = 0) : o • x = 0 := by
  set J : Ideal L := Ideal.span {o}
  let f : (L ⧸ (I ⊓ J)) →ₗ[L] (L ⧸ I) × (L ⧸ J) :=
    LinearMap.prod (Submodule.factor inf_le_left) (Submodule.factor inf_le_right)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have h3 := congrArg Prod.fst hz
    have h4 := congrArg Prod.snd hz
    have h3' : (Submodule.Quotient.mk z : L ⧸ I) = 0 := h3
    have h4' : (Submodule.Quotient.mk z : L ⧸ J) = 0 := h4
    rw [Submodule.Quotient.mk_eq_zero] at h3' h4' ⊢
    exact ⟨h3', h4'⟩
  let g : (L ⧸ (I ⊓ J)) →ₗ[L] M :=
    Submodule.liftQ (I ⊓ J) (LinearMap.toSpanSingleton L M x) (by
      intro y hy
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact h2 y hy.1 hy.2)
  obtain ⟨h, hh⟩ := hM.out f hf g
  have e1 : h (f (Submodule.Quotient.mk 1)) = x := by
    rw [hh]
    change (LinearMap.toSpanSingleton L M x) 1 = x
    simp
  set a : M := h (Submodule.Quotient.mk 1, 0)
  set b : M := h (0, Submodule.Quotient.mk 1)
  have e2 : x = a + b := by
    rw [← e1, ← map_add]
    congr 1
    change ((Submodule.Quotient.mk 1 : L ⧸ I), (Submodule.Quotient.mk 1 : L ⧸ J)) = _
    simp
  have ha : o • a = 0 := by
    apply h1
    intro i hi
    rw [← map_smul]
    have : i • ((Submodule.Quotient.mk 1 : L ⧸ I), (0 : L ⧸ J)) = 0 := by
      ext
      · simp only [Prod.smul_fst, Prod.fst_zero]
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        simpa using hi
      · simp
    rw [this, map_zero]
  have hb : o • b = 0 := by
    rw [← map_smul]
    have : o • ((0 : L ⧸ I), (Submodule.Quotient.mk 1 : L ⧸ J)) = 0 := by
      ext
      · simp
      · simp only [Prod.smul_snd, Prod.snd_zero]
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        rw [smul_eq_mul, mul_one]; exact Ideal.mem_span_singleton_self o
    rw [this, map_zero]
  rw [e2, smul_add, ha, hb, add_zero]


abbrev S := m.primeCompl
abbrev L := Localization m.primeCompl
abbrev M' := LocalizedModule m.primeCompl R

lemma mem_S (u : S) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (u.1 n).a ≠ 0 :=
  (not_mem_m u.1).1 u.2

lemma ev_gt (C : ℕ) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), C < n := by
  have h : ∀ᶠ n in cofinite, C < n := by
    rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop C
  exact hyperfilter_le_cofinite h

lemma ev_zero_of_smul (y : R) (u : S) (h : u.1 * y = 0) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), y n = 0 := by
  filter_upwards [mem_S u] with n hn
  exact A.eq_zero_of_mul hn (congrFun h n)

lemma exists_smul_of_ev (y : R) (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), y n = 0) :
    ∃ u : S, u.1 * y = 0 := by
  classical
  refine ⟨⟨fun n => if y n = 0 then 1 else 0, ?_⟩, ?_⟩
  · change _ ∉ m
    rw [not_mem_m]
    filter_upwards [h] with n hn
    simp [hn]
  · ext1 n
    by_cases hn : y n = 0
    · simp [hn]
    · simp [hn]

lemma mk_eq_zero (y : R) (s : S) :
    (LocalizedModule.mk y s : M') = 0 ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), y n = 0 := by
  rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
  constructor
  · rintro ⟨u, hu⟩
    apply ev_zero_of_smul y u
    simpa [Submonoid.smul_def] using hu
  · intro h
    obtain ⟨u, hu⟩ := exists_smul_of_ev y h
    refine ⟨u, ?_⟩
    simpa [Submonoid.smul_def] using hu

lemma am_eq (y z : R) (h : algebraMap R L y = algebraMap R L z) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), y n = z n := by
  rw [← sub_eq_zero, ← map_sub, IsLocalization.map_eq_zero_iff m.primeCompl] at h
  obtain ⟨u, hu⟩ := h
  filter_upwards [ev_zero_of_smul _ u hu] with n hn
  simpa [sub_eq_zero] using hn

lemma am_smul_mk (r y : R) (s : S) :
    algebraMap R L r • (LocalizedModule.mk y s : M') = LocalizedModule.mk (r * y) s := by
  rw [algebraMap_smul, LocalizedModule.smul'_mk, smul_eq_mul]

/-- basis selector -/
def E (c : ℕ → ℕ) : R := fun n => ⟨0, fun j => if j.val = c n then 1 else 0, 0⟩

def o : R := fun _ => ⟨0, fun _ => 1, 0⟩

def I : Ideal L := Ideal.span (Set.range fun c : ℕ → ℕ => algebraMap R L (E c))

def x₀ : M' := LocalizedModule.mk (E fun _ => 0) 1

lemma E_v (c : ℕ → ℕ) (n : ℕ) (j : Fin n) : (E c n).v j = if j.val = c n then 1 else 0 := rfl

lemma E_dot (c : ℕ → ℕ) (n : ℕ) (h : c n < n) (w : Fin n → ℚ) :
    (E c n).v ⬝ᵥ w = w ⟨c n, h⟩ := by
  simp only [dotProduct, E_v, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨c n, h⟩]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h'; apply hj; ext; exact h'
  · simp

lemma cond1 (a : M') (h : ∀ i ∈ I, i • a = 0) : algebraMap R L o • a = 0 := by
  classical
  induction a using LocalizedModule.induction_on with
  | h a s =>
  have hE : ∀ c : ℕ → ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), E c n * a n = 0 := by
    intro c
    have := h (algebraMap R L (E c)) (Ideal.subset_span ⟨c, rfl⟩)
    rw [am_smul_mk, mk_eq_zero] at this
    exact this
  let c : ℕ → ℕ := fun n => if hc : ∃ j : Fin n, (a n).v j ≠ 0 then hc.choose.val else 0
  rw [am_smul_mk, mk_eq_zero]
  filter_upwards [hE c, ev_gt 0] with n hn hpos
  have hcn : c n < n := by
    simp only [c]; split_ifs with hc
    · exact hc.choose.isLt
    · exact hpos
  have h1 : (a n).a = 0 := by
    have := congrArg A.v hn
    have := congrFun this ⟨c n, hcn⟩
    simpa [E] using this
  have h2 : (a n).v ⟨c n, hcn⟩ = 0 := by
    have := congrArg A.c hn
    rw [A.mul_c, E_dot c n hcn] at this
    simpa [h1, E] using this
  have h3 : (a n).v = 0 := by
    ext j
    by_contra hj
    have hc : ∃ j : Fin n, (a n).v j ≠ 0 := ⟨j, hj⟩
    apply hc.choose_spec
    have : (⟨c n, hcn⟩ : Fin n) = hc.choose := by
      ext; simp only [c, dif_pos hc]
    rw [← this]; exact h2
  change o n * a n = 0
  apply A.ext'
  · simp [o]
  · simp [h1, h3]
  · simp [h1, h3, o]

/-- bounded support -/
def Good (z : R) : Prop := ∃ C : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
  (z n).a = 0 ∧ (Finset.univ.filter fun j => (z n).v j ≠ 0).card ≤ C

lemma Good.add {z w : R} (hz : Good z) (hw : Good w) : Good (z + w) := by
  classical
  obtain ⟨C, hC⟩ := hz
  obtain ⟨D, hD⟩ := hw
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with n h1 h2
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans
    (add_le_add h1.2 h2.2))
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply,
    A.add_v] at hj ⊢
  by_contra hcon
  push Not at hcon
  apply hj
  rw [hcon.1, hcon.2, add_zero]

lemma Good.mul {z : R} (hz : Good z) (r : R) : Good (r * z) := by
  classical
  obtain ⟨C, hC⟩ := hz
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n h1
  refine ⟨by simp [h1.1], le_trans (Finset.card_le_card ?_) h1.2⟩
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply, A.mul_v, h1.1] at hj ⊢
  intro h0
  apply hj
  simp [h0]

lemma good_E (c : ℕ → ℕ) : Good (E c) := by
  classical
  refine ⟨1, Eventually.of_forall fun n => ⟨rfl, ?_⟩⟩
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_v, ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, not_not] at hi hj
  ext; rw [hi, hj]

lemma mem_I (y : L) (hy : y ∈ I) :
    ∃ (z : R) (u : S), Good z ∧ algebraMap R L u.1 * y = algebraMap R L z := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    exact ⟨E c, 1, good_E c, by simp⟩
  | zero => exact ⟨0, 1, ⟨0, by simp⟩, by simp⟩
  | add y w _ _ hy hw =>
    obtain ⟨z₁, u₁, g₁, e₁⟩ := hy
    obtain ⟨z₂, u₂, g₂, e₂⟩ := hw
    refine ⟨u₂.1 * z₁ + u₁.1 * z₂, u₁ * u₂, (g₁.mul _).add (g₂.mul _), ?_⟩
    rw [map_add, map_mul, map_mul, ← e₁, ← e₂, Submonoid.coe_mul, map_mul]
    ring
  | smul r y _ hy =>
    obtain ⟨z, u, g, e⟩ := hy
    obtain ⟨⟨r₀, t⟩, hr⟩ := IsLocalization.surj m.primeCompl r
    refine ⟨r₀ * z, t * u, g.mul _, ?_⟩
    simp only at hr
    rw [map_mul, ← e, ← hr, Submonoid.coe_mul, map_mul, smul_eq_mul]
    ring

lemma cond2 (y : L) (hy : y ∈ I) (hyo : y ∈ Ideal.span {algebraMap R L o}) :
    y • x₀ = 0 := by
  classical
  obtain ⟨z, u, ⟨C, hC⟩, e⟩ := mem_I y hy
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hyo
  obtain ⟨⟨r₀, t⟩, hr⟩ := IsLocalization.surj m.primeCompl r
  simp only at hr
  have e2 : algebraMap R L (u.1 * (r₀ * o)) = algebraMap R L (t.1 * z) := by
    rw [map_mul, map_mul, map_mul, ← e, ← hr]
    ring
  have hr0 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (r₀ n).a = 0 := by
    filter_upwards [am_eq _ _ e2, hC, ev_gt C, mem_S u] with n h1 h2 h3 h4
    by_contra h5
    have hv := congrArg A.v h1
    have hall : ∀ j, (z n).v j ≠ 0 := by
      intro j hj
      have := congrFun hv j
      simp [o, h2.1, hj] at this
      rcases this with h | h
      · exact h4 h
      · exact h5 h
    have hcard : (Finset.univ.filter fun j => (z n).v j ≠ 0).card = n := by
      rw [Finset.filter_true_of_mem (fun j _ => hall j)]
      simp
    rw [hcard] at h2
    omega
  have h0 : algebraMap R L t.1 • ((r * algebraMap R L o) • x₀) = 0 := by
    rw [smul_smul]
    have : algebraMap R L t.1 * (r * algebraMap R L o) = algebraMap R L (r₀ * o) := by
      rw [map_mul, ← hr]; ring
    rw [this, x₀, am_smul_mk, mk_eq_zero]
    filter_upwards [hr0] with n hn
    apply A.ext'
    · simp [E]
    · simp [E, o]
    · simp [E, o, hn, dotProduct]
  have ht : IsUnit (algebraMap R L t.1) := IsLocalization.map_units L t
  exact (ht.smul_eq_zero).1 h0

lemma cond3 : algebraMap R L o • x₀ ≠ 0 := by
  rw [x₀, am_smul_mk, Ne, mk_eq_zero]
  intro h
  obtain ⟨n, h1, h2⟩ := (h.and (ev_gt 0)).exists
  have := congrArg A.c h1
  rw [Pi.mul_apply, mul_comm, A.mul_c, E_dot (fun _ => 0) n h2] at this
  simp [E, o] at this

theorem not_injective : ¬ Module.Injective L M' := fun h =>
  cond3 (obstruction h I (algebraMap R L o) x₀ cond1 cond2)

theorem not_all : ¬ (∀ (R : Type) [CommRing R], ¬ IsNoetherianRing R →
      ∀ (m : Ideal R) [m.IsMaximal] (E : Type) [AddCommGroup E] [Module R E]
        (i : R →ₗ[R] E), Function.Injective i →
        (∀ N : Submodule R E, N ≠ ⊥ → N ⊓ LinearMap.range i ≠ ⊥) →
        Module.Injective R E →
        Module.Injective (Localization m.primeCompl) (LocalizedModule m.primeCompl E)) := by
  intro h
  refine not_injective (h R not_noeth m R LinearMap.id Function.injective_id ?_ baer.injective)
  intro N hN
  simpa using hN

end H407675

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407675.main) :=
  H407675.not_all
